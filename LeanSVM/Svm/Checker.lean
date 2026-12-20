import Lean

/-!
# LeanSVM.Svm.Checker

Reusable CI audit-surface checker (`#audit_check <ProgPrefix>` and `#audit_report <ProgPrefix>`)
enforcing the 5 audit-boundary rules (`lean-svm#124` / `percolator-lean#247`):
1. Directory import rules (`<Prog>.Impl.*` and `<Prog>.Audit.*`).
2. Reach walk from `<Prog>.Audit.*` (including proof terms inside definition bodies).
3. `<Prog>.Proofs.audit_complete : <Prog>.Audit.AllPromises` existence and standard axioms only.
4. Witness-per-promise check over `<Prog>.Audit.AllPromises` conjuncts.
5. Exact code-line surface report (`AUDIT_SURFACE[<ProgPrefix>]`).
-/

set_option autoImplicit false

open Lean Elab Command Meta

namespace LeanSVM.Svm.Checker

private def nameParts (n : Name) : List String :=
  n.components.map fun c => match c with
    | .str _ s => s
    | _ => ""

private def isPrefixParts : List String → List String → Bool
  | [], _ => true
  | x :: xs, y :: ys => x == y && isPrefixParts xs ys
  | _ :: _, [] => false

private def subDirOf (pfx m : Name) : Option String :=
  let pp := nameParts pfx
  let mp := nameParts m
  if isPrefixParts pp mp then (mp.drop pp.length).head? else none

private def isCoreMod (m : Name) : Bool :=
  match nameParts m with
  | s :: _ => ["Init", "Lean", "Std"].contains s
  | [] => false

private def isSvmSubMod (sub : String) (m : Name) : Bool :=
  match nameParts m with
  | "LeanSVM" :: "Svm" :: s :: _ => s == sub
  | _ => false

private def isSvmAuditedMod (m : Name) : Bool :=
  isSvmSubMod "Spec" m || isSvmSubMod "Decl" m || isSvmSubMod "Chain" m

private def isSvmOpaqueBoundary (m : Name) : Bool :=
  isSvmSubMod "Decl" m || isSvmSubMod "Chain" m

private def hasVerifySegment (n : Name) : Bool :=
  (nameParts n).contains "Verify"

private def isAllowedImport (pfx : Name) (dir : String) (imp : Name) : Bool :=
  if isCoreMod imp then true
  else match dir with
    | "Impl" =>
      isSvmSubMod "Spec" imp || isSvmSubMod "Decl" imp || subDirOf pfx imp == some "Impl"
    | "Audit" =>
      isSvmAuditedMod imp || subDirOf pfx imp == some "Impl" || subDirOf pfx imp == some "Audit"
    | _ => false

private def isAllowedReachMod (pfx m : Name) : Bool :=
  isCoreMod m || isSvmAuditedMod m ||
    subDirOf pfx m == some "Impl" || subDirOf pfx m == some "Audit"

private def isForbiddenLocalConst (pfx d : Name) : Bool :=
  let u := (privateToUserName? d).getD d
  subDirOf pfx u == some "Proofs" || hasVerifySegment u

private def findSrcPath (m : Name) : IO (Option System.FilePath) := do
  let rel := String.intercalate "/" (m.components.map toString) ++ ".lean"
  let p1 : System.FilePath := System.FilePath.mk rel
  if ← p1.pathExists then return some p1
  let p2 : System.FilePath := System.FilePath.mk (".lake/packages/lean-svm/" ++ rel)
  if ← p2.pathExists then return some p2
  return none

/-- Per-line code mask: true iff line is non-blank and not a comment/docstring line. -/
def codeMask (src : String) : Array Bool := Id.run do
  let mut out := #[]
  let mut depth : Int := 0
  for l in src.splitOn "\n" do
    let s : String := l.trimAscii.toString
    let opens : Int := ((s.splitOn "/-").length - 1 : Nat)
    let closes : Int := ((s.splitOn "-/").length - 1 : Nat)
    if depth > 0 then
      depth := depth + opens - closes
      out := out.push false
    else if s.startsWith "/-" then
      depth := opens - closes
      out := out.push false
    else
      out := out.push !(s.isEmpty || s.startsWith "--")
  return out

def countCode (mask : Array Bool) : Nat :=
  mask.foldl (fun n b => if b then n + 1 else n) 0

private def modOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

/-- Walk all constants reachable from `roots`. For non-theorems (`defnInfo`, `opaqueInfo`,
    `inductInfo`, etc.) this walks BOTH type and value (catching proofs hidden inside
    definitions). For theorems it walks `t.type` unless `thmValues = true`. -/
partial def walkReach (env : Environment) (pfx : Name) (roots : List Name)
    (thmValues : Bool) : NameSet × List (Name × Name) := Id.run do
  let mut seen : NameSet := {}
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
      for d in deps.toList do
        match modOf env d with
        | some m =>
          if isCoreMod m then pure ()
          else if isSvmOpaqueBoundary m then seen := seen.insert d
          else if isAllowedReachMod pfx m then stack := d :: stack
          else bad := (n, d) :: bad
        | none =>
          if isForbiddenLocalConst pfx d then bad := (n, d) :: bad
          else stack := d :: stack
  return (seen, bad)

private partial def rangeOf (n : Name) : CommandElabM (Option (Nat × Nat)) := do
  match ← findDeclarationRanges? n with
  | some r => return some (r.range.pos.line, r.range.endPos.line)
  | none =>
    if n.getPrefix.isAnonymous then return none
    else rangeOf n.getPrefix

private partial def stripForalls : Expr → Expr
  | .forallE _ _ b _ => stripForalls b
  | e => e

private partial def collectAndHeads (e : Expr) : List Name :=
  let e' := e.consumeMData
  if e'.isAppOfArity ``And 2 then
    collectAndHeads e'.appFn!.appArg! ++ collectAndHeads e'.appArg!
  else
    match (stripForalls e').getAppFn with
    | .const n _ => [n]
    | _ => []

private def lastSeg (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

private def isWitnessName (s : String) : Bool :=
  s.endsWith "NV" || s.endsWith "Witness"

private def fmtRatio (num den : Nat) : String :=
  if den == 0 then "n/a"
  else
    let scaled := (num * 100 + den / 2) / den
    let whole := scaled / 100
    let frac := scaled % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}x"

/-- Run all 5 audit-surface checks for program namespace prefix `pfx`. -/
def runAudit (pfx : Name) (strict : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let report := fun (msg : String) => if strict then logError msg else logWarning msg
  let mods := env.header.moduleNames
  -- (1) Directory import rules
  for i in [0:mods.size] do
    let m := mods[i]!
    match subDirOf pfx m with
    | some "Impl" =>
      for imp in env.header.moduleData[i]!.imports do
        unless isAllowedImport pfx "Impl" imp.module do
          report s!"IMPORT RULE [{pfx}]: {m} imports forbidden module {imp.module}"
    | some "Audit" =>
      for imp in env.header.moduleData[i]!.imports do
        unless isAllowedImport pfx "Audit" imp.module do
          report s!"IMPORT RULE [{pfx}]: {m} imports forbidden module {imp.module}"
    | _ => pure ()
  -- (2) Reach walk from `<pfx>.Audit.*` (including proofs inside definitions)
  let auditConsts := env.constants.toList.filterMap fun (n, _) =>
    match modOf env n with
    | some m => if subDirOf pfx m == some "Audit" then some n else none
    | none =>
      let u := (privateToUserName? n).getD n
      if subDirOf pfx u == some "Audit" then some n else none
  if auditConsts.isEmpty then
    report s!"REACH RULE [{pfx}]: no declarations found under {pfx}.Audit.*"
  let (reach, badReach) := walkReach env pfx auditConsts false
  for (a, b) in badReach do
    report s!"REACH RULE [{pfx}]: {a} reaches forbidden constant {b}"
  -- (3) `audit_complete` existence, type equality to `AllPromises`, and axiom whitelist
  let completeName := pfx ++ `Proofs ++ `audit_complete
  let allName := pfx ++ `Audit ++ `AllPromises
  match env.find? completeName, env.find? allName with
  | none, _ => report s!"AXIOM RULE [{pfx}]: missing {completeName}"
  | _, none => report s!"AXIOM RULE [{pfx}]: missing {allName}"
  | some ciComp, some _ =>
    let tyOk ← liftTermElabM (isDefEq ciComp.type (mkConst allName))
    unless tyOk do
      report s!"AXIOM RULE [{pfx}]: {completeName} does not have type {allName}"
    let axs ← liftCoreM (collectAxioms completeName)
    let okAx := [``propext, ``Classical.choice, ``Quot.sound]
    let badAx := axs.toList.filter fun a => !okAx.contains a
    unless badAx.isEmpty do
      report s!"AXIOM RULE [{pfx}]: {completeName} uses forbidden axioms {badAx}"
  -- (4) Witness-per-promise check over `AllPromises` conjuncts
  let mut numPromises := 0
  let mut numWitnesses := 0
  match env.find? allName with
  | some (.defnInfo d) =>
    let heads := collectAndHeads d.value
    let segs := heads.map lastSeg
    let wits := segs.filter isWitnessName
    let proms := segs.filter fun s => !isWitnessName s
    numPromises := proms.length
    numWitnesses := wits.length
    if proms.isEmpty then
      report s!"WITNESS RULE [{pfx}]: {allName} contains 0 promise conjuncts"
    for p in proms do
      let hasWit := wits.contains (p ++ "NV") || wits.contains (p ++ "Witness")
      unless hasWit do
        report s!"WITNESS RULE [{pfx}]: promise `{p}` in {allName} lacks paired `{p}NV` or `{p}Witness`"
  | _ =>
    report s!"WITNESS RULE [{pfx}]: {allName} must be a definition bundling promises and witnesses"
  -- (5) Surface report table
  let mut perDir : Std.HashMap String Nat := {}
  let mut masks : Std.HashMap Name (Array Bool) := {}
  for m in mods do
    let track :=
      isSvmAuditedMod m ||
      match subDirOf pfx m with
      | some d => ["Impl", "Audit", "Proofs", "Abi"].contains d
      | none => false
    if track then
      if let some fp ← findSrcPath m then
        let src ← IO.FS.readFile fp
        let mask := codeMask src
        masks := masks.insert m mask
        if let some d := subDirOf pfx m then
          perDir := perDir.insert d (perDir.getD d 0 + countCode mask)
  let mut svmLines : Std.HashMap Name (Std.HashSet Nat) := {}
  for n in reach.toList do
    if let some m := modOf env n then
      if isSvmAuditedMod m then
        if let some (a, b) ← rangeOf n then
          let mut s := svmLines.getD m {}
          for l in [a:b+1] do
            s := s.insert l
          svmLines := svmLines.insert m s
  let mut svmAud : Nat := 0
  for (m, s) in svmLines.toList do
    let mask := masks.getD m #[]
    for l in s.toList do
      if mask.getD (l - 1) false then
        svmAud := svmAud + 1
  let implLoc := perDir.getD "Impl" 0
  let audLoc := perDir.getD "Audit" 0
  let proofsLoc := perDir.getD "Proofs" 0
  let abiLoc := perDir.getD "Abi" 0
  let r1 := fmtRatio audLoc implLoc
  let r2 := fmtRatio (implLoc + audLoc) implLoc
  let summary :=
    s!"AUDIT_SURFACE[{pfx}]: Impl={implLoc} Audit={audLoc} SvmAud={svmAud} " ++
    s!"Proofs={proofsLoc} Abi={abiLoc} Audit/Impl={r1} (Impl+Audit)/Impl={r2} " ++
    s!"promises={numPromises}/{numWitnesses}"
  logInfo summary

elab "#audit_check " pfx:ident : command =>
  runAudit pfx.getId true

elab "#audit_report " pfx:ident : command =>
  runAudit pfx.getId false

end LeanSVM.Svm.Checker
