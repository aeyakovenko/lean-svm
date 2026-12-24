import LeanSVM.Svm.Checker
import LeanSVM.Verify

/-!
# LeanSVM.Svm.CheckerSurfaceTest

Somebody decided for every `LeanSVM/Verify/Dsl*.lean` whether a program may import it (`lean-svm#137`). Each file is in
exactly one of three lists: the audited surface (`svmDeclSurfaceMods` in the checker), `internal`, or `undecided`. The
test goes by the files on disk, so it also finds a module that nothing imports.

It imports `LeanSVM.Verify` so that Lake runs it again after a change to the SDK. Lake does not see a new file that
nothing imports until something else changes.
-/
set_option autoImplicit false

namespace LeanSVM.Svm.CheckerSurfaceTest
open Lean LeanSVM.Svm.Checker

/-- Not for programs: the audit refuses them, and a program uses the module named in the comment, if there is one. -/
def internal : List String :=
  [ -- The address checks: `DslPdaCanonical`, `DslPdaStoredBump`, `DslPdaSigner`.
    "DslPdaExtSpec", "DslPdaExtCore", "DslPdaFind", "DslPdaGivenBump", "DslPdaSeedTable", "DslPdaSeedFrame",
    "DslPdaSignerApart", "DslPdaSignerRun", "DslQuiet",
    -- Declared calls: `DslBoundCpiExt`.
    "DslBoundCpiSigner", "DslCpiRecord", "DslCpiPolicyFrame",
    -- The signed burn: `DslCpiBurnSigned`.
    "DslCpiBurnBackward", "DslCpiBurnCommit", "DslCpiSignedBurnStage",
    -- Token transfers: `DslSplForward`.
    "DslSplForwardV1", "DslSplForwardSigned", "DslSplForward2022", "DslSplForwardBack2022",
    -- Proofs that an account which is its own authority can pay: `BoundCpiSpecExt`.
    "DslSplSelfAuthCore", "DslSplSelfAuthV1", "DslSplSelfAuthCall",
    -- Proofs about a created record: `DslCreateStep`.
    "DslCreateRecordCpi", "DslCreateRecordRun", "DslCreateRecordRent", "DslCreateRecordChain", "DslCreateRecordFacts",
    "DslCreateRecordAccepted", "DslCreateRecordCalls", "DslCreateRecordFunded", "DslCreateRecordSlots",
    "DslCreateRecordWorks", "DslCreateStepRun", "DslCreateStepWorks", "DslCreateTokenAccepted",
    -- Proofs about matcher calls: `DslTrailAndMatcher`.
    "DslMatcherInvoke",
    -- Lemmas and tactics for `Proofs` modules.
    "DslAuto", "DslStageCheckKit", "DslFootprintFrame",
    -- The attribute that `unroll_entry` reads: `DslGenericEntry`.
    "DslUnrollAttr",
    -- Fixtures and helpers of tests.
    "DslCpiBurnWitnessReady", "DslCpiBurnWitnessState", "DslCpiClockT22Flat" ]

/-- Not decided yet, with what has to happen first. The audit refuses these too, until they are on the surface. -/
def undecided : List (String × String) :=
  [ ("DslCloseStep", "split off `closeAccountIf`, its only step, if a program still needs it. Else internal"),
    ("DslWritesExt", "shorter `Writes`, used by Percolator's Insurance: needs an audit fixture, then surface"),
    -- From before `Handler`: delete once no program uses them (lean-svm#210).
    ("DslCloseExt", "replaced by `Handler.closes`"),
    ("DslMatcherCpi", "replaced by `DslTrailAndMatcher`"),
    ("DslPdaQuery", "replaced by `PdaCheck`"),
    ("DslPdaQueryCore", "goes with `DslPdaQuery`"),
    ("DslPdaExtCpi", "replaced by `Handler.signedEntry`"),
    ("DslCreateRecordCore", "replaced by `Handler.createEntry`") ]

/-- `undecided` may only get shorter. Lower this number with it. -/
def undecidedMax : Nat := 8

/-- What is wrong with the lists, for these files. -/
def problems (files surface internal undecided : List String) (max : Nat) : List String :=
  let listed := surface ++ internal ++ undecided
  (files.filter (!listed.contains ·)).map (s!"{·} is in no list") ++
  (listed.filter (!files.contains ·)).map (s!"{·} is in a list, but there is no such file") ++
  (listed.eraseDups.filter (listed.count · > 1)).map (s!"{·} is listed twice") ++
  if undecided.length > max then [s!"{undecided.length} undecided modules, at most {max} allowed"] else []

/-! Each kind of mistake is found. -/
#guard problems ["A", "B", "C"] ["A"] ["B"] ["C"] 1 == []
#guard problems ["A", "New"] ["A"] [] [] 0 == ["New is in no list"]
#guard problems ["A"] ["A"] ["Gone"] [] 0 == ["Gone is in a list, but there is no such file"]
#guard problems ["A"] ["A"] ["A"] [] 0 == ["A is listed twice"]
#guard problems ["A", "B"] [] [] ["A", "B"] 1 == ["2 undecided modules, at most 1 allowed"]

/-- The `Dsl` modules in `LeanSVM/Verify`, without the tests. -/
def files : IO (List String) := do
  let names := (← System.FilePath.readDir "LeanSVM/Verify").toList.map (·.fileName)
  return names.filterMap fun name =>
    if name.startsWith "Dsl" && name.endsWith ".lean" && !name.endsWith "Test.lean" then
      some (name.dropEnd 5).toString
    else none

#eval show Elab.Command.CommandElabM Unit from do
  let files ← files
  if files.length < 100 then throwError "only {files.length} modules found, wrong folder?"
  let surface := svmDeclSurfaceMods.filterMap fun
    | .str `LeanSVM.Verify name => if name.startsWith "Dsl" then some name else none
    | _ => none
  match problems files surface internal (undecided.map Prod.fst) undecidedMax with
  | [] => logInfo m!"{files.length} modules: {surface.length} on the surface, {internal.length} internal, \
      {undecided.length} undecided"
  | errors => throwError "Put each Dsl module in exactly one list, see LeanSVM/Svm/CheckerSurfaceTest.lean:\n{
      "\n".intercalate errors}"

end LeanSVM.Svm.CheckerSurfaceTest
