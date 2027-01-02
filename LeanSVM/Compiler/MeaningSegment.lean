import LeanSVM.Compiler.MeaningSame

/-! A proof by `svm_same` in segments, each in a module and a process of its own (lean-svm#173).

`svm_same` keeps all that it has proved until its end, and a long function does not fit in memory in one process. With
`svm_segment k name : statement := by tactics` the proof stops once it has proved `svm_same.segment` statements of
joins, before the next join or between two batches of statements (`svm_same.segmentJoin`: also before a large join).
The goals that are open there, pending jumps and statements not yet proved, each closed over all its variables, become
the definition
`name.open_k`, and the segment proves `name.open_k → name.open_(k-1)`; the first one proves
`name.open_1 → statement`, and one that leaves nothing open has no premise. So `name.part_1 (name.part_2 … )` is a
proof of the statement.

Segment `k` names its own premise `name.held_k`, with the same body as `name.open_k`, which the composition has the
kernel compare. With `svm_same.segmentSplit`, `name.open_k` is not in the segment's module: it is written to a
module of its own as soon as the segment stops, so that the next segment starts while this one is still at work.

To go on, a segment writes the open goals to a file. Nothing in the file is trusted: the next segment only starts
from it, and what it proves is the definition `name.open_k` of the imported module. -/

open Lean Meta Elab Term Command

namespace LeanSVM.Compiler.Meaning

register_option svm_same.segmentState : String := {
  defValue := ""
  descr := "svm_segment: the start of the names of the files that hand the open goals from one segment to the next." }

register_option svm_same.segmentSplit : Bool := {
  defValue := false
  descr := "svm_segment: write `open_k` to the module `<segmentState>_open<k>` when the segment stops." }

namespace Segments

/-- A jump as it is written to a file: its variables, what is to be proved, what is known, and its source. -/
structure Saved where
  decls : Array LocalDecl
  type : Expr
  known : Array (Expr × Bool × Expr)
  source : Expr
  sourceProof : Option Expr
  family : Nat
  deriving Inhabited

/-- A statement that is still to be proved, as it is written to a file: of which block and family it is. -/
structure Statement where
  block : Name
  decls : Array LocalDecl
  type : Expr
  family : Nat
  deriving Inhabited

/-- All that one segment hands to the next. -/
structure Rest where
  /-- A number above that of every variable in the jumps. -/
  names : Nat
  families : Nat
  /-- The pending jumps by block and by the truth values among their arguments. -/
  jumps : Array (Name × Array Bool × Array Saved)
  /-- The statements that no theorem proves yet. -/
  statements : Array Statement
  deriving Inhabited

unsafe def writeImpl (path : System.FilePath) (x : Rest) : IO Unit :=
  saveModuleData path `svm_segment (unsafeCast x)

@[implemented_by writeImpl] opaque write (path : System.FilePath) (x : Rest) : IO Unit

unsafe def readImpl (path : System.FilePath) : IO Rest := do
  let (x, _) ← readModuleData path
  return unsafeCast x

@[implemented_by readImpl] opaque read (path : System.FilePath) : IO Rest

private def shut (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasMVar then throwError "svm_segment: a pending goal is not closed"
  return e

/-- The variables of the current goal, as they are saved. -/
private def variables : MetaM (Array LocalDecl) := do
  (← getLCtx).decls.foldl (fun a d => match d with | some d => a.push d | none => a) #[] |>.mapM
    instantiateLocalDeclMVars

private def save (j : Same.Jump) : MetaM Saved := j.goal.withContext do
  return {
    decls := ← variables
    type := ← shut (← j.goal.getType)
    known := ← j.known.mapM fun f => return (← shut f.cond, f.holds, ← shut f.proof)
    source := ← shut j.source.expr
    sourceProof := ← j.source.proof?.mapM shut
    family := j.family }

private def goalOf (decls : Array LocalDecl) (type : Expr) : MetaM MVarId := do
  let lctx := decls.foldl (fun c d => c.addDecl d) ({} : LocalContext)
  return (← mkFreshExprMVarAt lctx #[] type .syntheticOpaque).mvarId!

private def restore (j : Saved) : MetaM Same.Jump := do
  return {
    goal := ← goalOf j.decls j.type
    known := j.known.map fun (c, h, p) => { cond := c, holds := h, proof := p }
    source := { expr := j.source, proof? := j.sourceProof }
    family := j.family }

/-- The goal closed over all of its variables. The next segment builds the proof of this from the same variables. -/
private def closed (g : MVarId) : MetaM Expr := g.withContext do
  let lctx ← getLCtx
  return lctx.mkForall lctx.getFVars (← instantiateMVars (← g.getType)) (usedLetOnly := false)

/-- The conjunction of the statements from `lo` to before `hi`, as a balanced tree. -/
private partial def conjunction (ts : Array Expr) (lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then ts[lo]?.getD (mkConst ``True)
  else
    let mid := (lo + hi) / 2
    mkApp2 (mkConst ``And) (conjunction ts lo mid) (conjunction ts mid hi)

private partial def proofOf (ts proofs : Array Expr) (lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then proofs[lo]?.getD (mkConst ``True.intro)
  else
    let mid := (lo + hi) / 2
    mkApp4 (mkConst ``And.intro) (conjunction ts lo mid) (conjunction ts mid hi)
      (proofOf ts proofs lo mid) (proofOf ts proofs mid hi)

/-- The proof of statement `i` from a proof `h` of the conjunction of `hi - lo` of them. The parts are taken by
`Expr.proj`, which says nothing about the conjunction: `And.left` and `And.right` take both halves as arguments, and a
proof that holds all of them, one for each open goal, costs the square of their number to close over and to check. -/
private partial def projection (h : Expr) (i lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then h
  else
    let mid := (lo + hi) / 2
    let (side, lo', hi') := if i < mid then (0, lo, mid) else (1, mid, hi)
    projection (.proj ``And side h) i lo' hi'

/-- The statements of a conjunction of `n` of them, as `conjunction` has built it. -/
private partial def leaves (e : Expr) (n : Nat) (found : Array Expr) : MetaM (Array Expr) := do
  if n == 0 then return found
  if n == 1 then return found.push e
  let .app (.app (.const ``And _) a) b := e | throwError "svm_segment: the goals are not those of the segment before"
  leaves b (n - n / 2) (← leaves a (n / 2) found)

/-- The proof of the closed statement `type` from a proof of it under its `n` variables: the binders are those of the
statement, so that nothing of them is built again. -/
private partial def underBinders (type body : Expr) (n : Nat) : MetaM Expr := do
  match n, type with
  | 0, _ => return body
  | n + 1, .forallE x t b i => return .lam x t (← underBinders b body n) i
  | n + 1, .letE x t v b nondep => return .letE x t v (← underBinders b body n) nondep
  | _, _ => throwError "svm_segment: a goal is not that of the segment before"

/-- A line beside the files of the segments, with the time in milliseconds: what a segment has done by then. -/
def note (state : String) (k : Nat) (what : String) : IO Unit := do
  (← IO.FS.Handle.mk s!"{state}.log" .append).putStrLn s!"{← IO.monoMsNow} segment {k}: {what}"

/-- What the hooks leave for the command. -/
structure Left where
  /-- The variable that stands for a proof of `open_k`, and its type, if the segment has stopped. -/
  premise : Option (FVarId × Expr) := none
  /-- The proof of `open_(k-1)`. -/
  proof : Option Expr := none
  /-- The goals this segment started with, in the order of the statements of `open_(k-1)`. -/
  started : Array MVarId := #[]
  ran : Bool := false
  /-- The environment before the proof, in which `open_k` stands alone. -/
  start : Option Environment := none

private def hooks (base : Name) (k limit : Nat) (state : String) (left : IO.Ref Left) : Same.Segment where
  resume := do
    if (← left.get).ran then throwError "svm_segment: one `svm_same` in a segment"
    let env ← getEnv
    left.modify ({ · with ran := true, start := some env })
    note state k "starts"
    if k == 1 then return false
    let rest ← read s!"{state}.{k - 1}"
    -- No new variable may get the number of a saved one.
    let names ← getNGen
    setNGen { names with idx := max names.idx (rest.names + 1) }
    let jumps ← rest.jumps.mapM fun (n, flags, js) => return (n, flags, ← js.mapM (restore ·))
    let opened ← rest.statements.mapM fun t => return (t.block, ← goalOf t.decls t.type, t.family)
    left.modify ({ · with started := jumps.flatMap (·.2.2) |>.map (·.goal) |>.append (opened.map (·.2.1)) })
    modify fun s => { s with jumps, opened, families := rest.families }
    note state k s!"{opened.size} statements and {(jumps.flatMap (·.2.2)).size} jumps loaded"
    return true
  due := return limit ≤ (← get).proved
  stop := do
    let pending := (← get).jumps
    let opened := (← get).opened
    let goals := (pending.flatMap (·.2.2)).map (·.goal) ++ opened.map (·.2.1)
    note state k s!"stops after {(← get).proved} statements, with {goals.size} goals open"
    let saved ← pending.mapM fun (n, flags, js) => return (n, flags, ← js.mapM (save ·))
    let statements ← opened.mapM fun (block, g, family) => g.withContext do
      return { block, family, decls := ← variables, type := ← shut (← g.getType) : Statement }
    write s!"{state}.{k}" { names := (← getNGen).idx, families := (← get).families, jumps := saved, statements }
    note state k "goals written to the file"
    let statements ← goals.mapM fun g => closed g
    note state k "goals closed"
    let name := base ++ .mkSimple s!"open_{k}"
    let value := ShareCommon.shareCommon (conjunction statements 0 statements.size)
    let started ← IO.monoMsNow
    let define (name : Name) : MetaM Unit := do
      addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe name [] (Expr.sort .zero) value ReducibilityHints.abbrev)
    if svm_same.segmentSplit.get (← getOptions) then
      let olean : System.FilePath := s!"{state}_open{k}.olean"
      let written : System.FilePath := s!"{state}_open{k}.tmp"
      let env := (← left.get).start
      withoutModifyingEnv do
        if let some env := env then setEnv env
        -- Not on another thread: a definition that the kernel refuses must not be written.
        withOptions (Elab.async.set · false) <| define name
        writeModule ((← getEnv).setMainModule (.mkSimple (olean.fileStem.getD ""))) written
      -- The driver starts the next segment when the file is there.
      IO.FS.rename written olean
      note state k "open written"
    else define name
    let held := base ++ .mkSimple s!"held_{k}"
    define held
    -- This waits for the kernel.
    discard <| IO.wait (← getEnv).checked
    trace[svm.same] "segment {k}: {goals.size} goals left open, defined in {(← IO.monoMsNow) - started} ms"
    note state k "open defined"
    let premise := Expr.fvar ⟨← mkFreshId⟩
    for h : i in [0:goals.size] do
      let g := goals[i]
      g.withContext do
        -- A local with a value stands in the statement as a `let`, which takes no argument.
        let lctx ← getLCtx
        let xs := lctx.getFVars.filter fun x => ((lctx.get! x.fvarId!).value? (allowNondep := true)).isNone
        g.assign (mkAppN (projection premise i 0 statements.size) xs)
    left.modify ({ · with premise := some (premise.fvarId!, mkConst held) })
    modify fun s => { s with jumps := #[], opened := #[] }
  premise := return (← left.get).premise
  close := do
    note state k "closures of the lemmas made"
    if k == 1 then return
    let goals := (← left.get).started
    -- The statements are those of the imported definition, not built again.
    let some value := (← getConstInfo (base ++ .mkSimple s!"open_{k - 1}")).value?
      | throwError "svm_segment: open_{k - 1} is not a definition"
    let statements ← leaves value goals.size #[]
    let proofs ← goals.mapIdxM fun i g => g.withContext do
      let xs := (← getLCtx).getFVars
      underBinders statements[i]! ((← instantiateMVars (mkMVar g)).abstract xs) xs.size
    left.modify ({ · with proof := some (proofOf statements proofs 0 statements.size) })
    note state k "proof of the goals of the segment before built"

end Segments

/-- `svm_segment k name : statement := by tactics`: segment `k` of the proof of `statement`, in which the tactics call
`svm_same` once. It adds `name.part_k`, and where it stops also `name.held_k` and `name.open_k`. Segments after the
first import `name.open_(k-1)`. -/
syntax (name := svmSegment) "svm_segment " num ppSpace ident " : " term " := " "by " tacticSeq : command

elab_rules : command
  | `(command| svm_segment $k:num $name:ident : $statement := by $tactics) => do
    let base := (← getCurrNamespace) ++ name.getId
    let k := k.getNat
    let part := base ++ .mkSimple s!"part_{k}"
    unless 0 < k do throwError "svm_segment: segments are counted from 1"
    liftTermElabM <| withDeclName part do
      let limit := svm_same.segment.get (← getOptions)
      let state := svm_same.segmentState.get (← getOptions)
      unless 0 < limit do throwError "svm_segment: svm_same.segment is not set"
      if state.isEmpty then throwError "svm_segment: svm_same.segmentState names no file"
      let statement ← elabType statement
      synthesizeSyntheticMVarsNoPostponing
      let statement ← instantiateMVars statement
      let goal ← mkFreshExprMVar statement .syntheticOpaque
      let left ← IO.mkRef ({} : Segments.Left)
      Same.segment.set (some (Segments.hooks base k limit state left))
      let open_goals ← try Tactic.run goal.mvarId! (Tactic.evalTactic tactics)
        finally Same.segment.set none
      unless open_goals.isEmpty do throwError "svm_segment: goals are left"
      let left ← left.get
      unless left.ran do throwError "svm_segment: the tactics do not call `svm_same`"
      let (type, value) ← if k == 1 then pure (statement, ← instantiateMVars goal) else
        let some proof := left.proof | throwError "svm_segment: no proof of the goals of the segment before"
        pure (Lean.mkConst (base ++ .mkSimple s!"open_{k - 1}"), proof)
      let value ← instantiateMVars value
      let (type, value) := match left.premise with
        | none => (type, value)
        | some (h, opened) => (.forallE `h opened type .default, .lam `h opened (value.abstract #[.fvar h]) .default)
      let type ← instantiateMVars type
      if value.hasExprMVar || value.hasFVar || value.hasSorry then
        throwError "svm_segment: the proof is not complete"
      addDecl <| .thmDecl { name := part, levelParams := [], type, value }
      discard <| IO.wait (← getEnv).checked
      Segments.note state k "kernel has checked all"

end LeanSVM.Compiler.Meaning
