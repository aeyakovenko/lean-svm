import Real
import Lean

set_option autoImplicit false

open Lean Elab Command

/-- Term size and a fresh kernel check of one theorem. -/
def sizeAndTime (n : Name) : CoreM Unit := do
  let env ← getEnv
  let some (.thmInfo t) := env.find? n | return
  let size ← t.value.numObjs
  let decl := Declaration.thmDecl { t with name := n ++ `again }
  let t0 ← IO.monoMsNow
  withOptions (fun o => o.setBool `Elab.async false) <| addDecl decl
  IO.println s!"{n}: {size} objects, kernel {(← IO.monoMsNow) - t0} ms"

run_cmd liftCoreM do
  let env ← getEnv
  let blocks := env.constants.map₁.toList.filterMap fun (n, _) =>
    if n.isStr && (n.getString!.startsWith "join" || n == `entryBlock) && n.getPrefix.isAnonymous
      && (env.find? n matches some (.thmInfo _)) then some n else none
  for n in (blocks.toArray.qsort (fun a b => a.toString < b.toString)).toList do sizeAndTime n
  for n in [``code_eq, ``typed_eq, ``eq_bump, ``eq_sum, ``eq_entry] do sizeAndTime n
