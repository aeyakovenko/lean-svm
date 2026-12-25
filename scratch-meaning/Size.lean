import Eq2
import Lean
open Lean
run_cmd do
  let env ← getEnv
  for n in [``eq_bump, ``eq_sum, ``eq_entry, ``entry_typed, ``hT, ``source_ok] do
    let some v := (env.find? n).bind (·.value? (allowOpaque := true)) | pure ()
    let aux := env.constants.map₂.toList.filter (fun (k, _) => n.isPrefixOf k && k != n)
    let mut auxSize := 0
    for (_, c) in aux do
      if let some w := c.value? (allowOpaque := true) then auxSize := auxSize + (← w.numObjs)
    logInfo m!"{n}: {← v.numObjs} objects, {aux.length} auxiliaries with {auxSize}"
