import Lean
open Lean Elab

def rssMB : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  for l in s.splitOn "\n" do
    if l.startsWith "VmHWM:" then
      return ((l.dropWhile (!·.isDigit)).takeWhile (·.isDigit)).toString.toNat! / 1024
  return 0

unsafe def main (args : List String) : IO Unit := do
  let file := args[0]!
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let t0 ← IO.monoMsNow
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := Elab.async.set (maxRecDepth.set {} 1000000) false
  let (env, messages) ← processHeader header opts messages inputCtx
  IO.println s!"import {(← IO.monoMsNow) - t0} ms rss {← rssMB} MB"
  let mut st : Frontend.State := { commandState := Command.mkState env messages opts, parserState, cmdPos := parserState.pos }
  let mut known : NameSet := {}
  let mut done := false
  while !done do
    let before := st.commandState.env
    let t ← IO.monoMsNow
    let (d, st') ← (Frontend.processCommand.run { inputCtx }).run st
    st := st'
    done := d
    let dt := (← IO.monoMsNow) - t
    let env := st.commandState.env
    let new := env.constants.map₂.foldl (init := ([] : List Name)) fun acc n _ =>
      if before.constants.map₂.contains n || known.contains n then acc else n :: acc
    -- kernel re-check of each new theorem / definition, to separate kernel time
    let mut kern : List (Name × Nat) := []
    for n in new do
      known := known.insert n
      let some ci := env.find? n | continue
      let decl? : Option Declaration := match ci with
        | .thmInfo v => some (.thmDecl { v with name := n ++ `again })
        | .defnInfo v => some (.defnDecl { v with name := n ++ `again })
        | _ => none
      let some decl := decl? | continue
      let tk ← IO.monoMsNow
      match env.addDeclCore 0 1000000 decl none with
      | .ok _ => pure ()
      | .error _ => kern := (n ++ `ERR, 0) :: kern
      let dk := (← IO.monoMsNow) - tk
      if dk ≥ 100 then kern := (n, dk) :: kern
    for m in st.commandState.messages.toList do
      if m.severity matches .error then IO.println ((← m.toString).take 600).toString
    if dt ≥ 0 && !new.isEmpty then
      let names := new.filter fun n => !n.isInternalDetail
      IO.println s!"cmd {names.take 3} {dt} ms rss {← rssMB} MB kernel {kern}"
  for m in st.commandState.messages.toList do
    if m.severity matches .error then IO.println (← m.toString)
  IO.println s!"total {(← IO.monoMsNow) - t0} ms rss {← rssMB} MB"
  IO.Process.exit 0
