import LeanSVM.Compiler.CertDump
open Lean LeanSVM LeanSVM.Compiler LowerSource LowerCertificate

def main (args : List String) : IO Unit := do
  let [modS, entryS] := args | throw (IO.userError "usage")
  initSearchPath (← findSysroot)
  let sp0 ← searchPathRef.get
  searchPathRef.set ((".lake/build/lib/lean" : System.FilePath) ::
    (".lake/packages/lean-svm/.lake/build/lib/lean" : System.FilePath) :: sp0)
  let env ← importModules #[{ module := modS.toName }] {}
  match compileEntrypointCertifiedStrict env entryS.toName with
  | .error e => IO.println s!"compile error {e}"
  | .ok res =>
    let some ev := res.lowerEvidence? | IO.println "no evidence"
    let ns := ev.lowerCert.nodes.toList
    let sizes := ns.map (·.varMap.length)
    let labels := (ns.map (·.irLoc.helperLabel?)).eraseDups
    let per := labels.map fun l =>
      let f := ns.filter (·.irLoc.helperLabel? == l)
      (f.length, f.foldl (fun a n => max a n.varMap.length) 0)
    let total := sizes.foldl (· + ·) 0
    let sq := sizes.foldl (fun a s => a + s * s) 0
    let sorted := per.toArray.qsort (fun a b => a.1 > b.1)
    IO.println s!"nodes {ns.length} functions {labels.length} varMap mean {total / ns.length} max {sizes.foldl max 0} sum {total} sumsq {sq}"
    IO.println s!"largest functions (nodes, max varMap): {sorted.toList.take 8}"
