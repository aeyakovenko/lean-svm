import LeanSVM.Compiler.CertDump
import LeanSVM.Compiler.ReturnDataDischarge
import LeanSVM.Compiler.ClockDischarge
import LeanSVM.Compiler.CertKernel
set_option autoImplicit false
open Lean LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerReachEndToEnd LowerSemantics LowerStackAlloc HostSafeCert LeanSVM.Compiler.Proofs LowerHelperABI

def say (s : String) : IO Unit := do
  IO.println s; (← IO.getStdout).flush

structure BlockW where
  id : BlockId
  succs : List BlockId
  items : List (Nat × String)   -- bytes, what

def termSuccs : LeanSVM.Compiler.Term → List BlockId
  | .jmp t _ => [t]
  | .br _ t _ e _ => [t, e]
  | .brCmp _ _ _ t _ e _ => [t, e]
  | .brCmpImm _ _ _ t _ e _ => [t, e]
  | _ => []

partial def reach (g : Std.HashMap Nat (List Nat)) (todo : List Nat) (seen : Std.HashSet Nat) : Std.HashSet Nat :=
  match todo with
  | [] => seen
  | x :: rest =>
    let ns := (g.getD x []).filter (!seen.contains ·)
    reach g (ns ++ rest) (ns.foldl (·.insert ·) seen)

/-- bytes on the worst path with every loop body counted once, the path's items, and the loops that allocate -/
def analyse (bs : Array BlockW) (entryId : Nat) (wantPath : Bool := true) : Nat × List String × List (Nat × List String) := Id.run do
  let ids := bs.toList.map (·.id)
  let g : Std.HashMap Nat (List Nat) := bs.foldl (fun m b => m.insert b.id (b.succs.map id)) {}
  let r : Std.HashMap Nat (Std.HashSet Nat) := ids.foldl (fun m i => m.insert i (reach g [i] {})) {}
  let comp : Std.HashMap Nat Nat := ids.foldl (fun m i =>
    let same := (r.getD i {}).toList.filter fun j => (r.getD j {}).contains i
    m.insert i (same.foldl min i)) {}
  let w : Std.HashMap Nat (Nat × List String) := bs.foldl (fun m b =>
    let c := comp.getD b.id 0
    let (n, l) := m.getD c (0, [])
    m.insert c (n + (b.items.map (·.1)).foldl (·+·) 0, l ++ b.items.map (·.2))) {}
  let succC : Std.HashMap Nat (List Nat) := bs.foldl (fun m b =>
    let c := comp.getD b.id 0
    let ns := (b.succs.map fun s => comp.getD s 0).filter (· != c)
    m.insert c (((m.getD c []) ++ ns).eraseDups)) {}
  let comps := (ids.map fun i => comp.getD i 0).eraseDups
  let mut best : Std.HashMap Nat (Nat × List String) := {}
  for _ in [:if wantPath then comps.length + 1 else 0] do
    let mut changed := false
    for c in comps do
      let (n, l) := w.getD c (0, [])
      let (m, ml) := (succC.getD c []).foldl (fun a s => let v := best.getD s (0, []); if v.1 > a.1 then v else a) (0, [])
      if (best.getD c (0, [])).1 != n + m then
        best := best.insert c (n + m, l ++ ml); changed := true
    unless changed do break
  let loops := comps.filterMap fun c =>
    let cyc := (g.getD c []).any fun s => (r.getD s {}).contains c || s == c
    let (n, l) := w.getD c (0, [])
    if cyc && n > 0 then some (n, l) else none
  let (n, l) := best.getD (comp.getD entryId 0) (0, [])
  return (n, l, loops)

def main (args : List String) : IO Unit := do
  let [modS, entryS] := args | throw (IO.userError "usage")
  initSearchPath (← findSysroot)
  let sp0 ← searchPathRef.get
  searchPathRef.set ((".lake/build/lib/lean" : System.FilePath) ::
    (".lake/packages/lean-svm/.lake/build/lib/lean" : System.FilePath) :: sp0)
  let env ← importModules #[{ module := modS.toName }] {}
  match compileEntrypointCertifiedStrict env entryS.toName with
  | .error e => say s!"STRICT compile error: {e}"
  | .ok res =>
  let some ev := res.lowerEvidence? | say "no evidence"
  let ctx : LowerCtx := ⟨ev.monoProg, ev.rodata, res.rawProg, ev.lowerCert⟩
  let rf := LowerRegFacts.computeRegFacts ctx.target
  let allocs := ctx.cert.nodes.toList.filterMap fun n => match n.srcCode with
    | .letBind _ (.app fn [sizeAtom, _]) _ =>
      if fn == `LeanSVM.rawStackAlloc then
        let sz := allocSize? (LowerRegFacts.atLoc ctx.target rf n.irLoc) n.varMap sizeAtom
        some (n.irLoc.helperLabel?, n.irLoc.blockId, n.irLoc.stmtIdx, sz.map (·.toNat))
      else none
    | _ => none
  let allocs := allocs.foldl (fun acc a =>
    if acc.any (fun b => b.1 == a.1 && b.2.1 == a.2.1 && b.2.2.1 == a.2.2.1) then acc else acc ++ [a]) []
  say s!"alloc places={allocs.length} unknownSize={allocs.countP (·.2.2.2.isNone)} sumBytes={(allocs.map fun a => ((a.2.2.2.getD 0) + 7) / 8 * 8).foldl (·+·) 0}"
  let funcs : List (Option String × Func) :=
    (none, res.rawProg.entry) :: res.rawProg.helpers.toList.map fun f => (some f.labelPrefix, f)
  let nameOf (l : String) : String := (res.rawProg.helpers.toList.find? (·.labelPrefix == l)).map (·.name) |>.getD l
  let mut tot : Std.HashMap String Nat := {}
  let mut out : Std.HashMap String (Nat × List String × List (Nat × List String)) := {}
  for _ in [:64] do
    let mut changed := false
    for (lbl, f) in funcs do
      let bs := f.blocks.map fun b =>
        let own := allocs.filterMap fun a =>
          if a.1 == lbl && a.2.1 == b.id then
            let n := ((a.2.2.2.getD 0) + 7) / 8 * 8; some (n, s!"alloc {n}") else none
        let calls := b.stmts.toList.filterMap fun s => match s with
          | .call _ t _ => let n := tot.getD t 0; if n > 0 then some (n, s!"{nameOf t} {n}") else none
          | _ => none
        ({ id := b.id, succs := termSuccs b.term, items := own ++ calls } : BlockW)
      let res' := analyse bs ((f.blocks[0]?.map (·.id)).getD 0)
      let key := lbl.getD "ENTRY"
      if tot.getD key 0 != res'.1 then changed := true
      tot := tot.insert key res'.1
      out := out.insert key res'
    unless changed do break
  for (lbl, f) in funcs do
    let key := lbl.getD "ENTRY"
    let (n, items, loops) := out.getD key (0, [], [])
    if n > 0 then
      say s!"FN {f.name} total={n} path=[{", ".intercalate items}]"
      for (ln, l) in loops do say s!"  LOOP perIteration<={ln} [{", ".intercalate l}]"
  -- control: all loops, allocating or not
  let mut nLoops := 0
  for (_, f) in funcs do
    let bs := f.blocks.map fun b =>
      let calls := b.stmts.toList.filterMap fun s => match s with
        | .call _ t _ => some (0, s!"{nameOf t}={tot.getD t 0}")
        | _ => none
      ({ id := b.id, succs := termSuccs b.term, items := (1, "") :: calls } : BlockW)
    let (_, _, ls) := analyse bs ((f.blocks[0]?.map (·.id)).getD 0) false
    nLoops := nLoops + ls.length
    for (n, l) in ls do say s!"ANYLOOP {f.name} blocks={n} calls=[{", ".intercalate (l.filter (· != "")).eraseDups}]"
  say s!"LOOPS total={nLoops} blocksUnreachedAlloc={allocs.countP fun a => !(funcs.any fun (l, f) => l == a.1 && f.blocks.any (·.id == a.2.1))}"
  -- entry dispatch: each allocating call of the entry
  for b in res.rawProg.entry.blocks do
    for s in b.stmts do
      if let .call _ t _ := s then
        say s!"ENTRYCALL {nameOf t} {tot.getD t 0}"
  say "DONE"
