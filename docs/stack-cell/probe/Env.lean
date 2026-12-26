import LeanSVM.Compiler.Lower
open Lean Lean.Compiler.LCNF
set_option autoImplicit false

partial def used (c : Code .pure) (acc : Array Name) : Array Name :=
  match c with
  | .let d k =>
    let acc := match d.value with | .const n _ _ => acc.push n | _ => acc
    used k acc
  | .fun d k => used k (used d.value acc)
  | .jp d k => used k (used d.value acc)
  | .cases cs => cs.alts.foldl (fun a alt => used alt.getCode a) acc
  | _ => acc

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let sp0 ← searchPathRef.get
  searchPathRef.set ((".lake/build/lib/lean" : System.FilePath) :: sp0)
  let env ← importModules (args.toArray.map fun m => { module := m.toName }) {}
  let mut decls : Std.HashMap Name (Array Name) := {}
  let mut modOf : Std.HashMap Name Name := {}
  let mut fnParams : Std.HashSet Name := {}
  let names := env.header.moduleNames
  for i in [0:names.size] do
    let m := names[i]!
    let r := m.getRoot
    unless r == `LeanSVM || r == `Examples || r == `LoopCtl do continue
    for d in monoExt.getModuleEntries env i do
      if let .code c := d.value then
        decls := decls.insert d.name (used c #[])
        modOf := modOf.insert d.name m
        if d.params.any (·.type.isForall) then fnParams := fnParams.insert d.name
  -- who allocates
  let base : List Name := [`LeanSVM.rawStackAlloc, `LeanSVM.stackAlloc]
  let mut alloc : Std.HashSet Name := base.foldl (·.insert ·) {}
  let mut changed := true
  while changed do
    changed := false
    for (n, us) in decls.toList do
      if !alloc.contains n && us.any alloc.contains then
        alloc := alloc.insert n; changed := true
  -- reachability among declarations, for recursion
  let reach (start : Name) : Std.HashSet Name := Id.run do
    let mut seen : Std.HashSet Name := {}
    let mut todo := (decls.getD start #[]).toList
    while !todo.isEmpty do
      match todo with
      | [] => pure ()
      | x :: rest =>
        todo := rest
        if !seen.contains x then
          seen := seen.insert x
          todo := (decls.getD x #[]).toList ++ todo
    return seen
  let mut reaches : Std.HashMap Name (Std.HashSet Name) := {}
  for (n, _) in decls.toList do reaches := reaches.insert n (reach n)
  let recs := decls.toList.map (·.1) |>.filter fun n => (reaches.getD n {}).contains n
  IO.println s!"declarations={decls.size} allocating={alloc.size - 2} recursive={recs.length}"
  -- every recursion that is a SolanaM program, with what it takes as code
  let rec strip : Expr → List Expr → List Expr × Expr
    | .forallE _ d b _, acc => strip b (acc ++ [d])
    | e, acc => (acc, e)
  let isM (e : Expr) : Bool := (strip e []).2.getAppFn.constName? == some `LeanSVM.SolanaM
  for n in recs do
    let some info := env.find? n | continue
    let (ps, res) := strip info.type []
    if res.getAppFn.constName? == some `LeanSVM.SolanaM then
      let code := ps.filter fun p => p.isForall && isM p
      let other := ps.filter fun p => p.isForall && !isM p
      IO.println s!"SLOOP {modOf.getD n .anonymous} {n} takesProgram={code.length} takesPureFn={other.length}"
  -- who hands code to a loop that was not specialised for it
  let loops : List Name := [`LeanSVM.Verify.findFirstSlotEarly, `LeanSVM.Verify.findAccountInTrail,
    `LeanSVM.Verify.arrayFindFirstFrom, `LeanSVM.Verify.StepLoop.steps, `LeanSVM.Verify.StepLoop.scan]
  for (n, us) in decls.toList do
    let called := us.toList.filter loops.contains
    if !called.isEmpty && !loops.contains n then
      let others := (us.toList.filter fun c => alloc.contains c).eraseDups
      IO.println s!"USER {modOf.getD n .anonymous} {n} loop={called.eraseDups} allocatingRefs={others}"
  for n in recs do
    let cyc := recs.filter fun m => (reaches.getD n {}).contains m && (reaches.getD m {}).contains n
    let callees := cyc.flatMap fun m => (decls.getD m #[]).toList
    let bad := (callees.filter fun c => alloc.contains c && !cyc.contains c).eraseDups
    let direct := cyc.any fun m => base.any ((decls.getD m #[]).contains ·)
    if !bad.isEmpty || direct then
      IO.println s!"LOOPALLOC {modOf.getD n .anonymous} {n} direct={direct} via={bad}"
    else if fnParams.contains n then
      IO.println s!"LOOPHIGHER {modOf.getD n .anonymous} {n}"
