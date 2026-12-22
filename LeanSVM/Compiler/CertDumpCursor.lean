/-
  LeanSVM.Compiler.CertDumpCursor (`lean-svm#127`):
  Offline synthesis of the `CursorReplayBundle` emitted by `CertDump`. The result is only a
  candidate: `checkCursorReplayBundleWith` decides whether it is accepted.
-/
import LeanSVM.Compiler.ReplayLayout

set_option autoImplicit false

namespace LeanSVM.Compiler.CertDumpCursor

open LeanSVM LowerSource LowerCertificate LowerReachEndToEnd

/-- Forward dataflow state of the source bump cursor at one lowering node. -/
private structure CursorFlow where
  delta : UInt64 := 0
  consts : List (MonoVar × UInt64) := []
  wraps : List MonoVar := []
  ptrs : List MonoVar := []
  deriving Inhabited

/-- Stack offsets, `uint64` constants and stack-pointer variables per node, plus the offset at
    `ret` of each helper. Follows `checkNodeFrontier`: `ret` has no successors, constants are
    intersected at joins and dropped across calls, and a call resumes at the callee's exit offset.
    Regions no edge reaches start at offset zero so their constants are still collected.
    A helper whose returns disagree keeps the first offset, and the checker then rejects it. -/
private def flowCursor (ctx : LowerCtx) : Array CursorFlow × List (String × UInt64) := Id.run do
  let nCount := ctx.cert.nodes.size
  let mut st : Array (Option CursorFlow) := Array.replicate nCount none
  let mut exits : List (String × UInt64) := []
  if ctx.cert.entry < nCount then
    st := st.set! ctx.cert.entry (some {})
  for _ in [:3 * nCount + 2] do
    let mut changed := false
    for i in [:nCount] do
      let some (some cur) := st[i]? | continue
      let some node := ctx.cert.nodes[i]? | continue
      if let .ret _ := node.srcCode then
        if let some label := node.irLoc.helperLabel? then
          if (exits.lookup label).isNone then
            exits := (label, cur.delta) :: exits
            changed := true
      let edges : List (Nat × CursorFlow) := Id.run do
        let drop (dst : MonoVar) : CursorFlow :=
          { cur with consts := cur.consts.filter (·.1 != dst), wraps := cur.wraps.filter (· != dst),
                     ptrs := cur.ptrs.filter (· != dst) }
        let plain (f : CursorFlow) := node.succs.map fun j => (j, f)
        match node.srcCode with
        | .letBind dst (.atom (.lit (.uint64 w))) _ =>
          return plain { drop dst with consts := (dst, w) :: (drop dst).consts }
        | .letBind dst (.proj 0 src) _ =>
          let f := drop dst
          return plain (if cur.wraps.contains src then { f with ptrs := dst :: f.ptrs } else f)
        | .letBind dst (.app fn args) body =>
          match LowerSemantics.findDecl ctx.source fn with
          | some d =>
            let mut out : List (Nat × CursorFlow) := []
            for cid in node.succs do
              let some callee := ctx.cert.nodes[cid]? | continue
              if callee.srcCode == d.body then
                out := (cid, { delta := cur.delta }) :: out
                if let some exit := callee.irLoc.helperLabel?.bind (fun l => exits.lookup l) then
                  for rid in node.succs do
                    if ctx.cert.nodes[rid]?.map (·.srcCode) == some body then
                      out := (rid, { drop dst with delta := exit, consts := [] }) :: out
            return out
          | none =>
            let f := drop dst
            if fn == `LeanSVM.rawStackAlloc then
              let w? : Option UInt64 := match args.head? with
                | some (.lit (.uint64 w)) => some w
                | some (.var v) => cur.consts.lookup v
                | _ => none
              let delta := match w? with
                | some w => cur.delta - LowerStackAlloc.sourceAlign8 w
                | none => cur.delta
              return plain { f with delta, wraps := dst :: f.wraps }
            else if fn == `UInt64.add || fn == `UInt64.sub then
              let isStack : Bool := match args.head? with
                | some (.var v) => cur.ptrs.contains v
                | _ => false
              return plain (if isStack then { f with ptrs := dst :: f.ptrs } else f)
            else return plain f
        | .letBind dst _ _ => return plain (drop dst)
        | .jp _ _ _ _ => return plain cur
        | .jmp _ _ => return plain { cur with consts := [] }
        | .cases scrut alts _ =>
          let ptrs := if cur.wraps.contains scrut then
              match alts.find? (·.1 == 0) with
              | some (_, ptrV :: _, _) => ptrV :: cur.ptrs.filter (· != ptrV)
              | _ => cur.ptrs
            else cur.ptrs
          return plain { cur with consts := [], ptrs }
        | .ret _ | .unreach => return []
      for (j, next) in edges do
        if j < nCount then
          match st[j]! with
          | none =>
            st := st.set! j (some next)
            changed := true
          | some old =>
            let consts := old.consts.filter next.consts.contains
            if consts.length != old.consts.length then
              st := st.set! j (some { old with consts })
              changed := true
    -- `succs` omits some continuations: seed the first node no edge reaches.
    if !changed then
      match st.findIdx? (·.isNone) with
      | some i => st := st.set! i (some {})
      | none => break
  return (st.map (·.getD {}), exits)

/-- Synthesize a `CursorReplayBundle`, starting from `ReplayLayout.inferCursor` and falling back
    to forward frontier, constant, and live-stack-pointer propagation when the program uses
    `rawStackAlloc`. `sol_sha256` nodes may read stack slices exactly when the program allocates. -/
def inferCursorAuto (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx)
    (layout : RuntimeFrameSafety.FrameLayoutCert) : CursorReplayBundle := Id.run do
  let base := ReplayLayout.inferCursor ctx layout
  if checkCursorReplayBundleWith rf base ctx then
    return base
  let (flow, exits) := flowCursor ctx
  let nodes := ctx.cert.nodes.toList
  let allocNodes := (Array.range ctx.cert.nodes.size).map fun i =>
    let retD? := (ctx.cert.nodes[i]?.bind (·.irLoc.helperLabel?)).map fun label =>
      (exits.lookup label).getD flow[i]!.delta
    LowerReachAlloc.NodeFrontier.mk flow[i]!.delta retD?
  let constEntries : List (Nat × MonoVar × UInt64) :=
    (List.range flow.size).flatMap fun i => flow[i]!.consts.map fun p => (i, p.1, p.2)
  let maxBump := flow.foldl (fun acc f =>
    if f.delta == 0 then acc else max acc ((0 - f.delta).toNat)) 0
  let usesAlloc := nodes.any fun n => match n.srcCode with
    | .letBind _ (.app fn _) _ => fn == `LeanSVM.rawStackAlloc
    | _ => false
  let mut accLoads : List Nat := []
  let mut stackLoads : List Nat := []
  for n in nodes do
    match n.srcCode with
    | .letBind _ (.app fn args) _ =>
      if (LowerSemantics.loadOps.lookup fn).isSome then
        let isStack : Bool := match args.head? with
          | some (.var v) => ((flow[n.id]?.map (·.ptrs)).getD []).contains v
          | _ => false
        if isStack then stackLoads := stackLoads ++ [n.id]
        else accLoads := accLoads ++ [n.id]
    | _ => pure ()
  let shaNodes := nodes.filterMap fun n => match n.srcCode with
    | .letBind _ (.externCall "sol_sha256" _) _ => some n.id
    | _ => none
  -- Externs the boundary checker does not discharge itself are listed, which makes
  -- `NamedFrontendTcb.extraSyscalls` a real obligation for them (never assumed away).
  let extraSyms := (nodes.filterMap fun n => match n.srcCode with
    | .letBind _ (.externCall sym _) _ =>
      if isAutoSafeSyscall sym || sym == "sol_sha256" then none else some sym
    | _ => none).eraseDups
  return {
    frame := layout,
    alloc := { nodes := allocNodes, constU64 := constEntries },
    clock := { buf1Off := -56, buf2Off := -96, maxSrcBump := maxBump, minSpillBase := layout.maxFrameBytes },
    loads := {
      allowedLoadNodes := accLoads,
      allowedShaNodes := if usesAlloc then [] else shaNodes,
      extraSyscallSyms := extraSyms,
      allowedStackLoadNodes := stackLoads,
      allowedStackShaNodes := if usesAlloc then shaNodes else [] } }

end LeanSVM.Compiler.CertDumpCursor
