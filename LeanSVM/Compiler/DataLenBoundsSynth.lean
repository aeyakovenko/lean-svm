/-
  LeanSVM.Compiler.DataLenBoundsSynth
  Executable worklist synthesizer `synthDataLenBoundsCert` for `checkDataLenBounds`
  (`aeyakovenko/lean-svm#136`).  Untrusted: every result is re-validated by the checker.
-/
import LeanSVM.Compiler.DataLenBoundsVC

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler

/-! ### Executable Worklist Certificate Synthesizer -/

/-- Join a candidate environment into block `bid`'s map entry, returning `(updatedMap, changed)`. -/
private def joinBlockEnv (envMap : List (BlockId × DataLenEnv)) (bid : BlockId)
    (cand : DataLenEnv) : List (BlockId × DataLenEnv) × Bool :=
  match assocGet envMap bid with
  | none => (assocSet envMap bid cand, true)
  | some old =>
    if cand.le old then (envMap, false)
    else (assocSet envMap bid (old.join cand), true)

/-- Push outgoing edges of `blk` under `env1` into the worklist state. -/
private def propagateTerm (blocks : List Block) (blk : Block) (env1 : DataLenEnv)
    (envMap : List (BlockId × DataLenEnv)) (wl : List BlockId) :
    Option (List (BlockId × DataLenEnv) × List BlockId) :=
  let pushEdge (st : List (BlockId × DataLenEnv) × List BlockId)
      (tgt : BlockId) (args : Array VReg) (e : DataLenEnv) :
      Option (List (BlockId × DataLenEnv) × List BlockId) :=
    match findBlockById? blocks tgt with
    | none => none
    | some tb =>
      if args.size == tb.params.size && listNoDupNat tb.params.toList then
        let (m', chg) := joinBlockEnv st.1 tgt (e.bindParams tb.params args)
        some (m', if chg then tgt :: st.2 else st.2)
      else none
  match blk.term with
  | .jmp tgt args => pushEdge (envMap, wl) tgt args env1
  | .br _ tBlk tArgs eBlk eArgs
  | .brCmp _ _ _ tBlk tArgs eBlk eArgs
  | .brCmpImm _ _ _ tBlk tArgs eBlk eArgs =>
    let (tEnv, eEnv) := refineTerm blk.term env1
    let (tOk, eOk) := termFeasible blk.term env1
    match (if tOk then pushEdge (envMap, wl) tBlk tArgs tEnv else some (envMap, wl)) with
    | none => none
    | some st1 => if eOk then pushEdge st1 eBlk eArgs eEnv else some st1
  | .ret _ | .unreach => some (envMap, wl)

/-- Bounded worklist abstract interpreter synthesizing a `FuncDataLenCert` for one function. -/
private def synthFuncWorklist (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (blocks : List Block) :
    Nat → List (BlockId × DataLenEnv) → List BlockId → Option (List (BlockId × DataLenEnv))
  | 0, _, _ => none
  | _ + 1, envMap, [] => some envMap
  | fuel + 1, envMap, bid :: rest =>
    match findBlockById? blocks bid, assocGet envMap bid with
    | some blk, some env0 =>
      match checkAndStepStmts numSlots curRank helpers helperCerts blk.stmts.toList env0 with
      | none => none
      | some env1 =>
        match propagateTerm blocks blk env1 envMap rest with
        | none => none
        | some (envMap', wl') =>
          synthFuncWorklist numSlots curRank helpers helperCerts blocks fuel envMap' wl'
    | _, _ => none

/-- Compute the smallest `minSlots` covering all slot indices referenced in a block table. -/
private def neededSlotsOfBlocks (bs : List (BlockId × DataLenEnv)) : Nat :=
  bs.foldl (fun acc (_, env) =>
    let rMax := env.regs.foldl (fun a p => match p.2.slot? with | some s => max a (s + 1) | none => a) acc
    env.minLen.foldl (fun a p => max a (p.1 + 1)) rMax) 0

/-- Synthesize a `FuncDataLenCert` for `f` given its parameter contract. -/
def synthFuncDataLenCert (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (f : Func) (paramKinds : Array PtrKind) (paramMinLens : List (Nat × Nat) := [])
    (retKind : PtrKind := .unknown) : Option FuncDataLenCert :=
  let initEnv := DataLenEnv.ofParams f.params paramKinds paramMinLens
  let fuel := (f.blocks.size + 1) * 32
  match synthFuncWorklist numSlots curRank helpers helperCerts f.blocks.toList fuel [(0, initEnv)] [0] with
  | none => none
  | some envMap =>
    let fcert : FuncDataLenCert :=
      { paramKinds := paramKinds
        paramMinLens := paramMinLens
        retKind := retKind
        rank := curRank
        blocks := envMap }
    if checkFuncDataLenBounds numSlots helpers helperCerts f fcert then some fcert else none

/-- Synthesize and check a certificate using at most `maxSlots` account slots. -/
private def synthAtMaxSlots (prog : Program) (maxSlots : Nat)
    (helperSpecs : List (String × Array PtrKind × List (Nat × Nat) × PtrKind))
    (ixParam : Bool) :
    Option DataLenBoundsCert :=
  let helpers := prog.helpers.toList
  let helperCerts? : Option (Nat × List (String × FuncDataLenCert)) :=
    helpers.foldlM (fun (r, acc) hf =>
      match assocGet helperSpecs hf.labelPrefix with
      | none => some (r, acc)
      | some (pk, pml, rk) =>
        match synthFuncDataLenCert maxSlots r helpers acc hf pk pml rk with
        | none => none
        | some hc => some (r + 1, (hf.labelPrefix, hc) :: acc)) (0, [])
  match helperCerts? with
  | none => none
  | some (entryRank, hcerts) =>
    let entryParams : Array PtrKind :=
      if prog.entry.params.size == 0 then #[]
      else if ixParam && decide (2 ≤ prog.entry.params.size) then
        #[.inputPtr, .ixData 0] ++ Array.replicate (prog.entry.params.size - 2) .unknown
      else #[.inputPtr] ++ Array.replicate (prog.entry.params.size - 1) .unknown
    match synthFuncDataLenCert maxSlots entryRank helpers hcerts prog.entry entryParams [] .unknown with
    | none => none
    | some ecert =>
      let used := max (neededSlotsOfBlocks ecert.blocks)
        (hcerts.foldl (fun a p => max a (neededSlotsOfBlocks p.2.blocks)) 0)
      let cands := (List.range (maxSlots + 1)).filter (fun n => used ≤ n)
      match cands.find? (fun n => checkDataLenBounds { minSlots := n, entry := ecert, helpers := hcerts } prog) with
      | some n => some { minSlots := n, entry := ecert, helpers := hcerts }
      | none => none

/-- Synthesize a `DataLenBoundsCert` for `prog` and validate it with `checkDataLenBounds`.
    A one-slot limit is tried first, so that a walk over a runtime account count does not demand
    more accounts than the program reads.
    `ixParam` types the second entry register as the instruction-data pointer (SIMD-0321). Such a
    certificate is covered only by the `ValidDataLenIxEntry` soundness theorem.
    Only helpers with a contract in `helperSpecs` get a certificate.  Helpers without one are
    skipped: no unknown-parameter certificate is synthesized for them. -/
def synthDataLenBoundsCert (prog : Program) (maxSlots : Nat := 16)
    (helperSpecs : List (String × Array PtrKind × List (Nat × Nat) × PtrKind) := [])
    (ixParam : Bool := false) :
    Option DataLenBoundsCert :=
  match synthAtMaxSlots prog (min 1 maxSlots) helperSpecs ixParam with
  | some c => some c
  | none => synthAtMaxSlots prog maxSlots helperSpecs ixParam

end LeanSVM.Compiler.DataLenBounds
