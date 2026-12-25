import Lean
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.SpillCertSynth
import LeanSVM.Compiler.ReplayLayout
import LeanSVM.Compiler.CellNormal
import LeanSVM.Compiler.Optimize

open Lean LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs

namespace Diag
open LeanSVM.Compiler.SpillReachability
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler Proofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramBlockRefinement ProgramCallRefinement
open ProgramEndToEnd CertifiedAdmissibility
open SpillSafeProofs SpillTransfer RuntimeFrameSafety
open Lean Elab Command in
def syscallPostEnv (useWalk : Bool) (env : SpillEnv) (dst? : Option VReg) : SpillEnv :=
  let base := match dst? with | some d => env.set d .unknown | none => env
  if useWalk then ⟨base.entries, base.affRels, [], []⟩ else base
abbrev AccessFn := Nat → Int → Int → Nat → SpillEnv → List (Int × Int) → Stmt → Bool
structure SpillCheckOps where
  acc       : AccessFn
  boxSpills : Nat → Option (List (Int × Int) × List (Int × Int)) := fun _ => none
def SpillCheckOps.boxCtx (ops : SpillCheckOps) (u : Nat) (spLo spHi : Int) : Option BoxCallCtx :=
  (ops.boxSpills u).map fun ivs => (spLo, spHi, ivs.1, ivs.2)
def callMaxAcc (useWalk : Bool) (env : SpillEnv) : Nat :=
  if useWalk then env.maxAccCountGe else 0
def stepSpillStmtWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (stackAllocBytes : Nat) (st : SpillEnv × List (Int × Int) × Bool) :
    Stmt → Option (SpillEnv × List (Int × Int) × Bool)
  | .syscall dst? sym args =>
      some (syscallPostEnv cert.useAccWalk st.1 dst?,
        writtenAfterStmt spLo spHi cert.frameLo stackAllocBytes st.1 st.2.1 (.syscall dst? sym args),
        if cert.useAccWalk then spillStmtClean spLo spHi st.1 (.syscall dst? sym args) st.2.2 else st.2.2)
  | .call dst? fnLabel args => match lookupKey cert.helpers fnLabel with
      | none => none
      | some hfc =>
          let preserveRet := cert.useAccWalk && hfc.summary.preservesAccClean
          let bCtx? := acc.boxCtx u spLo spHi
          let postEnv := outSlots st.1 args (callPostEnv cert.useAccWalk st.1 dst? hfc.summary args
            (spillValLeCall bCtx? st.2.1 (callMaxAcc cert.useAccWalk st.1) (cert.useAccWalk && st.1.hasAcc0NonDup)))
          let postClean := if cert.useAccWalk && !preserveRet then false else st.2.2
          let calW := callCallerWrites spLo spHi st.1 args dst?
            (hfc.summary.calleeWrites ++ hfc.calleeWritesEq0 ++ hfc.calleeWritesNe0)
            (hfc.calleeBoxWrites ++ hfc.calleeBoxWritesEq0 ++ hfc.calleeBoxWritesNe0)
          if (!cert.useAccWalk || !hfc.summary.entryClean || st.2.2) &&
              checkSpillCallSummary 0 4096 st.1 (callPostEnv cert.useAccWalk st.1 dst? hfc.summary args (spillValLeCall bCtx? st.2.1 (callMaxAcc cert.useAccWalk st.1) (cert.useAccWalk && st.1.hasAcc0NonDup))) dst? args hfc.summary st.2.1 cert.useAccWalk bCtx? &&
              acc.acc u spLo spHi stackAllocBytes st.1 calW (.call dst? fnLabel args) then
            some (postEnv,
              writtenInsertList (instBoxWrites spLo spHi st.1 args dst? hfc.calleeBoxWrites)
                (writtenAfterCall hfc.summary.calleeWrites st.2.1),
              postClean)
          else none
  | s => let postEnv := spillStmtEnvRangeC spLo spHi cert.frameLo stackAllocBytes st.1 s cert.useAccWalk st.2.2
      let postW := writtenAfterStmt spLo spHi cert.frameLo stackAllocBytes st.1 st.2.1 s
      let postClean := spillStmtClean spLo spHi st.1 s st.2.2
      if checkSpillStmtRange spLo spHi cert.frameLo stackAllocBytes st.1 (spillStmtEnvRange spLo spHi cert.frameLo stackAllocBytes st.1 s cert.useAccWalk st.2.2) s cert.useAccWalk st.2.2 &&
          acc.acc u spLo spHi stackAllocBytes st.1 st.2.1 s then some (postEnv, postW, postClean) else none
def runSpillStmtsWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (stackAllocBytes : Nat) : SpillEnv × List (Int × Int) × Bool → List Stmt →
    Option (SpillEnv × List (Int × Int) × Bool)
  | st, [] => some st
  | st, s :: rest =>
      (stepSpillStmtWith acc cert u spLo spHi stackAllocBytes st s).bind
        (runSpillStmtsWith acc cert u spLo spHi stackAllocBytes · rest)
def refineCondNonDup (env : SpillEnv) (d : VReg) (rs : List VReg)
    (acc0Nd : Bool) : SpillEnv :=
  let e1 := env.refineNonDup rs
  if acc0Nd then e1.refineAcc0NonDup d else e1
def checkBranchTerm (cleanSet : List BlockId) (fc : SpillFuncCert) (blocks : Array Block)
    (exitSt : SpillEnv × List (Int × Int) × Bool) (t : LeanSVM.Compiler.Term)
    (tB : BlockId) (tA : Array VReg) (eB : BlockId) (eA : Array VReg)
    (useWalk : Bool := false) (allowWalkStep : Bool := true)
    (condW : CondWrites := none) (condND : CondNonDup := none) : Bool :=
  checkEdgeTo cleanSet fc blocks
    (applyCondNonDup (spillRefineBranch exitSt.1 t true useWalk) condND t true useWalk)
    (applyCondWrites exitSt.2.1 condW t true) exitSt.2.2 tB tA useWalk allowWalkStep &&
  checkEdgeTo cleanSet fc blocks
    (applyCondNonDup (spillRefineBranch exitSt.1 t false useWalk) condND t false useWalk)
    (applyCondWrites exitSt.2.1 condW t false) exitSt.2.2 eB eA useWalk allowWalkStep
def termTargets : LeanSVM.Compiler.Term → List BlockId
  | .jmp tgt _ => [tgt]
  | .br _ tB _ eB _ | .brCmp _ _ _ tB _ eB _ | .brCmpImm _ _ _ tB _ eB _ => [tB, eB]
  | _ => []
def computeWalkCleanBlocks (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (fc : SpillFuncCert) (f : Func) : List BlockId :=
  if !cert.useAccWalk || !(u == 0 || fc.summary.entryClean) then []
  else
    let selfClean : List BlockId :=
      f.blocks.toList.filterMap fun b =>
        match lookupKey fc.blocks b.id with
        | some e =>
          match runSpillStmtsWith acc cert u spLo spHi f.stackAllocBytes
              (e, blockWritten fc b.id, true) b.stmts.toList with
          | some (_, _, true) => some b.id
          | _ => none
        | none => none
    let rec go : Nat → List BlockId → List BlockId
      | 0, cur => cur
      | fuel + 1, cur =>
        let next := f.blocks.toList.foldl (fun s b =>
          if b.id ∈ s && b.id ∈ selfClean then s
          else s.filter (fun id => !(id ∈ termTargets b.term))) cur
        if next.length == cur.length then next else go fuel next
    go f.blocks.size (f.blocks.toList.map (·.id))
def stmtsPreserveClean (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat)
    (spLo spHi : Int) (sa : Nat) : SpillEnv × List (Int × Int) → List Stmt → Bool
  | _, [] => true
  | (e, w), s@(.call _ fnLabel _) :: rest =>
      match lookupKey cert.helpers fnLabel, stepSpillStmtWith acc cert u spLo spHi sa (e, w, false) s with
      | some hfc, some (e', w', _) =>
          hfc.summary.preservesAccClean && stmtsPreserveClean acc cert u spLo spHi sa (e', w') rest
      | _, _ => false
  | (e, w), s :: rest =>
      spillStmtClean spLo spHi e s true &&
      match stepSpillStmtWith acc cert u spLo spHi sa (e, w, false) s with
      | some (e', w', _) => stmtsPreserveClean acc cert u spLo spHi sa (e', w') rest
      | none => false
def funcPreservesClean (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat)
    (spLo spHi : Int) (fc : SpillFuncCert) (f : Func) : Bool :=
  f.blocks.toList.all fun b =>
    match lookupKey fc.blocks b.id with
    | some e => stmtsPreserveClean acc cert u spLo spHi f.stackAllocBytes (e, blockWritten fc b.id) b.stmts.toList
    | none => false
def checkSpillBlockWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (cleanSet : List BlockId) (fc : SpillFuncCert) (f : Func) (b : Block) : Bool :=
  let initClean := !cert.useAccWalk || b.id ∈ cleanSet
  match lookupKey fc.blocks b.id with
  | none => false
  | some e =>
      match runSpillStmtsWith acc cert u spLo spHi f.stackAllocBytes
          (e, blockWritten fc b.id, initClean) b.stmts.toList with
      | none => false
      | some exitSt =>
          let exitBW := boxWrittenAfterStmts f.params fc.summary.calleeEntry (funcPreservesVReg f)
            (blockBoxWritten fc b.id) b.stmts.toList
          checkSpillTerm cleanSet fc f.blocks exitSt b.term cert.useAccWalk (!fc.summary.fixesWalkIdx)
            (lastCallCondWrites cert spLo spHi exitSt.1 b.stmts.toList)
            (lastCallCondNonDup cert b.stmts.toList) &&
          checkSpillBoxTerm fc exitSt.1 exitBW b.term
def checkSpillFuncWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (fc : SpillFuncCert) (f : Func) : Bool :=
  let cleanSet := computeWalkCleanBlocks acc cert u spLo spHi fc f
  decide (fc.summary.calleeParams = f.params) &&
  writtenLe fc.summary.calleeInit (blockWritten fc 0) &&
  (fc.summary.calleeWrites ++ fc.calleeWritesEq0 ++ fc.calleeWritesNe0).all (fun iv => decide (iv.2 ≤ -4096)) &&
  (!cert.useAccWalk || !(u == 0 || fc.summary.entryClean) || 0 ∈ cleanSet) &&
  (!cert.useAccWalk || !fc.summary.preservesAccClean ||
    (u != 0 && (fc.summary.entryClean || funcPreservesClean acc cert u spLo spHi fc f))) &&
  (!cert.useAccWalk || fc.nonDupParamsEq0.isEmpty ||
    (listNodup f.params.toList &&
      fc.nonDupParamsEq0.all fun i => match f.params[i]? with
        | some p => funcPreservesVReg f p
        | none => false)) &&
  boxWritesValid f fc &&
  (match lookupKey fc.blocks 0 with | some e => fc.summary.calleeEntry.le e | none => false) &&
  f.blocks.toList.all (checkSpillBlockWith acc cert u spLo spHi cleanSet fc f)
def checkSpillProgWith (acc : SpillCheckOps) (maxDepth : Nat) (initStackSp : Int)
    (cert : SpillProgCert) (p : Program) : Bool :=
  let (eLo, eHi) := nodeSpBounds initStackSp (depthsOfNode p maxDepth 0)
  decide (cert.frameLo ≤ 0x300000000) &&
  cert.entry.summary.calleeInit.isEmpty &&
  cert.entry.summary.calleeEntry.entries.all (fun kv => !kv.2.isCallerBox) &&
  cert.entry.summary.calleeEntry.stackSlots.all (fun sl => !sl.2.isCallerBox) &&
  cert.entry.summary.calleeEntry.boxSlots.all (fun bs => !bs.2.2.isCallerBox) &&
  checkSpillFuncWith acc cert 0 eLo eHi cert.entry p.entry &&
  (List.range p.helpers.size).all fun i =>
    match p.helpers[i]? with
    | none => false
    | some hf =>
      let ds := depthsOfNode p maxDepth (i + 1)
      if ds.isEmpty then true
      else match lookupKey cert.helpers hf.labelPrefix with
        | some hfc =>
          let (hLo, hHi) := nodeSpBounds initStackSp ds
          checkSpillFuncWith acc cert (i + 1) hLo hHi hfc hf
        | none => false
def frameOps (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (cert : SpillProgCert) (p : Program) : SpillCheckOps :=
  { acc := fun u lo hi sa e w s =>
      checkSpillAccessFrame lo hi cert.frameLo sa p.rodata.size
        (ancSpillIntervals p fcert ec hs u) (allReachSpillIntervalsFor p fcert ec hs u) e w s
    boxSpills := fun u => some (ancSpillIntervals p fcert ec hs u, allReachSpillIntervalsFor p fcert ec hs u) }
end Diag
open Diag LeanSVM.Compiler.SpillReachability LeanSVM.Compiler.SpillTransfer


abbrev FC := LeanSVM.Compiler.ProgramRefinement.FuncCert

def noSpill (f : Func) : FC :=
  let c := LeanSVM.Compiler.ProgramRefinement.buildFuncCert f
  { c with alloc := { c.alloc with totalStackBytes := LeanSVM.Compiler.ProgramBlockRefinement.fcBase c }, inCert := [], outCert := [] }

/-- Measurement only: a buffer of `alloc` is analysed as a stack buffer of its own. -/
def allocAsStack (f : Func) : Func := Id.run do
  let mut next : Int := 0
  let mut blocks := #[]
  for b in f.blocks do
    let mut stmts := #[]
    for s in b.stmts do
      match s with
      | .alloc d size =>
          stmts := stmts.push (.stackAddr d (-4096 + (next % 4088)).toInt16)
          next := next + ((size.toInt + 7) / 8) * 8
      | s => stmts := stmts.push s
    blocks := blocks.push { b with stmts }
  return { f with blocks, stackAllocBytes := if next == 0 then f.stackAllocBytes else 4096 }

def kindOf : LeanSVM.Compiler.Stmt → String
  | .load .. => "load" | .store .. => "store" | .storeImm .. => "storeImm" | .loadStack .. => "loadStack"
  | .storeStack .. => "storeStack" | .storeStackImm .. => "storeStackImm" | .rodataLoad .. => "rodataLoad"
  | .call _ n _ => s!"call" | .syscall _ n _ => s!"syscall {n}" | .alloc .. => "alloc" | _ => "other"

def valKind (v : SpillVal) : String :=
  (((reprStr v).replace "LeanSVM.Compiler.SpillVal." "").replace "\n" " ").takeWhile (· != ' ') |>.toString

def defStr (f : Func) (v : VReg) : String :=
  match f.blocks.toList.flatMap (fun b => b.stmts.toList.filter (fun s => s.defReg? == some v)) with
  | [s] => match s with
    | .binOp op .. => s!"binOp {reprStr op}" | .binImm op .. => s!"binImm {reprStr op}" | .load .. => "load"
    | .call _ .. => "call result" | .syscall .. => "syscall result" | .constImm .. => "const" | .mov .. => "mov"
    | .stackAddr .. => "stackAddr" | .cmp .. => "cmp" | _ => "other def"
  | _ => if f.params.contains v then "function param" else "block param"

partial def chainStr (f : Func) (env : SpillEnv) (v : VReg) (d : Nat) : String :=
  let val := if ["range","accWalkOff","ixBound","accWalk"].contains (valKind (env.get v)) then
      (((reprStr (env.get v)).replace "LeanSVM.Compiler.SpillVal." "").replace "\n" " ") else valKind (env.get v)
  if d == 0 then s!"v:{val}" else
  match f.blocks.toList.flatMap (fun b => b.stmts.toList.filter (fun s => s.defReg? == some v)) with
  | [s] => match s with
    | .binOp op _ l r => s!"{val}={reprStr op |>.replace "LeanSVM.Compiler.BinOp." ""}({chainStr f env l (d-1)}, {chainStr f env r (d-1)})"
    | .binImm op _ l i => s!"{val}={reprStr op |>.replace "LeanSVM.Compiler.BinOp." ""}({chainStr f env l (d-1)}, #{i})"
    | .load sz _ b o => s!"{val}=load{reprStr sz |>.replace "LeanSVM.SBPF.MemSize." ""}({chainStr f env b (d-1)}+{o})"
    | .constImm _ k => s!"k={k}"
    | .constRodata .. => "rodata"
    | .cmp .. => s!"{val}=cmp"
    | .call _ n _ => s!"{val}=call {n}"
    | .syscall _ n _ => s!"{val}=syscall {n}"
    | _ => s!"{val}=otherdef"
  | _ => if f.params.contains v then s!"{val}=param{f.params.toList.findIdx (· == v)}" else s!"{val}=blockparam"

def kindTerm : LeanSVM.Compiler.Term → String
  | .jmp .. => "jmp" | .brCmpImm op .. => s!"brCmpImm {reprStr op |>.replace "LeanSVM.Compiler.CmpOp." ""}" | .brCmp .. => "brCmp" | .br .. => "br" | _ => "other"

structure Res where
  chains : Array String := #[]
  stmts : Array String := #[]
  terms : Array String := #[]
  funcs : Array String := #[]
  nStmts : Nat := 0
  nAccess : Nat := 0

def sv (v : SpillVal) : String :=
  (((reprStr v).replace "LeanSVM.Compiler.SpillVal." "").replace "LeanSVM.Compiler." "").replace "\n" " "

/-- Why a `ret` is refused: the failing conjuncts. -/
def retWhy (cert : SpillProgCert) (fc : SpillFuncCert) (st : SpillEnv × List (Int × Int) × Bool) (v : VReg) : String :=
  let x := st.1.get v
  let zero := decide ((spillRange x).1 ≤ 0 ∧ 0 ≤ (spillRange x).2)
  let l : List (String × Bool) := [
    ("val", SpillVal.le x fc.summary.calleeRetVal),
    ("written", writtenLe st.2.1 fc.summary.calleeWrites),
    ("writtenEq0", !zero || writtenLe st.2.1 fc.calleeWritesEq0),
    ("writtenNe0", x == .const 0 || writtenLe st.2.1 fc.calleeWritesNe0),
    ("clean", !cert.useAccWalk || !fc.summary.preservesAccClean || !fc.summary.entryClean || st.2.2),
    ("nonDup", !cert.useAccWalk || !zero || (fc.nonDupParamsEq0.all (fun i => match fc.summary.calleeParams[i]? with
          | some p => (st.1.get p).isNonDupAcc | none => false) && (!fc.acc0NonDupEq0 || st.1.hasAcc0NonDup)))]
  s!"fails={l.filterMap fun p => if p.2 then none else some p.1} got={sv x} want={sv fc.summary.calleeRetVal}"

/-- Why a call is refused. -/
def callWhy (cert : SpillProgCert) (ops : SpillCheckOps) (u : Nat) (lo hi : Int) (st : SpillEnv × List (Int × Int) × Bool)
    (dst? : Option VReg) (n : String) (args : Array VReg) : String :=
  match lookupKey cert.helpers n with
  | none => "no cert"
  | some h =>
    let cl := !cert.useAccWalk || !h.summary.entryClean || st.2.2
    let bad := (List.range args.size).filterMap fun i =>
      let a := st.1.get args[i]!
      let w := h.summary.calleeEntry.get (h.summary.calleeParams.getD i 0)
      if SpillVal.le a w then none else some s!"arg{i} got={sv a} want={sv w}"
    let post := outSlots st.1 args (callPostEnv cert.useAccWalk st.1 dst? h.summary args
      (spillValLeCall (ops.boxCtx u lo hi) st.2.1 (callMaxAcc cert.useAccWalk st.1) (cert.useAccWalk && st.1.hasAcc0NonDup)))
    let sum := checkSpillCallSummary 0 4096 st.1 (callPostEnv cert.useAccWalk st.1 dst? h.summary args (spillValLeCall (ops.boxCtx u lo hi) st.2.1 (callMaxAcc cert.useAccWalk st.1) (cert.useAccWalk && st.1.hasAcc0NonDup))) dst? args h.summary st.2.1 cert.useAccWalk (ops.boxCtx u lo hi)
    let init := h.summary.calleeInit.all fun iv => decide (iv.2 ≤ -4096) && ivCoveredBy (iv.1 + 4096, iv.2 + 4096) st.2.1
    s!"clean={cl} summary={sum} init={init} {bad}"

def b0stmts (f : Func) (v : VReg) : List String :=
  f.blocks.toList.filterMap fun b =>
    if b.stmts.any (fun s => s.defReg? == some v || (match s with | .load _ _ x _ => x == v | .store _ x _ _ => x == v | _ => false)) then
      some s!"B{b.id} params={b.params} {b.stmts.toList.map fun s => (reprStr s).replace "LeanSVM.Compiler." "" |>.replace "Stmt." "" |>.replace "SBPF.MemSize." ""}"
    else none

def diagF (ops : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (lo hi : Int) (fc : SpillFuncCert) (f : Func)
    (r : Res) : Res := Id.run do
  let mut r := r
  let cleanSet := computeWalkCleanBlocks ops cert u lo hi fc f
  unless decide (fc.summary.calleeParams = f.params) do r := { r with funcs := r.funcs.push "params" }
  unless writtenLe fc.summary.calleeInit (blockWritten fc 0) do r := { r with funcs := r.funcs.push "calleeInit" }
  unless (match lookupKey fc.blocks 0 with | some e => fc.summary.calleeEntry.le e | none => false) do
    r := { r with funcs := r.funcs.push "entryLe" }
  unless boxWritesValid f fc do r := { r with funcs := r.funcs.push "boxWrites" }
  unless (fc.summary.calleeWrites ++ fc.calleeWritesEq0 ++ fc.calleeWritesNe0).all (fun iv => decide (iv.2 ≤ -4096)) do
    r := { r with funcs := r.funcs.push "calleeWrites" }
  for b in f.blocks.toList do
    match lookupKey fc.blocks b.id with
    | none => r := { r with funcs := r.funcs.push "block without cert" }
    | some e =>
      let mut st : SpillEnv × List (Int × Int) × Bool := (e, blockWritten fc b.id, !cert.useAccWalk || b.id ∈ cleanSet)
      for s in b.stmts.toList do
        r := { r with nStmts := r.nStmts + 1 }
        match stepSpillStmtWith ops cert u lo hi f.stackAllocBytes st s with
        | some st' =>
          if let .call _ n args := s then
            r := { r with chains := r.chains.push s!"K {f.name}: {n} {args.toList.map fun a => chainStr f st.1 a 2}" }
          st := st'
        | none =>
          if let .call _ n args := s then
            r := { r with chains := r.chains.push s!"K {f.name}: {n} {args.toList.map fun a => chainStr f st.1 a 2}" }
          let base := match s with
            | .load _ _ b _ | .store _ b _ _ | .storeImm _ b _ _ => some b
            | _ => none
          let why := match base with
            | some b => s!"base {valKind (st.1.get b)} from {defStr f b}"
            | none => ""
          let fnm := match s with | .call _ n _ => ((f.name.splitOn ".").getLast!) | _ => ""
          r := { r with stmts := r.stmts.push s!"{kindOf s} {why}" }
          if let some b := base then
            if valKind (st.1.get b) == "accWalkOff" then
              for x in b0stmts f b do r := { r with chains := r.chains.push s!"D {f.name}: {x}" }
          match base with
          | some b => r := { r with chains := r.chains.push s!"S {f.name}: {chainStr f st.1 b 3}" }
          | none => match s with
            | .call d n args => r := { r with chains := r.chains.push s!"S {f.name}: call {n} {callWhy cert ops u lo hi st d n args}" }
            | _ => r := { r with chains := r.chains.push s!"S {f.name}: {(reprStr s).replace "LeanSVM.Compiler." ""} env={b.id}" }
          let post := match s.defReg? with
            | some d => st.1.set d .unknown
            | none => st.1
          let post := match s with
            | .syscall .. | .call .. => post
            | _ => spillStmtEnvRangeC lo hi cert.frameLo f.stackAllocBytes st.1 s cert.useAccWalk st.2.2
          st := (post, st.2.1, st.2.2)
      let exitBW := boxWrittenAfterStmts f.params fc.summary.calleeEntry (funcPreservesVReg f) (blockBoxWritten fc b.id) b.stmts.toList
      let t := checkSpillTerm cleanSet fc f.blocks st b.term cert.useAccWalk (!fc.summary.fixesWalkIdx)
          (lastCallCondWrites cert lo hi st.1 b.stmts.toList) (lastCallCondNonDup cert b.stmts.toList)
      unless t && checkSpillBoxTerm fc st.1 exitBW b.term do
        let k := match b.term with | .jmp .. => "jmp" | .ret _ => "ret" | .unreach => "unreach" | _ => "branch"
        r := { r with terms := r.terms.push k }
        match b.term with
        | .ret v => r := { r with chains := r.chains.push s!"T {f.name}: ret {retWhy cert fc st v}" }
        | _ => r := { r with chains := r.chains.push s!"T {f.name}: B{b.id} {kindTerm b.term}" }
  return r

def tally (a : Array String) : String :=
  let keys := a.foldl (fun acc k => if acc.contains k then acc else acc.push k) (#[] : Array String)
  String.intercalate "; " (keys.toList.map fun k => s!"{(a.filter (· == k)).size}x {k}")

def dumpF (tag : String) (p : Program) (cert : SpillProgCert) (want : String) : IO Unit := do
  let short (x : String) := ((x.replace "LeanSVM.Compiler." "").replace "SpillTransfer." "" |>.replace "Stmt." "").replace "SBPF.MemSize." "" |>.replace "SpillVal." "" |>.replace "Term." "" |>.replace "\n" " "
  for f in p.helpers.toList do
    if f.name.endsWith want then
      let some fc := lookupKey cert.helpers f.labelPrefix | continue
      IO.println s!"DUMP {tag} {f.name} params={f.params}"
      for b in f.blocks.toList do
        let e := (lookupKey fc.blocks b.id).getD { entries := [] }
        IO.println s!"  B{b.id} {b.params} env={short (reprStr e.entries)} slots={short (reprStr e.stackSlots)} box={short (reprStr e.boxSlots)}"
        for st in b.stmts.toList do IO.println s!"     {short (reprStr st)}"
        IO.println s!"     => {short (reprStr b.term)}"

/-- Measurement only: `buffer + k` is analysed as an address of its own. -/
def addrOfBuffer (f : Func) : Func := Id.run do
  let mut addrs : List (VReg × Int) := []
  let mut blocks := #[]
  for _ in [:3] do
    for b in f.blocks do
      for s in b.stmts do
        match s with
        | .stackAddr d off => if !addrs.any (·.1 == d) then addrs := (d, off.toInt) :: addrs
        | .binImm .add64 d l i =>
            if !addrs.any (·.1 == d) then
              if let some (_, o) := addrs.find? (·.1 == l) then addrs := (d, o + i.toInt) :: addrs
        | _ => pure ()
  for b in f.blocks do
    blocks := blocks.push { b with stmts := b.stmts.map fun s => match s with
      | .binImm .add64 d _ _ => match addrs.find? (·.1 == d) with
          | some (_, o) => .stackAddr d o.toInt16
          | none => s
      | s => s }
  return { f with blocks }

def check (tag : String) (n : Program) : IO Unit := do
    let t0 ← IO.monoMsNow
    let q : Program := { n with entry := allocAsStack n.entry, helpers := n.helpers.map allocAsStack }
    let q : Program := if (← IO.getEnv "BUFADD").isSome then { q with entry := addrOfBuffer q.entry, helpers := q.helpers.map addrOfBuffer } else q
    let sp : Int := (LeanSVM.Compiler.ExecutionContract.sbpfInitStackSp.toNat : Int)
    let layout := ReplayLayout.inferFrame q
    let t1 ← IO.monoMsNow
    let cert ← IO.lazyPure fun _ => SpillCertSynth.synthSpillProgCert q sp layout.maxDepth true
    let t2 ← IO.monoMsNow
    IO.println s!"TIME {tag} prepare={t1 - t0}ms synth={t2 - t1}ms helpers={cert.helpers.length}"
    (← IO.getStdout).flush
    let ec := noSpill q.entry
    let hs := q.helpers.toList.map noSpill
    if let some w := (← IO.getEnv "DUMP") then dumpF (tag.take 1).toString q cert w
    if (← IO.getEnv "SUMS").isSome then
      for (l, hfc) in cert.helpers do
        IO.println s!"SUM {tag.take 1} {l} ret={reprStr hfc.summary.calleeRetVal |>.replace "LeanSVM.Compiler.SpillTransfer." ""} entry={reprStr hfc.summary.calleeEntry.entries}"
    let ops := frameOps layout ec hs cert q
    let (eLo, eHi) := nodeSpBounds sp (depthsOfNode q layout.maxDepth 0)
    let mut r := diagF ops cert 0 eLo eHi cert.entry q.entry {}
    let mut i := 1
    for hf in q.helpers.toList do
      let ds := depthsOfNode q layout.maxDepth i
      if !ds.isEmpty then
        match lookupKey cert.helpers hf.labelPrefix with
        | some hfc =>
          let (l, h) := nodeSpBounds sp ds
          r := diagF ops cert i l h hfc hf r
        | none => r := { r with funcs := r.funcs.push "helper without cert" }
      i := i + 1
    IO.println s!"{tag}: layout={LeanSVM.Compiler.RuntimeFrameSafety.checkFrameLayout layout n} frames={LeanSVM.Compiler.RuntimeFrameSafety.checkCertFrames layout ec hs} stmts={r.nStmts} refusedStmts={r.stmts.size} refusedTerms={r.terms.size} funcConj={r.funcs.size}"
    let t3 ← IO.monoMsNow
    let prog ← IO.lazyPure fun _ => checkSpillProgWith ops layout.maxDepth sp cert q
    let t4 ← IO.monoMsNow
    IO.println s!"TIME {tag} diag={t3 - t2}ms check={t4 - t3}ms checkSpillProg={prog}"
    IO.println s!"  stmts: {tally r.stmts}"
    IO.println s!"  terms: {tally r.terms}"
    IO.println s!"  funcs: {tally r.funcs}"
    for c in r.chains do IO.println s!"{tag.take 1} {(c.replace "Percolator." "").replace "\n" " "}"
    (← IO.getStdout).flush

def report (env : Environment) (d : Name) : IO Unit := do
  IO.println s!"=== {d}"
  (← IO.getStdout).flush
  match lowerEntrypoint env d with
  | .error e => IO.println s!"lower error: {e.take 200}"
  | .ok raw =>
    let (n, facts) := LeanSVM.Compiler.CellNormal.normalize raw
    let valid := LeanSVM.Compiler.CellNormal.checkNormal facts raw n
    let allocs := (#[raw.entry] ++ raw.helpers).foldl (fun a f => a + (f.blocks.foldl (fun a b => a + (b.stmts.filter fun s => match s with | .alloc .. => true | _ => false).size) 0)) 0
    IO.println s!"helpers={raw.helpers.size} blocks={(#[raw.entry] ++ raw.helpers).foldl (fun a f => a + f.blocks.size) 0} allocs={allocs} valid={valid}"
    (← IO.getStdout).flush
    check "rewritten" n
    let o : Program := LeanSVM.Compiler.removeDeadHelpers { raw with entry := LeanSVM.Compiler.optimizeFunc raw.entry, helpers := raw.helpers.map LeanSVM.Compiler.optimizeFunc }
    check "optimized" o
    IO.println "helpers:"
    for h in raw.helpers do IO.println s!"H {h.labelPrefix} {h.name.replace "Percolator." ""}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [m, d] := args | throw (IO.userError "module decl")
  let env ← importModules #[{ module := m.toName }] {}
  if env.contains d.toName then report env d.toName else IO.println s!"{d}: no such declaration"
