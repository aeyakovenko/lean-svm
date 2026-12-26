import Lean
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.SpillCertSynth
import LeanSVM.Compiler.ReplayLayout
import LeanSVM.Compiler.CellNormal
import LeanSVM.Compiler.Optimize

def LeanSVM.Compiler.Stmt.defReg? (s : LeanSVM.Compiler.Stmt) : Option LeanSVM.Compiler.VReg := s.defRegs.head?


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
def stepSpillCallWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (stackAllocBytes : Nat) (st : SpillEnv × List (Int × Int) × Bool) (dst? : Option VReg)
    (fnLabel : String) (args : Array VReg) : Option (SpillEnv × List (Int × Int) × Bool) :=
  match lookupKey cert.helpers fnLabel with
    | none => none
    | some hfc =>
        let preserveRet := cert.useAccWalk && hfc.summary.preservesAccClean
        let bCtx? := acc.boxCtx u spLo spHi
        let postEnv := callPostEnv cert.useAccWalk st.1 dst? hfc.summary args
          (spillValLeCall bCtx? st.2.1 (callMaxAcc cert.useAccWalk st.1) (cert.useAccWalk && st.1.hasAcc0NonDup))
        let postClean := if cert.useAccWalk && !preserveRet then false else st.2.2
        let calW := callCallerWrites spLo spHi st.1 args dst?
          (hfc.summary.calleeWrites ++ hfc.calleeWritesEq0 ++ hfc.calleeWritesNe0)
          (hfc.calleeBoxWrites ++ hfc.calleeBoxWritesEq0 ++ hfc.calleeBoxWritesNe0)
        if (!cert.useAccWalk || !hfc.summary.entryClean || st.2.2) &&
            checkSpillCallSummary 0 4096 st.1 postEnv dst? args hfc.summary st.2.1 cert.useAccWalk bCtx? &&
            acc.acc u spLo spHi stackAllocBytes st.1 calW (.call dst? fnLabel args) then
          some (postEnv,
            writtenInsertList (instBoxWrites spLo spHi st.1 args dst? hfc.calleeBoxWrites)
              (writtenAfterCall hfc.summary.calleeWrites st.2.1),
            postClean)
        else none

def stepSpillStmtWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (stackAllocBytes : Nat) (st : SpillEnv × List (Int × Int) × Bool) :
    Stmt → Option (SpillEnv × List (Int × Int) × Bool)
  -- Where a host call writes is the `host` field's business. With `alloc` it is checked here too, because the count
  -- must not be overwritten, and only this analysis knows where a buffer is.
  | .syscall dst? sym args =>
      if cert.allocLo.isNone || syscallKeepsCell spHi st.1 sym args then
        some (syscallPostEnv cert.useAccWalk st.1 dst?,
          writtenAfterStmt spLo spHi cert.frameLo stackAllocBytes st.1 st.2.1 (.syscall dst? sym args),
          if cert.useAccWalk then spillStmtClean spLo spHi st.1 (.syscall dst? sym args) st.2.2 else st.2.2)
      else none
  | .call dst? fnLabel args => stepSpillCallWith acc cert u spLo spHi stackAllocBytes st dst? fnLabel args
  | .callTagWord t w fnLabel args =>
      -- the first result as in `.call`, then the second register
      (stepSpillCallWith acc cert u spLo spHi stackAllocBytes st (some t) fnLabel args).bind fun post =>
        (lookupKey cert.helpers fnLabel).map fun hfc =>
          (post.1.set w (callSiteWordVal cert.useAccWalk hfc.summary.calleeRetWord 4096), post.2.1, post.2.2)
  | s => let postEnv := spillStmtEnvRange spLo spHi cert.frameLo stackAllocBytes st.1 s cert.useAccWalk st.2.2
          cert.allocLo
      let postW := writtenAfterStmt spLo spHi cert.frameLo stackAllocBytes st.1 st.2.1 s
      let postClean := spillStmtClean spLo spHi st.1 s st.2.2
      if checkSpillStmtRange spLo spHi cert.frameLo stackAllocBytes st.1 postEnv s cert.useAccWalk st.2.2
          cert.allocLo &&
          (cert.allocLo.isNone || stmtKeepsCell spLo spHi cert.frameLo stackAllocBytes st.1 s) &&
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
    (condW : CondWrites := none) (condND : CondNonDup := none) (condWord : CondWord := none) : Bool :=
  checkEdgeTo cleanSet fc blocks
    (applyCondWord (applyCondNonDup (spillRefineBranch exitSt.1 t true useWalk) condND t true useWalk)
      condWord t true)
    (applyCondWrites exitSt.2.1 condW t true) exitSt.2.2 tB tA useWalk allowWalkStep &&
  checkEdgeTo cleanSet fc blocks
    (applyCondWord (applyCondNonDup (spillRefineBranch exitSt.1 t false useWalk) condND t false useWalk)
      condWord t false)
    (applyCondWrites exitSt.2.1 condW t false) exitSt.2.2 eB eA useWalk allowWalkStep
def checkSpillBoxRet (fc : SpillFuncCert) (exitEnv : SpillEnv) (exitBW : List BoxWrite)
    (v : VReg) : Bool :=
  boxWrittenLe exitBW fc.calleeBoxWrites &&
  (!(decide ((spillRange (exitEnv.get v)).1 ≤ 0 ∧ 0 ≤ (spillRange (exitEnv.get v)).2)) ||
    boxWrittenLe exitBW fc.calleeBoxWritesEq0) &&
  (exitEnv.get v == .const 0 || boxWrittenLe exitBW fc.calleeBoxWritesNe0)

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
  | (e, w), s@(.callTagWord _ _ fnLabel _) :: rest =>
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
            (lastCallCondNonDup cert b.stmts.toList) (lastCallCondWord cert b.stmts.toList) &&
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
  -- A program with `alloc` has a floor, and only such a program: it is the one with a stack cell (`cellOf`).
  (cert.allocLo.isSome == p.allocates) &&
  -- The floor is the top of the deepest frame: the room `checkAllocBound` bounds the count by.
  -- The frames of the deepest call end below the floor, wherever the entry frame is.
  (cert.allocLo.all fun lo => decide (0x200001000 + lo = (AllocBound.frameTop maxDepth : Int) ∧
    cert.frameLo ≤ 0x200001000 + lo ∧ initStackSp + 4096 * maxDepth ≤ (AllocBound.frameTop maxDepth : Int)) &&
    AllocBound.checkAllocBound p maxDepth) &&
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
def regionAccess (allocLo : Option Int) (spLo spHi : Int) (env : SpillEnv) (s : Stmt) : Bool :=
  match allocLo with
  | none => false
  | some lo =>
    match s with
    | .load sz _ b o =>
        match spillShiftAddrRange spLo spHi (env.get b) o with
        | .noFrame f r => decide (rodataStride sz ≤ r ∧ lo ≤ f)
        | .regionPtr bl bh l h => decide (lo ≤ bl ∧ bh ≤ 0x3EFF8) && spillWritable (.regionPtr bl bh l h) (rodataStride sz)
        | _ => false
    | .store sz b o _ | .storeImm sz b o _ =>
        match spillShiftAddrRange spLo spHi (env.get b) o with
        | .regionPtr bl bh l h => decide (lo ≤ bl ∧ bh ≤ 0x3EFF8) && spillWritable (.regionPtr bl bh l h) (rodataStride sz)
        | _ => false
    | _ => false
def frameOps (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (cert : SpillProgCert) (p : Program) : SpillCheckOps :=
  { acc := fun u lo hi sa e w s => regionAccess cert.allocLo lo hi e s ||
      checkSpillAccessFrame lo hi cert.frameLo sa p.rodata.size
        (ancSpillIntervals p fcert ec hs u) (allReachSpillIntervalsFor p fcert ec hs u) e w s
    boxSpills := fun u => some (ancSpillIntervals p fcert ec hs u, allReachSpillIntervalsFor p fcert ec hs u) }
end Diag
open Diag LeanSVM.Compiler.SpillReachability LeanSVM.Compiler.SpillTransfer


abbrev FC := LeanSVM.Compiler.ProgramRefinement.FuncCert

def noSpill (f : Func) : FC :=
  let c := LeanSVM.Compiler.ProgramRefinement.buildFuncCert f
  { c with alloc := { c.alloc with totalStackBytes := LeanSVM.Compiler.ProgramBlockRefinement.fcBase c }, inCert := [], outCert := [] }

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
    let post := (callPostEnv cert.useAccWalk st.1 dst? h.summary args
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
            | _ => spillStmtEnvRange lo hi cert.frameLo f.stackAllocBytes st.1 s cert.useAccWalk st.2.2 cert.allocLo
          st := (post, st.2.1, st.2.2)
      let exitBW := boxWrittenAfterStmts f.params fc.summary.calleeEntry (funcPreservesVReg f) (blockBoxWritten fc b.id) b.stmts.toList
      let t := checkSpillTerm cleanSet fc f.blocks st b.term cert.useAccWalk (!fc.summary.fixesWalkIdx)
          (lastCallCondWrites cert lo hi st.1 b.stmts.toList) (lastCallCondNonDup cert b.stmts.toList) (lastCallCondWord cert b.stmts.toList)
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
    if (want.splitOn ",").any (f.name.endsWith ·) then
      let some fc := lookupKey cert.helpers f.labelPrefix | continue
      IO.println s!"DUMP {tag} {f.name} params={f.params}"
      for b in f.blocks.toList do
        let e := (lookupKey fc.blocks b.id).getD { entries := [] }
        IO.println s!"  B{b.id} {b.params} env={short (reprStr e.entries)} slots={short (reprStr e.stackSlots)} box={short (reprStr e.boxSlots)}"
        for st in b.stmts.toList do IO.println s!"     {short (reprStr st)}"
        IO.println s!"     => {short (reprStr b.term)}"

/-! ## Roots: follow an unknown register back to the first place that lost the fact -/

structure FInfo where
  f : Func
  fc : SpillFuncCert
  u : Nat
  lo : Int
  hi : Int
  sites : Array (Nat × Stmt × SpillEnv) := #[]
  exits : Std.HashMap Nat SpillEnv := {}
  bad : Array (Nat × Stmt × SpillEnv × String) := #[]
  badRets : Array (VReg × SpillEnv) := #[]

def walkF (ops : SpillCheckOps) (cert : SpillProgCert) (i : FInfo) : FInfo := Id.run do
  let mut i := i
  let cleanSet := computeWalkCleanBlocks ops cert i.u i.lo i.hi i.fc i.f
  for b in i.f.blocks.toList do
    let some e := lookupKey i.fc.blocks b.id | continue
    let mut st : SpillEnv × List (Int × Int) × Bool := (e, blockWritten i.fc b.id, !cert.useAccWalk || b.id ∈ cleanSet)
    for s in b.stmts.toList do
      i := { i with sites := i.sites.push (b.id, s, st.1) }
      match stepSpillStmtWith ops cert i.u i.lo i.hi i.f.stackAllocBytes st s with
      | some st' => st := st'
      | none =>
        let why := match s with
          | .call d n args => callWhy cert ops i.u i.lo i.hi st d n args
          | _ => ""
        i := { i with bad := i.bad.push (b.id, s, st.1, why) }
        let post := s.defRegs.foldl (fun (e : SpillEnv) d => e.set d .unknown) st.1
        let post := match s with
          | .syscall .. | .call .. | .callTagWord .. => post
          | _ => spillStmtEnvRange i.lo i.hi cert.frameLo i.f.stackAllocBytes st.1 s cert.useAccWalk st.2.2 cert.allocLo
        st := (post, st.2.1, st.2.2)
    i := { i with exits := i.exits.insert b.id st.1 }
    if let .ret v := b.term then
      let exitBW := boxWrittenAfterStmts i.f.params i.fc.summary.calleeEntry (funcPreservesVReg i.f) (blockBoxWritten i.fc b.id) b.stmts.toList
      let t := checkSpillTerm cleanSet i.fc i.f.blocks st b.term cert.useAccWalk (!i.fc.summary.fixesWalkIdx)
        (lastCallCondWrites cert i.lo i.hi st.1 b.stmts.toList) (lastCallCondNonDup cert b.stmts.toList) (lastCallCondWord cert b.stmts.toList)
      unless t && checkSpillBoxTerm i.fc st.1 exitBW b.term do
        i := { i with badRets := i.badRets.push (v, st.1) }
  return i

def fname (i : FInfo) : String := i.f.name.replace "Percolator." ""

def edges : LeanSVM.Compiler.Term → List (Nat × Array VReg)
  | .jmp t a => [(t, a)]
  | .br _ t a e b | .brCmp _ _ _ t a e b | .brCmpImm _ _ _ t a e b => [(t, a), (e, b)]
  | _ => []

def unk (v : SpillVal) : Bool := valKind v == "unknown"

def showKinds (l : List SpillVal) : String :=
  ", ".intercalate (l.map (fun v => sv v)).eraseDups

abbrev Memo := Std.HashMap (Nat × VReg) (List String)

partial def trace (infos : Array FInfo) (idx : Std.HashMap String Nat) (k : Nat) (r : VReg) : StateM Memo (List String) := do
  if let some l := (← get)[(k, r)]? then return l
  modify (·.insert (k, r) [])
  let some i := infos[k]? | return []
  let out ← match i.sites.find? (fun x => x.2.1.defRegs.contains r) with
    | some (_, s, env) =>
      let through (l : List VReg) (dflt : String) : StateM Memo (List String) := do
        let us := l.filter fun a => unk (env.get a)
        if us.isEmpty then return [s!"{fname i}: {dflt}"]
        let mut acc : List String := []
        for a in us do acc := acc ++ (← trace infos idx k a)
        return acc
      let fromCallee (n : String) (pick : LeanSVM.Compiler.Term → Option VReg) : StateM Memo (List String) := do
        let some j := idx[n]? | return [s!"{fname i}: unknown callee {n}"]
        let some c := infos[j]? | return []
        let mut acc : List String := []
        let mut kinds : List SpillVal := []
        for b in c.f.blocks.toList do
          let some v := pick b.term | continue
          let some ex := c.exits[b.id]? | continue
          if unk (ex.get v) then acc := acc ++ (← trace infos idx j v) else kinds := ex.get v :: kinds
        if acc.isEmpty then return [s!"{fname c}: return values join to unknown [{showKinds kinds}]"]
        return acc
      match s with
      | .call _ n _ => fromCallee n fun t => match t with | .ret v => some v | _ => none
      | .callTagWord t _ n _ => fromCallee n fun x => match x with | .retTagWord a b => some (if r == t then a else b) | _ => none
      | .load sz _ b off =>
          through [b] s!"VALUE READ from memory: load {reprStr sz |>.replace "LeanSVM.SBPF.MemSize." ""} at [{sv (env.get b)}]{if off == 0 then "" else s!"+{off}"}"
      | .loadStack sz _ off => return [s!"{fname i}: VALUE READ from stack slot {off} ({reprStr sz})"]
      | .binOp op _ l rr => through [l, rr] s!"OP {reprStr op |>.replace "LeanSVM.Compiler.BinOp." ""} of [{sv (env.get l)}] and [{sv (env.get rr)}] gives unknown"
      | .binImm op _ l m => through [l] s!"OP {reprStr op |>.replace "LeanSVM.Compiler.BinOp." ""} of [{sv (env.get l)}] with {m} gives unknown"
      | .mov _ a => through [a] s!"mov of [{sv (env.get a)}]"
      | .neg64 _ a => through [a] s!"neg of [{sv (env.get a)}]"
      | .syscall _ n _ => return [s!"{fname i}: syscall {n} result"]
      | _ => return [s!"{fname i}: def {(reprStr s).replace "LeanSVM.Compiler." ""}"]
    | none =>
      if i.f.params.contains r then
        let p := i.f.params.toList.findIdx (· == r)
        let mut acc : List String := []
        let mut kinds : List SpillVal := []
        for h : j in [:infos.size] do
          let c := infos[j]'h.upper
          for (_, s, env) in c.sites do
            let args? := match s with
              | .call _ n a | .callTagWord _ _ n a => if n == i.f.labelPrefix then some a else none
              | _ => none
            let some args := args? | continue
            let some a := args[p]? | continue
            if unk (env.get a) then acc := acc ++ (← trace infos idx j a) else kinds := env.get a :: kinds
        if acc.isEmpty then pure [s!"{fname i}: param {p}: callers' values join to unknown [{showKinds kinds}]"] else pure acc
      else
        let some blk := i.f.blocks.toList.find? (fun b => b.params.contains r) | return [s!"{fname i}: no definition"]
        let q := blk.params.toList.findIdx (· == r)
        let mut acc : List String := []
        let mut kinds : List SpillVal := []
        for b in i.f.blocks.toList do
          let some ex := i.exits[b.id]? | continue
          for (t, a) in edges b.term do
            if t != blk.id then continue
            let some x := a[q]? | continue
            if unk (ex.get x) then acc := acc ++ (← trace infos idx k x) else kinds := ex.get x :: kinds
        if acc.isEmpty then pure [s!"{fname i}: block join at B{blk.id}: [{showKinds kinds}] gives unknown"] else pure acc
  let out := out.eraseDups
  modify (·.insert (k, r) out)
  return out

def rootsReport (ops : SpillCheckOps) (cert : SpillProgCert) (infos0 : Array FInfo) : IO Unit := do
  let infos := infos0.map (walkF ops cert)
  let idx : Std.HashMap String Nat := Id.run do
    let mut m : Std.HashMap String Nat := {}
    for h : j in [:infos.size] do
      if j != 0 then m := m.insert (infos[j]'h.upper).f.labelPrefix j
    return m
  let mut memo : Memo := {}
  let mut all : Std.HashMap String Nat := {}
  let mut sole : Std.HashMap String Nat := {}
  let mut nStmt := 0
  let mut nCons := 0
  for h : k in [:infos.size] do
    let i := infos[k]'h.upper
    -- one entry per refused statement or return
    let groups : List (List (Sum VReg String)) :=
      (i.bad.toList.map fun (_, s, env, why) =>
        match s with
        | .load _ _ b _ | .store _ b _ _ | .storeImm _ b _ _ => [Sum.inl b]
        | .call _ n args =>
          match idx[n]? with
          | none => [Sum.inr "call without cert"]
          | some j =>
            match infos[j]? with
            | none => [Sum.inr "no helper"]
            | some c =>
              let l := (List.range args.size).filterMap fun p =>
                let a := env.get args[p]!
                let w := c.fc.summary.calleeEntry.get (c.fc.summary.calleeParams.getD p 0)
                if SpillVal.le a w then none
                else if unk a then some (Sum.inl args[p]!)
                else some (Sum.inr s!"{fname i}: call {fname c} arg{p} got [{sv a}] want [{sv w}]")
              if l.isEmpty then [Sum.inr s!"(consequence) call refused, args fine: {why.take 60}"] else l
        | .syscall _ n _ => [Sum.inr s!"{fname i}: syscall {n}"]
        | _ => [Sum.inr s!"{fname i}: other statement"])
      ++ i.badRets.toList.map fun (v, env) =>
        [if unk (env.get v) then Sum.inl v else Sum.inr s!"(consequence) ret refused, value [{sv (env.get v)}]"]
    for g in groups do
      nStmt := nStmt + 1
      let mut roots : List String := []
      for x in g do
        match x with
        | .inr t => roots := roots ++ [t]
        | .inl r =>
          let (l, m) := (trace infos idx k r).run memo
          memo := m
          roots := roots ++ (if l.isEmpty then [s!"{fname i}: cycle only"] else l)
      roots := roots.eraseDups
      if roots.all (·.startsWith "(consequence)") then nCons := nCons + 1
      for t in roots do all := all.insert t (all.getD t 0 + 1)
      if let [t] := roots then sole := sole.insert t (sole.getD t 0 + 1)
  IO.println s!"ROOTS refused={nStmt} consequenceOnly={nCons} places={all.size}"
  for (t, n) in all.toList.toArray.qsort (fun a b => a.2 > b.2) do
    IO.println s!"ROOT {n} sole={sole.getD t 0} {t}"

/-! THROWAWAY: several entry states per helper by copying it. -/

def origin (l : String) : String := (l.splitOn "~").headD l

def argClass (v : SpillVal) : String :=
  if valKind v == "unknown" then "u"
  else if (reprStr v).replace "\n" " " |>.splitOn "WalkKind.any" |>.length |> (· > 1) then "a"
  else "k"

def splitOnce (q : Program) : Program := Id.run do
  let sp : Int := (LeanSVM.Compiler.ExecutionContract.sbpfInitStackSp.toNat : Int)
  let layout := ReplayLayout.inferFrame q
  let cert := SpillCertSynth.synthSpillProgCert q sp layout.maxDepth true
  let ec := noSpill q.entry
  let hs := q.helpers.toList.map noSpill
  let base := frameOps layout ec hs cert q
  let ops : SpillCheckOps := { base with acc := fun u lo hi sa e w s => regionAccess cert.allocLo lo hi e s || base.acc u lo hi sa e w s }
  let (eLo, eHi) := nodeSpBounds sp (depthsOfNode q layout.maxDepth 0)
  let mut infos : Array FInfo := #[{ f := q.entry, fc := cert.entry, u := 0, lo := eLo, hi := eHi }]
  for hf in q.helpers.toList do
    let ds := depthsOfNode q layout.maxDepth infos.size
    if let some hfc := lookupKey cert.helpers hf.labelPrefix then
      let (l, h) := nodeSpBounds sp (if ds.isEmpty then [0] else ds)
      infos := infos.push { f := hf, fc := hfc, u := infos.size, lo := l, hi := h }
  let mut redirect : Std.HashMap String String := {}
  for i in infos.map (walkF ops cert) do
    for (bid, s, env) in i.sites do
      let call? := match s with
        | .call d n a => some (s!"{reprStr d}", n, a)
        | .callTagWord t w n a => some (s!"{t},{w}", n, a)
        | _ => none
      let some (d, n, a) := call? | continue
      let cls := String.join (a.toList.map fun r => argClass (env.get r))
      let lbl := if cls.toList.all (· == 'k') then origin n else s!"{origin n}~{cls}"
      redirect := redirect.insert s!"{i.f.labelPrefix}|{bid}|{d}|{reprStr a}|{origin n}" lbl
  let mut wanted : Std.HashSet String := {}
  for (_, l) in redirect.toList do wanted := wanted.insert l
  let re (f : Func) : Func :=
    { f with blocks := f.blocks.map fun b => { b with stmts := b.stmts.map fun s => match s with
        | .call d n a => .call d (redirect.getD s!"{f.labelPrefix}|{b.id}|{reprStr d}|{reprStr a}|{origin n}" n) a
        | .callTagWord t w n a => .callTagWord t w (redirect.getD s!"{f.labelPrefix}|{b.id}|{t},{w}|{reprStr a}|{origin n}" n) a
        | s => s } }
  let mut helpers := q.helpers.map re
  let entry := re q.entry
  let have_ := helpers.map (·.labelPrefix)
  for l in wanted.toList do
    if !have_.contains l then
      if let some h := helpers.find? (fun h => h.labelPrefix == origin l) then
        helpers := helpers.push { h with labelPrefix := l }
      else if let some h := helpers.find? (fun h => origin h.labelPrefix == origin l) then
        helpers := helpers.push { h with labelPrefix := l }
  return LeanSVM.Compiler.removeDeadHelpers { q with entry := entry, helpers := helpers }

def shape (q : Program) : List (String × List String) :=
  (q.entry :: q.helpers.toList).map fun f => (f.labelPrefix, f.calledLabels)

def splitAll (q : Program) : IO Program := do
  let mut q := q
  for round in [0:8] do
    let q' ← IO.lazyPure fun _ => splitOnce q
    IO.println s!"SPLIT round {round}: helpers={q'.helpers.size}"
    (← IO.getStdout).flush
    if shape q' == shape q then return q'
    q := q'
  return q

def mark (q : Program) : Program :=
  let loop (n : String) := ["askLoop", "stepLoop", "topLoop", ".loop₁", ".loop₂"].any fun w => n.endsWith w
  { q with helpers := q.helpers.map fun h => if loop h.name then { h with name := h.name ++ "!inj" } else h }

def check (tag : String) (n : Program) : IO Unit := do
    let t0 ← IO.monoMsNow
    let q : Program := if (← IO.getEnv "INJECT").isSome then mark n else n
    let q ← if (← IO.getEnv "SPLIT").isSome then splitAll q else pure q
    IO.println s!"helpers={q.helpers.size} marked={(q.helpers.filter fun h => h.name.endsWith "!inj").size}"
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
    if (← IO.getEnv "DUMPONLY").isSome then return
    if (← IO.getEnv "SUMS").isSome then
      for (l, hfc) in cert.helpers do
        IO.println s!"SUM {tag.take 1} {l} ret={reprStr hfc.summary.calleeRetVal |>.replace "LeanSVM.Compiler.SpillTransfer." ""} entry={reprStr hfc.summary.calleeEntry.entries}"
    let base := frameOps layout ec hs cert q
    let ops : SpillCheckOps := { base with acc := fun u lo hi sa e w s => regionAccess cert.allocLo lo hi e s || base.acc u lo hi sa e w s }
    let (eLo, eHi) := nodeSpBounds sp (depthsOfNode q layout.maxDepth 0)
    let mut r := diagF ops cert 0 eLo eHi cert.entry q.entry {}
    let mut infos : Array FInfo := #[{ f := q.entry, fc := cert.entry, u := 0, lo := eLo, hi := eHi }]
    for hf in q.helpers.toList do
      let ds := depthsOfNode q layout.maxDepth infos.size
      if let some hfc := lookupKey cert.helpers hf.labelPrefix then
        let (l, h) := nodeSpBounds sp (if ds.isEmpty then [0] else ds)
        infos := infos.push { f := hf, fc := hfc, u := infos.size, lo := l, hi := h }
    if let some want := (← IO.getEnv "CALLS") then
      let sv' := fun (v : SpillVal) => (reprStr v).replace "LeanSVM.Compiler.SpillVal." "" |>.replace "LeanSVM.Compiler." "" |>.replace "\n" " "
      for hf in q.helpers.toList do
        if hf.labelPrefix.startsWith want then
          if let some hfc := lookupKey cert.helpers hf.labelPrefix then
            let s := hfc.summary
            IO.println s!"SUMMARY {hf.name} params={s.calleeParams} entry={s.calleeEntry.entries.map fun e => (e.1, sv' e.2)} ret={sv' s.calleeRetVal} fixesIdx={s.fixesWalkIdx} presClean={s.preservesAccClean}"
      for inf in infos do
        let cleanSet := computeWalkCleanBlocks ops cert inf.u inf.lo inf.hi inf.fc inf.f
        for b in inf.f.blocks.toList do
          let some e := lookupKey inf.fc.blocks b.id | continue
          let mut st : SpillEnv × List (Int × Int) × Bool := (e, blockWritten inf.fc b.id, !cert.useAccWalk || b.id ∈ cleanSet)
          for s in b.stmts.toList do
            let step := stepSpillStmtWith ops cert inf.u inf.lo inf.hi inf.f.stackAllocBytes st s
            match s with
            | .call d n a =>
              if n.startsWith want then
                let dst := match d, step with
                  | some d, some st' => sv' (st'.1.get d)
                  | _, none => "REFUSED"
                  | _, _ => "-"
                IO.println s!"CALL {inf.f.name} B{b.id} args={a.map fun r => (r, sv' (st.1.get r))} clean={st.2.2} result={dst} maxAcc={st.1.maxAccCountGe} blockParams={b.params.map fun r => (r, sv' (e.get r))}"
            | _ => pure ()
            match step with
            | some st' => st := st'
            | none => st := (s.defRegs.foldl (fun (e : SpillEnv) d => e.set d .unknown) st.1, st.2.1, st.2.2)
      return
    rootsReport ops cert infos
    (← IO.getStdout).flush
    if (← IO.getEnv "NODIAG").isSome then return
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
    let prog ← IO.lazyPure fun _ => checkSpillProgFrame layout ec hs sp cert q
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
    if (← IO.getEnv "ONLYOPT").isNone then check "rewritten" n
    let o : Program := LeanSVM.Compiler.removeDeadHelpers { raw with entry := LeanSVM.Compiler.optimizeFunc raw.entry, helpers := raw.helpers.map LeanSVM.Compiler.optimizeFunc }
    check "optimized" o
    IO.println "helpers:"
    for h in raw.helpers do IO.println s!"H {h.labelPrefix} {h.name.replace "Percolator." ""}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [m, d] := args | throw (IO.userError "module decl")
  let env ← importModules #[{ module := m.toName }] {}
  if env.contains d.toName then report env d.toName else IO.println s!"{d}: no such declaration"
