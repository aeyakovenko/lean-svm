/- LeanSVM.Compiler.SpillCertSynth (`#110` / `#169`): untrusted fixed-point witness synthesizer for
   `SpillProgCert`, checked by the kernel-proved sound `checkSpillProgFrame` / `checkSpillProg`. -/
import LeanSVM.Compiler.SpillReachability
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.SpillCertSynth
open LeanSVM.SBPF LeanSVM.Compiler SpillSafeProofs SpillTransfer SpillReachability

private def walkKindJoin (k1 k2 : WalkKind) : Option WalkKind :=
  if k1 == k2 then some k1
  else match k1, k2 with
    | .atEndIx m1, .atEndIx m2 => some (.atEndIx (min m1 m2))
    | .atEndIx _, .atEnd | .atEnd, .atEndIx _ => some .atEnd
    | .fixed i1 m1, .fixed i2 m2 => if i1 == i2 then some (.fixed i1 (min m1 m2)) else none
    | .atEnd, _ | _, .atEnd | .atEndIx _, _ | _, .atEndIx _ | .fixed _ _, _ | _, .fixed _ _ => none
    | .nonDup, .dup | .dup, .nonDup | .inBounds, .nonDup
    | .nonDup, .inBounds | .inBounds, .dup | .dup, .inBounds => some .inBounds
    | _, _ => some .any

private def synthValJoin (a b : SpillVal) (widen : Bool := false) : SpillVal :=
  if a == .bot then b else if b == .bot || a == b then a else
  match a, b with
  | .accWalk false k1, .accWalk false k2 => (walkKindJoin k1 k2).map (.accWalk false) |>.getD .unknown
  | .accCountGe m1, .accCountGe m2 => .accCountGe (min m1 m2)
  | .accCountGe _, .accCount | .accCount, .accCountGe _ => .accCount
  | .accIdx d1 false b1, .accIdx d2 false b2 => if d1 == d2 then .accIdx d1 false (b1 && b2) else .unknown
  | .accDupByte, .range l h | .range l h, .accDupByte
  | .acc0 .dupByte, .range l h | .range l h, .acc0 .dupByte => .range (min 0 l) (max 255 h)
  | .accDupByte, .const c | .const c, .accDupByte
  | .acc0 .dupByte, .const c | .const c, .acc0 .dupByte =>
      .range (min 0 (c.toNat : Int)) (max 255 (c.toNat : Int))
  | _, _ => spillValJoin a b widen

private def normEntries : List (VReg × SpillVal) → List VReg → List (VReg × SpillVal)
  | [], _ => []
  | (r, v) :: rest, seen =>
      if r ∈ seen then normEntries rest seen
      else
        let tail := normEntries rest (r :: seen)
        if v == .unknown then tail else (r, v) :: tail

private def normEnv (e : SpillEnv) : SpillEnv := ⟨normEntries e.entries []⟩

private def joinEnv (a b : SpillEnv) (widen : Bool := false) : SpillEnv :=
  normEnv ⟨a.entries.filterMap fun p =>
    let v := synthValJoin (a.get p.1) (b.get p.1) widen
    if v == .unknown then none else some (p.1, v)⟩

private def joinOptEnv (a? : Option SpillEnv) (b : SpillEnv) (widen : Bool := false) : SpillEnv :=
  a?.elim (normEnv b) (joinEnv · b widen)

private def writtenInter (a b : List (Int × Int)) : List (Int × Int) :=
  a.foldl (fun acc x => b.foldl (fun acc2 y =>
    let lo := max x.1 y.1
    let hi := min x.2 y.2
    if lo < hi then writtenInsert (lo, hi) acc2 else acc2) acc) []

private def joinOptWritten (a? : Option (List (Int × Int))) (b : List (Int × Int)) : List (Int × Int) :=
  a?.elim b (writtenInter · b)

private def termSuccs : Term → List BlockId
  | .jmp tgt _ => [tgt]
  | .br _ tB _ eB _ | .brCmp _ _ _ tB _ eB _ | .brCmpImm _ _ _ tB _ eB _ => [tB, eB]
  | _ => []

private def reachFrom (blocks : Array Block) (starts : List BlockId) : List BlockId :=
  (List.range (blocks.size + 1)).foldl (fun vis _ => vis.foldl (fun acc bid =>
    let succs := (findBlock? blocks.toList bid).map (termSuccs ·.term) |>.getD []
    succs.foldl (fun a s => if s ∈ a then a else s :: a) acc) vis) starts

private def computeLoopHeaders (f : Func) : List BlockId :=
  f.blocks.toList.filterMap fun b => if b.id ∈ reachFrom f.blocks (termSuccs b.term) then some b.id else none

private def stripWalkStep (e : SpillEnv) : SpillEnv :=
  normEnv ⟨e.entries.filter fun p => !(e.get p.1).isWalkStep⟩

private def isWalkHeaderEnv (params : Array VReg) (env : SpillEnv) : Bool :=
  params.any fun p => match env.get p with | .accWalk false .any | .accIdx _ false false => true | _ => false

private def promoteWalkEdge (params : Array VReg) (prev? : Option SpillEnv) (bound : SpillEnv) : Option SpillEnv :=
  let hasInitWalk := params.any fun p => bound.get p == .inputPtr 8 8
  let hasInitIdx := params.any fun p => bound.get p == .const 0 || bound.get p == .accCount
  let hasStepWalk := params.any fun p =>
    match bound.get p with | .accWalk true .any | .accIdx _ true false => true | _ => false
  if hasInitWalk && hasInitIdx then
    some <| normEnv <| params.foldl (fun acc p =>
      match bound.get p with
      | .inputPtr 8 8 => acc.set p (.accWalk false .any)
      | .const 0 => acc.set p (.accIdx false false false)
      | .accCount => acc.set p (.accIdx true false false)
      | _ => acc) (stripWalkStep bound)
  else if hasStepWalk && (prev?.map (isWalkHeaderEnv params) |>.getD false) then
    some <| normEnv <| params.foldl (fun acc p =>
      match bound.get p with
      | .accWalk true .any => acc.set p (.accWalk false .any)
      | .accIdx d true false => acc.set p (.accIdx d false false)
      | _ => acc) (stripWalkStep bound)
  else none

private structure BlockAcc where
  env? : Option SpillEnv := none
  written? : Option (List (Int × Int)) := none
  clean : Bool := true
  deriving BEq, Inhabited

private structure CallSiteIn where
  env? : Option SpillEnv := none
  init? : Option (List (Int × Int)) := none
  clean : Bool := true
  reached : Bool := false
  deriving BEq, Inhabited

private abbrev HelperTable := List (String × Array VReg × Option SpillCallSummary)

private def lookupAssoc {α β : Type} [BEq α] (xs : List (α × β)) (k : α) (d : β) : β :=
  (xs.find? (·.1 == k)).map Prod.snd |>.getD d

private def setAssoc {α β : Type} [BEq α] (xs : List (α × β)) (k : α) (v : β) : List (α × β) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: setAssoc rest k v

private def recordCallSite (calls : List (String × CallSiteIn)) (fnLabel : String)
    (calleeParams args : Array VReg) (callerEnv : SpillEnv) (callerW : List (Int × Int))
    (callerClean useWalk : Bool) : List (String × CallSiteIn) :=
  let prev := lookupAssoc calls fnLabel {}
  let nextClean := if useWalk then prev.clean && callerClean else false
  let ce := normEnv (callEntryEnv callerEnv calleeParams args (-4096) nextClean)
  let shifted := callerW.filterMap fun iv => if iv.2 ≤ 0 then some (iv.1 - 4096, iv.2 - 4096) else none
  let env1 := joinOptEnv prev.env? ce false
  let env2 := if useWalk && !nextClean then normEnv env1.scrubWalk else env1
  setAssoc calls fnLabel ⟨some env2, some (joinOptWritten prev.init? shifted), nextClean, true⟩

private def stepSynthStmts (helpers : HelperTable) (frameLo spLo spHi : Int)
    (stackAllocBytes : Nat) (useWalk collectCalls : Bool) (st : SpillEnv × List (Int × Int) × Bool)
    (calls : List (String × CallSiteIn)) :
    List Stmt → Option (SpillEnv × List (Int × Int) × Bool) × List (String × CallSiteIn)
  | [] => (some st, calls)
  | s :: rest => match s with
    | .syscall dst? _ _ =>
        let base := dst?.elim st.1 (st.1.set · .unknown)
        let e' := normEnv (if useWalk then base.scrubWalk else base)
        let w' := writtenAfterStmt spLo spHi frameLo stackAllocBytes st.1 st.2.1 s
        stepSynthStmts helpers frameLo spLo spHi stackAllocBytes useWalk collectCalls
          (e', w', if useWalk then false else st.2.2) calls rest
    | .call dst? fnLabel args => match lookupKey helpers fnLabel with
        | none => (none, calls)
        | some (cParams, sum?) =>
            let calls1 := if collectCalls then
                recordCallSite calls fnLabel cParams args st.1 st.2.1 st.2.2 useWalk
              else calls
            match sum? with
            | none => (none, calls1)
            | some sum =>
                let pres := useWalk && sum.preservesAccClean
                let post0 := callPostEnv st.1 dst? sum.calleeRetVal pres
                let postE := normEnv (if useWalk && !pres then post0.scrubWalk else post0)
                let postW := writtenAfterCall sum.calleeWrites st.2.1
                stepSynthStmts helpers frameLo spLo spHi stackAllocBytes useWalk collectCalls
                  (postE, postW, if useWalk && !pres then false else st.2.2) calls1 rest
    | _ =>
        let postE := normEnv (spillStmtEnvRange spLo spHi frameLo stackAllocBytes st.1 s useWalk st.2.2)
        let postW := writtenAfterStmt spLo spHi frameLo stackAllocBytes st.1 st.2.1 s
        stepSynthStmts helpers frameLo spLo spHi stackAllocBytes useWalk collectCalls
          (postE, postW, spillStmtClean spLo spHi st.1 s st.2.2) calls rest

private def updateEdge (loopHeaders : List BlockId) (blocks : Array Block) (useWalk widen : Bool)
    (stMap : List (BlockId × BlockAcc)) (srcEnv : SpillEnv) (srcW : List (Int × Int))
    (srcClean : Bool) (tgt : BlockId) (args : Array VReg) : List (BlockId × BlockAcc) :=
  match findBlock? blocks.toList tgt with
  | none => stMap
  | some tb =>
      let prev := lookupAssoc stMap tgt {}
      let bound := bindSpillParams srcEnv tb.params args
      let nextClean := if useWalk then prev.clean && srcClean else true
      let cand := if useWalk && nextClean && tgt ∈ loopHeaders then
          (promoteWalkEdge tb.params prev.env? bound).getD (normEnv bound)
        else normEnv bound
      let joined := joinOptEnv prev.env? cand widen
      let finalEnv := if useWalk && !nextClean then normEnv joined.scrubWalk else joined
      setAssoc stMap tgt ⟨some finalEnv, some (joinOptWritten prev.written? srcW), nextClean⟩

private def synthFunc (helpers : HelperTable) (frameLo spLo spHi : Int) (useWalk isEntry : Bool)
    (entryEnv : SpillEnv) (entryInit : List (Int × Int)) (entryClean : Bool)
    (callsIn : List (String × CallSiteIn)) (f : Func) : SpillFuncCert × Bool × List (String × CallSiteIn) :=
  let loopHeaders := computeLoopHeaders f
  let initMap : List (BlockId × BlockAcc) :=
    [(0, ⟨some (normEnv entryEnv), some entryInit, !useWalk || isEntry || entryClean⟩)]
  let rec go (n : Nat) (stMap : List (BlockId × BlockAcc)) : List (BlockId × BlockAcc) :=
    match n with
    | 0 => stMap
    | n' + 1 =>
        let widen := n' < f.blocks.size * 2 + 2
        let nextMap := f.blocks.toList.foldl (fun acc b =>
          let ba := lookupAssoc acc b.id {}
          match ba.env? with
          | none => acc
          | some e => match (stepSynthStmts helpers frameLo spLo spHi f.stackAllocBytes useWalk false
                (e, ba.written?.getD [], ba.clean) [] b.stmts.toList).1 with
            | none => acc
            | some exitSt => match b.term with
              | .jmp tgt args =>
                  updateEdge loopHeaders f.blocks useWalk widen acc exitSt.1 exitSt.2.1 exitSt.2.2 tgt args
              | .br _ tB tA eB eA | .brCmp _ _ _ tB tA eB eA | .brCmpImm _ _ _ tB tA eB eA =>
                  let eT := spillRefineBranch exitSt.1 b.term true useWalk
                  let eF := spillRefineBranch exitSt.1 b.term false useWalk
                  let acc1 := updateEdge loopHeaders f.blocks useWalk widen acc eT exitSt.2.1 exitSt.2.2 tB tA
                  updateEdge loopHeaders f.blocks useWalk widen acc1 eF exitSt.2.1 exitSt.2.2 eB eA
              | .ret _ | .unreach => acc) stMap
        if nextMap == stMap then stMap else go n' nextMap
  let finalMap := go (f.blocks.size * 6 + 8) initMap
  let (retVal?, retW?, allRetsClean, callsOut) := f.blocks.toList.foldl
    (fun (acc : Option SpillVal × Option (List (Int × Int)) × Bool × List (String × CallSiteIn)) b =>
      let ba := lookupAssoc finalMap b.id {}
      match ba.env? with
      | none => acc
      | some e =>
          let (exitSt?, calls1) := stepSynthStmts helpers frameLo spLo spHi f.stackAllocBytes useWalk true
            (e, ba.written?.getD [], ba.clean) acc.2.2.2 b.stmts.toList
          match exitSt?, b.term with
          | some exitSt, .ret v =>
              let rv := acc.1.elim (exitSt.1.get v) (synthValJoin · (exitSt.1.get v) false)
              let cw := exitSt.2.1.filter fun iv => decide (iv.2 ≤ -4096)
              (some rv, some (joinOptWritten acc.2.1 cw), acc.2.2.1 && exitSt.2.2, calls1)
          | _, _ => (acc.1, acc.2.1, acc.2.2.1, calls1)) (none, none, true, callsIn)
  let blockEnvs := f.blocks.toList.map fun b => (b.id, (lookupAssoc finalMap b.id {}).env?.getD ⟨[]⟩)
  let writtenBlocks := f.blocks.toList.filterMap fun b =>
    let w := (lookupAssoc finalMap b.id {}).written?.getD []
    if w.isEmpty || (b.id == 0 && w == entryInit) then none else some (b.id, w)
  let sum : SpillCallSummary :=
    ⟨f.params, normEnv entryEnv, retVal?.getD .unknown, entryInit, retW?.getD [],
     !isEntry && useWalk && entryClean, !isEntry && useWalk && entryClean && allRetsClean⟩
  (⟨blockEnvs, sum, writtenBlocks⟩, retVal?.isSome, callsOut)

private def sortByDepth (p : Program) (maxDepth : Nat) : List Nat → List Nat :=
  let key (i : Nat) := minNatList (depthsOfNode p maxDepth (i + 1))
  let rec ins (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys => if key x ≤ key y then x :: y :: ys else y :: ins x ys
  List.foldr ins []

/-- Fixed-point whole-program `SpillProgCert` witness synthesizer. Untrusted: callers validate the
    result with the kernel-proved sound `checkSpillProgFrame` or `checkSpillProg`. -/
def synthSpillProgCert (p : Program) (initStackSp : Int := 0x200001000)
    (maxDepth : Nat := p.helpers.size) (useAccWalk : Bool := true) : SpillProgCert :=
  let frameLo : Int := 0x200000000
  let entryEnv : SpillEnv := p.entry.params[0]?.elim ⟨[]⟩ fun r0 => ⟨[(r0, .inputPtr 0 0)]⟩
  let initTable : HelperTable := p.helpers.toList.map fun h => (h.labelPrefix, h.params, none)
  let helperOrder := sortByDepth p maxDepth (List.range p.helpers.size)
  let (eLo, eHi) := nodeSpBounds initStackSp (depthsOfNode p maxDepth 0)
  let rec outer (n : Nat) (tbl : HelperTable) (callsPrev : List (String × CallSiteIn)) : SpillProgCert :=
    let (eFc, _, eCalls) := synthFunc tbl frameLo eLo eHi useAccWalk true entryEnv [] true [] p.entry
    let (helperCerts, nextTbl, callsAll) := helperOrder.foldl
      (fun (acc : List (String × SpillFuncCert) × HelperTable × List (String × CallSiteIn)) i =>
        match p.helpers[i]? with
        | none => acc
        | some hf =>
            let ds := depthsOfNode p maxDepth (i + 1)
            if ds.isEmpty then acc
            else
              let cur := lookupAssoc acc.2.2 hf.labelPrefix {}
              let ci := if cur.reached then cur else lookupAssoc callsPrev hf.labelPrefix {}
              let (hLo, hHi) := nodeSpBounds initStackSp ds
              let (hFc, hasRet, hCalls) := if ci.reached then
                  synthFunc acc.2.1 frameLo hLo hHi useAccWalk false
                    (ci.env?.getD ⟨[]⟩) (ci.init?.getD []) ci.clean acc.2.2 hf
                else
                  (⟨hf.blocks.toList.map (·.id, ⟨[]⟩),
                    ⟨hf.params, ⟨[]⟩, .unknown, [], [], false, false⟩, []⟩, false, acc.2.2)
              let tbl' := if hasRet then
                setAssoc acc.2.1 hf.labelPrefix (hf.params, some hFc.summary) else acc.2.1
              (acc.1 ++ [(hf.labelPrefix, hFc)], tbl', hCalls)) ([], tbl, eCalls)
    let cert : SpillProgCert := ⟨frameLo, eFc, helperCerts, useAccWalk⟩
    match n with
    | 0 => cert
    | n' + 1 => if nextTbl == tbl && callsAll == callsPrev then cert else outer n' nextTbl callsAll
  outer (p.helpers.size * 2 + 4) initTable []

private theorem outer_entry_calleeEntry (p : Program) (frameLo eLo eHi : Int) (maxDepth : Nat)
    (useAccWalk : Bool) (entryEnv : SpillEnv) (helperOrder : List Nat) (initStackSp : Int)
    (n : Nat) (tbl : HelperTable) (callsPrev : List (String × CallSiteIn)) :
    (synthSpillProgCert.outer p initStackSp maxDepth useAccWalk frameLo entryEnv helperOrder eLo eHi
      n tbl callsPrev).entry.summary.calleeEntry = normEnv entryEnv := by
  induction n generalizing tbl callsPrev with
  | zero => rfl
  | succ n' ih =>
    unfold synthSpillProgCert.outer
    dsimp only
    split
    · rfl
    · exact ih _ _

/-- For any single-parameter entrypoint, `synthSpillProgCert` always sets
    `entry.summary.calleeEntry = ⟨[(p0, .inputPtr 0 0)]⟩` (zero-reduction structural fact). -/
theorem synthSpillProgCert_entry_calleeEntry (p : Program) (p0 : VReg)
    (hParams : p.entry.params = #[p0]) (initStackSp : Int) (maxDepth : Nat) (useAccWalk : Bool) :
    (synthSpillProgCert p initStackSp maxDepth useAccWalk).entry.summary.calleeEntry =
      ⟨[(p0, .inputPtr 0 0)]⟩ := by
  unfold synthSpillProgCert
  dsimp only
  rw [outer_entry_calleeEntry, hParams]
  rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillCertSynth."

end LeanSVM.Compiler.SpillCertSynth
