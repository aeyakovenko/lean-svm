/- LeanSVM.Compiler.SpillReachability (M11b, `#169` / `lean-svm#73`): whole-program spill-safety
   certificate `SpillProgCert` and computable checkers `checkSpillProg` / `checkSpillProgFrame`,
   discharging `RuntimeAdmissibility.access` universally by induction on `CertifiedAdmissibility.Reach`. -/
import LeanSVM.Compiler.AllocCheck
import LeanSVM.Compiler.SpillCell
import LeanSVM.Compiler.RuntimeFrameSafety
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.SpillReachability
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler Proofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramBlockRefinement ProgramCallRefinement
open ProgramEndToEnd CertifiedAdmissibility
open SpillSafeProofs SpillTransfer RuntimeFrameSafety
/-! ### 1. Whole-Program Spill Certificate & Computable Checker -/
structure SpillFuncCert where
  blocks : List (BlockId × SpillEnv)
  summary : SpillCallSummary
  writtenBlocks : List (BlockId × List (Int × Int)) := []
  calleeWritesEq0 : List (Int × Int) := []
  calleeWritesNe0 : List (Int × Int) := []
  nonDupParamsEq0 : List Nat := []
  acc0NonDupEq0 : Bool := false
  boxWrittenBlocks : List (BlockId × List BoxWrite) := []
  calleeBoxWrites : List BoxWrite := []
  calleeBoxWritesEq0 : List BoxWrite := []
  calleeBoxWritesNe0 : List BoxWrite := []
  deriving Repr, BEq, Inhabited
structure SpillProgCert where
  frameLo : Int
  entry : SpillFuncCert
  helpers : List (String × SpillFuncCert)
  useAccWalk : Bool := false
  /-- The floor of the `alloc` buffers, as an offset from the entry frame's `r10` (`spillAllocVal`). -/
  allocLo : Option Int := none
  /-- The bytes of buffers each block of each function may still take, with `allocLo`: untrusted data that the
      checker tests against the program (`AllocBound.verifyAllocCert`). -/
  need : AllocBound.AllocCert := ⟨#[], []⟩
  deriving Repr, BEq, Inhabited
def lookupKey {α β : Type} [BEq α] (xs : List (α × β)) (k : α) : Option β := (xs.find? (·.1 == k)).map Prod.snd
def blockWritten (fc : SpillFuncCert) (bid : BlockId) : List (Int × Int) :=
  match lookupKey fc.writtenBlocks bid with
  | some w => w | none => if bid == 0 then fc.summary.calleeInit else []
def blockBoxWritten (fc : SpillFuncCert) (bid : BlockId) : List BoxWrite :=
  (lookupKey fc.boxWrittenBlocks bid).getD []
def callCallerWrites (spLo spHi : Int) (env : SpillEnv) (args : Array VReg) (dst? : Option VReg)
    (cw : List (Int × Int)) (bw : List BoxWrite) : List (Int × Int) :=
  cw.map (fun iv => (iv.1 + 4096, iv.2 + 4096)) ++ instBoxWrites spLo spHi env args dst? bw
def callPostEnv (useWalk : Bool) (env : SpillEnv) (dst? : Option VReg) (summary : SpillCallSummary)
    (args : Array VReg) (valLe : SpillVal → SpillVal → Bool := SpillVal.le) : SpillEnv :=
  let rv := callSiteRetVal useWalk env summary args 4096 valLe
  let afterRet0 := match dst? with | some d => env.set d rv | none => env
  if useWalk then ⟨afterRet0.entries, afterRet0.affRels, [], []⟩ else afterRet0
def funcOfNode (p : Program) : Nat → Option Func
  | 0 => some p.entry
  | i + 1 => p.helpers[i]?
def findHelperIdx? (helpers : List Func) (name : String) (off : Nat := 0) : Option Nat :=
  match helpers with
  | [] => none
  | h :: rest => if h.labelPrefix == name then some off else findHelperIdx? rest name (off + 1)
private def insertNat (a : Nat) (xs : List Nat) : List Nat := if a ∈ xs then xs else a :: xs
private def dedupNat (xs : List Nat) : List Nat := xs.foldr insertNat []
def directCalleesOfFunc (p : Program) (f : Func) : List Nat :=
  dedupNat <| f.blocks.toList.flatMap fun b =>
    b.stmts.toList.filterMap fun s =>
      match s with
      | .call _ fnLabel _ | .callTagWord _ _ fnLabel _ => (findHelperIdx? p.helpers.toList fnLabel).map (· + 1)
      | _ => none
def directCalleesNode (p : Program) (u : Nat) : List Nat :=
  match funcOfNode p u with | some f => directCalleesOfFunc p f | none => []
def reachNodesAtDepth (p : Program) : Nat → List Nat
  | 0 => [0]
  | d + 1 => dedupNat ((reachNodesAtDepth p d).flatMap (directCalleesNode p))
def depthsOfNode (p : Program) (maxDepth u : Nat) : List Nat :=
  (List.range (maxDepth + 1)).filter fun d => u ∈ reachNodesAtDepth p d
def minNatList : List Nat → Nat | [] => 0 | x :: xs => xs.foldl min x
def maxNatList : List Nat → Nat | [] => 0 | x :: xs => xs.foldl max x
def nodeSpBounds (initStackSp : Int) (ds : List Nat) : Int × Int :=
  (initStackSp + 4096 * (minNatList ds : Int), initStackSp + 4096 * (maxNatList ds : Int))
def nodeCerts (ec : FuncCert) (hs : List FuncCert) (p : Program) : Nat → List FuncCert
  | 0 => [ec]
  | i + 1 => match p.helpers[i]? with | some hf => hs.filter fun hc => hc.func.name == hf.name | none => []
def callersOfNode (p : Program) (u : Nat) : List Nat :=
  (List.range (p.helpers.size + 1)).filter fun caller => u ∈ directCalleesNode p caller
def ancestorsAtDist (p : Program) (u : Nat) : Nat → List Nat
  | 0 => [u]
  | k + 1 => dedupNat ((ancestorsAtDist p u k).flatMap (callersOfNode p))
def frameRelInterval (shift : Int) (fc : FuncCert) : Option (Int × Int) :=
  if fcBase fc < fcTotal fc then some (shift - fcTotal fc, shift - fcBase fc) else none
def ancSpillIntervals (p : Program) (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (u : Nat) : List (Int × Int) :=
  (List.range (fcert.maxDepth + 1)).flatMap fun dist =>
    (ancestorsAtDist p u dist).flatMap fun anc =>
      (nodeCerts ec hs p anc).filterMap (frameRelInterval (-(4096 * (dist : Int))))
def allReachSpillIntervalsFor (p : Program) (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (u : Nat) : List (Int × Int) :=
  (depthsOfNode p fcert.maxDepth u).flatMap fun (d : Nat) =>
    (List.range (fcert.maxDepth + 1)).flatMap fun (d' : Nat) =>
      (reachNodesAtDepth p d').flatMap fun v =>
        (nodeCerts ec hs p v).filterMap (frameRelInterval (4096 * ((d' : Int) - (d : Int))))
def reachableFrame (p : Program) (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (d : Nat) (hc : FuncCert) (u : Nat) : Prop :=
  d ≤ fcert.maxDepth ∧ u ∈ reachNodesAtDepth p d ∧ hc ∈ nodeCerts ec hs p u
/-- Call-graph-exact per-frame spill-interval privacy predicate: union of reachable `(d, hc)` active
    `inFrameSpill` slots up to `fcert.maxDepth`, excluding unused helpers and unreachable depths. -/
def frameSpillPrivate (p : Program) (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (initStackSp : UInt64) (a : Ptr) : Prop :=
  ∃ d hc u, reachableFrame p fcert ec hs d hc u ∧
    inFrameSpill (initStackSp + 4096 * UInt64.ofNat d) (fcBase hc) (fcTotal hc) a
def checkSpillAccess (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv)
    (s : Stmt) (rodataSize : Nat := 0) : Bool :=
  match s with
  | .load sz _ b o | .store sz b o _ | .storeImm sz b o _ =>
      spillAccessOk spHi (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz)
  | .loadStack sz _ o | .storeStack sz o _ | .storeStackImm sz o _ =>
      spillAccessOk spHi (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz)
  | .rodataLoad sz _ idx roOff n =>
      decide (0 < n ∧ (spillRange (env.get idx)).2 < (n : Int) ∧
        roOff.toNat + n * rodataStride sz ≤ rodataSize)
  | .alloc .. => true -- its pointer and its room: `checkSpillStmtRange`
  | _ => true
def spillAccessOkNonWalk (spLo spHi : Int) (ancSpills allSpills written : List (Int × Int))
    (isWrite : Bool) (p : SpillVal) (n : Nat) : Bool :=
  spillWritable p n &&
  match spillAddr p with
  | .inputPtr _ _ => true
  | .stackPtr _ bh l h =>
      decide (spHi + bh ≤ 2 ^ 64 ∧ 0x200000000 ≤ spLo + l) &&
      ancSpills.all (fun iv => decide (h + (n : Int) ≤ iv.1 ∨ iv.2 ≤ l)) &&
      (isWrite || ivCoveredBy (l, h + (n : Int)) written ||
        allSpills.all (fun iv => decide (h + (n : Int) ≤ iv.1 ∨ iv.2 ≤ l)))
  | .purePtrBox _ => false
  | .noFrame .. => !isWrite
  | _ => decide (n = 0)
def spillAccessOkFrameRel (spLo spHi : Int) (ancSpills allSpills : List (Int × Int))
    (written : List (Int × Int)) (isWrite : Bool) (p : SpillVal) (n : Nat) : Bool :=
  match spillAddr p with
  | .accWalkOff kind off =>
      decide (0 < n ∧ 0 ≤ off ∧ off + (n : Int) ≤ kind.maxOff)
  | .callerBox clean bytes _ =>
      decide (0 < n ∧ n ≤ bytes) && (isWrite || clean)
  | _ => spillAccessOkNonWalk spLo spHi ancSpills allSpills written isWrite p n
def checkSpillAccessFrame (spLo spHi frameLo : Int) (stackAllocBytes rodataSize : Nat)
    (ancSpills allSpills : List (Int × Int)) (env : SpillEnv) (written : List (Int × Int)) : Stmt → Bool
  | .load sz _ b o =>
      spillAccessOkFrameRel spLo spHi ancSpills allSpills written false
        (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz)
  | .store sz b o _ | .storeImm sz b o _ =>
      spillAccessOkFrameRel spLo spHi ancSpills allSpills written true
        (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz)
  | .loadStack sz _ o =>
      spillAccessOkFrameRel spLo spHi ancSpills allSpills written false
        (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz)
  | .storeStack sz o _ | .storeStackImm sz o _ =>
      spillAccessOkFrameRel spLo spHi ancSpills allSpills written true
        (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz)
  | .rodataLoad sz _ idx roOff n =>
      decide (0 < n ∧ (spillRange (env.get idx)).2 < (n : Int) ∧
        roOff.toNat + n * rodataStride sz ≤ rodataSize)
  | .call _ _ _ | .callTagWord _ _ _ _ =>
      written.all fun iv => ancSpills.all fun anc => decide (iv.2 ≤ anc.1 ∨ anc.2 ≤ iv.1)
  | .alloc .. => true -- its pointer and its room: `checkSpillStmtRange`
  | _ => true
/-- The bytes the host writes through its first argument for the clock and the rent. -/
def sysvarSlotBytes? (sym : String) : Option Nat :=
  if sym == "sol_get_clock_sysvar" then some 40 else if sym == "sol_get_rent_sysvar" then some 24 else none
/-- Where a program with `alloc` may have the host write `n` bytes: what a store of `n` bytes would need. A frame
address must miss the callers' spills; a buffer pointer must have the room and lie above the floor. -/
def sysvarPtrOk (allocLo : Option Int) (spLo spHi : Int) (ancSpills allSpills written : List (Int × Int))
    (p : SpillVal) (n : Nat) : Bool :=
  match spillAddr p with
  | .stackPtr .. => spillAccessOkFrameRel spLo spHi ancSpills allSpills written true p n
  | .regionPtr bl bh _ _ => allocLo.any (fun lo => decide (lo ≤ bl ∧ bh ≤ 0x3EFF8)) && spillWritable p n
  | _ => false
/-- What a program with `alloc` may pass to another program: an instruction header in a buffer
of `alloc`, where no register is saved, and account infos, if any, in such a buffer too. -/
def invokeArgsOk (allocLo : Option Int) (env : SpillEnv) (args : Array VReg) : Bool :=
  let header := (args[0]?.map env.get).getD .unknown
  (match spillAddr header with
    | .regionPtr bl bh _ _ => allocLo.any (fun lo => decide (lo ≤ bl ∧ bh ≤ 0x3EFF8)) && spillWritable header 40
    | _ => false) &&
    (((args[2]?.map env.get).getD .unknown) == .const 0 ||
      match spillAddr ((args[1]?.map env.get).getD .unknown) with
      | .regionPtr bl bh _ _ => allocLo.any (fun lo => decide (lo ≤ bl ∧ bh ≤ 0x3EFF8))
      | _ => false)
private def syscallPostEnv (useWalk : Bool) (env : SpillEnv) (dst? : Option VReg) : SpillEnv :=
  let base := match dst? with | some d => env.set d .unknown | none => env
  if useWalk then ⟨base.entries, base.affRels, [], []⟩ else base
private abbrev AccessFn := Nat → Int → Int → Nat → SpillEnv → List (Int × Int) → Stmt → Bool
private structure SpillCheckOps where
  acc       : AccessFn
  boxSpills : Nat → Option (List (Int × Int) × List (Int × Int)) := fun _ => none
  /-- Whether the host may write the clock or the rent through this pointer: node, `sp` bounds, clean bytes. -/
  host      : Nat → Int → Int → List (Int × Int) → SpillVal → Nat → Bool := fun _ _ _ _ _ _ => true
private def SpillCheckOps.boxCtx (ops : SpillCheckOps) (u : Nat) (spLo spHi : Int) : Option BoxCallCtx :=
  (ops.boxSpills u).map fun ivs => (spLo, spHi, ivs.1, ivs.2)
private def callMaxAcc (useWalk : Bool) (env : SpillEnv) : Nat :=
  if useWalk then env.maxAccCountGe else 0
/-- A local call that leaves its result in `dst?`. -/
private def stepSpillCallWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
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

private def stepSpillStmtWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (stackAllocBytes : Nat) (st : SpillEnv × List (Int × Int) × Bool) :
    Stmt → Option (SpillEnv × List (Int × Int) × Bool)
  -- Where a host call writes is the `host` field's business. With `alloc` it is checked here too, because the count
  -- must not be overwritten, and only this analysis knows where a buffer is. The memory calls are checked here in
  -- every program, except in a function with locals in its frame, which the compiler does not write.
  | .syscall dst? sym args =>
      if bif isMemSym sym then
          memArgsOk cert.allocLo st.1 sym args || (cert.allocLo.isNone && stackAllocBytes != 0) else
          cert.allocLo.isNone || (syscallKeepsCell spHi st.1 sym args &&
            (((sysvarSlotBytes? sym).all fun n =>
                acc.host u spLo spHi st.2.1 ((args[0]?.map st.1.get).getD .unknown) n) &&
              (sym != "sol_invoke_signed_c" || invokeArgsOk cert.allocLo st.1 args))) then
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
      if checkSpillStmtOwn spLo spHi cert.frameLo stackAllocBytes st.1 postEnv s cert.useAccWalk st.2.2
          cert.allocLo &&
          (cert.allocLo.isNone || stmtKeepsCell spLo spHi cert.frameLo stackAllocBytes st.1 s) &&
          acc.acc u spLo spHi stackAllocBytes st.1 st.2.1 s then some (postEnv, postW, postClean) else none
private def runSpillStmtsWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (stackAllocBytes : Nat) : SpillEnv × List (Int × Int) × Bool → List Stmt →
    Option (SpillEnv × List (Int × Int) × Bool)
  | st, [] => some st
  | st, s :: rest =>
      (stepSpillStmtWith acc cert u spLo spHi stackAllocBytes st s).bind
        (runSpillStmtsWith acc cert u spLo spHi stackAllocBytes · rest)
def stepSpillStmt (cert : SpillProgCert) (spLo spHi : Int) (stackAllocBytes : Nat)
    (st : SpillEnv × List (Int × Int)) : Stmt → Option (SpillEnv × List (Int × Int)) := fun s =>
  (stepSpillStmtWith { acc := fun _ lo hi sa e _ s => checkSpillAccess lo hi cert.frameLo sa e s 0 }
    cert 0 spLo spHi stackAllocBytes (st.1, st.2, true) s).map fun r => (r.1, r.2.1)
def runSpillStmts (cert : SpillProgCert) (spLo spHi : Int) (stackAllocBytes : Nat) :
    SpillEnv × List (Int × Int) → List Stmt → Option (SpillEnv × List (Int × Int)) := fun st ss =>
  (runSpillStmtsWith { acc := fun _ lo hi sa e _ s => checkSpillAccess lo hi cert.frameLo sa e s 0 }
    cert 0 spLo spHi stackAllocBytes (st.1, st.2, true) ss).map fun r => (r.1, r.2.1)
def checkEdgeTo (cleanSet : List BlockId) (fc : SpillFuncCert) (blocks : Array Block) (srcEnv : SpillEnv)
    (srcW : List (Int × Int)) (srcClean : Bool) (tgt : BlockId) (args : Array VReg)
    (useWalk : Bool := false) (allowWalkStep : Bool := true) : Bool :=
  let tgtClean := !useWalk || tgt ∈ cleanSet
  match findBlock? blocks.toList tgt, lookupKey fc.blocks tgt with
  | some tb, some tgtEnv =>
      (!useWalk || !tgtClean || srcClean) &&
      checkSpillEdge srcEnv tgtEnv tb.params args useWalk allowWalkStep &&
      writtenLe srcW (blockWritten fc tgt)
  | _, _ => false
abbrev CondWrites := Option (VReg × List (Int × Int) × List (Int × Int))
abbrev CondNonDup := Option (VReg × List VReg × Bool)
def funcPreservesVReg (f : Func) (r : VReg) : Bool :=
  f.blocks.toList.all fun b =>
    b.params.toList.all (fun p => p != r) &&
    b.stmts.toList.all (fun s => decide (r ∉ s.defRegs))
def listNodup {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && listNodup xs
def lastCallCondWrites (cert : SpillProgCert) (spLo spHi : Int) (exitEnv : SpillEnv)
    (ss : List Stmt) : CondWrites :=
  match ss.getLast? with
  | some (.call (some d) fnLabel args) =>
      match lookupKey cert.helpers fnLabel with
      | some hfc => some (d,
          callCallerWrites spLo spHi exitEnv args (some d) hfc.calleeWritesEq0 hfc.calleeBoxWritesEq0,
          callCallerWrites spLo spHi exitEnv args (some d) hfc.calleeWritesNe0 hfc.calleeBoxWritesNe0)
      | none => none
  | _ => none
def mkCondNonDup (d : VReg) (args : Array VReg) (nonDupParams : List Nat)
    (acc0Nd : Bool) : CondNonDup :=
  let rs := nonDupParams.filterMap fun i =>
    match args[i]? with
    | some r => if r != d then some r else none
    | none => none
  if rs.isEmpty && !acc0Nd then none else some (d, rs, acc0Nd)
def lastCallCondNonDup (cert : SpillProgCert) (ss : List Stmt) : CondNonDup :=
  match ss.getLast? with
  | some (.call (some d) fnLabel args) =>
      match lookupKey cert.helpers fnLabel with
      | some hfc => mkCondNonDup d args hfc.nonDupParamsEq0 hfc.acc0NonDupEq0
      | none => none
  | _ => none
def applyCondWrites (w : List (Int × Int)) (condW : CondWrites) (t : Term) (taken : Bool) : List (Int × Int) :=
  match condW, t with
  | some (d, w0, w1), .brCmpImm op l imm _ _ _ _ =>
      if l == d && signExt32 imm == 0 then
        if (op == .eq && taken) || (op == .ne && !taken) then writtenInsertList w0 w
        else if (op == .ne && taken) || (op == .eq && !taken) then writtenInsertList w1 w
        else w
      else w
  | _, _ => w
private def refineCondNonDup (env : SpillEnv) (d : VReg) (rs : List VReg)
    (acc0Nd : Bool) : SpillEnv :=
  let e1 := env.refineNonDup rs
  if acc0Nd then e1.refineAcc0NonDup d else e1
def applyCondNonDup (env : SpillEnv) (condND : CondNonDup) (t : Term) (taken : Bool)
    (useWalk : Bool) : SpillEnv :=
  if !useWalk then env
  else match condND, t with
  | some (d, rs, acc0Nd), .brCmpImm op l imm _ _ _ _ =>
      if l == d && signExt32 imm == 0 && ((op == .eq && taken) || (op == .ne && !taken)) then
        refineCondNonDup env d rs acc0Nd
      else env
  | some (d, rs, acc0Nd), .br cond _ _ _ _ =>
      if cond == d && !taken then refineCondNonDup env d rs acc0Nd
      else env
  | _, _ => env
/-- After `callTagWord t w`, what `w` is where `t` is 0. -/
abbrev CondWord := Option (VReg × VReg × SpillVal)
def lastCallCondWord (cert : SpillProgCert) (ss : List Stmt) : CondWord :=
  match ss.getLast? with
  | some (.callTagWord t w fnLabel _) =>
      match lookupKey cert.helpers fnLabel with
      | some hfc =>
          let v := callSiteWordVal cert.useAccWalk hfc.summary.calleeRetWordEq0 4096
          -- with `t = w` the branch would test the second result
          if t == w || v == .unknown then none else some (t, w, v)
      | none => none
  | _ => none
def applyCondWord (env : SpillEnv) (condWord : CondWord) (t : Term) (taken : Bool) : SpillEnv :=
  match condWord, t with
  | some (tag, w, v), .brCmpImm op l imm _ _ _ _ =>
      if l == tag && signExt32 imm == 0 && ((op == .eq && taken) || (op == .ne && !taken)) then env.set w v
      else env
  | some (tag, w, v), .br cond _ _ _ _ => if cond == tag && !taken then env.set w v else env
  | _, _ => env
private def checkBranchTerm (cleanSet : List BlockId) (fc : SpillFuncCert) (blocks : Array Block)
    (exitSt : SpillEnv × List (Int × Int) × Bool) (t : Term)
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
/-- What a helper's exit that returns register `v` must show of its summary. -/
def checkSpillRet (fc : SpillFuncCert) (exitSt : SpillEnv × List (Int × Int) × Bool) (useWalk : Bool)
    (v : VReg) : Bool :=
  SpillVal.le (exitSt.1.get v) fc.summary.calleeRetVal &&
  writtenLe exitSt.2.1 fc.summary.calleeWrites &&
  (!(decide ((spillRange (exitSt.1.get v)).1 ≤ 0 ∧ 0 ≤ (spillRange (exitSt.1.get v)).2)) ||
    writtenLe exitSt.2.1 fc.calleeWritesEq0) &&
  (exitSt.1.get v == .const 0 || writtenLe exitSt.2.1 fc.calleeWritesNe0) &&
  (!useWalk || !fc.summary.preservesAccClean || !fc.summary.entryClean || exitSt.2.2) &&
  (!useWalk || !(decide ((spillRange (exitSt.1.get v)).1 ≤ 0 ∧ 0 ≤ (spillRange (exitSt.1.get v)).2)) ||
    (fc.nonDupParamsEq0.all (fun i => match fc.summary.calleeParams[i]? with
      | some p => (exitSt.1.get p).isNonDupAcc
      | none => false) &&
     (!fc.acc0NonDupEq0 || exitSt.1.hasAcc0NonDup)))

def checkSpillTerm (cleanSet : List BlockId) (fc : SpillFuncCert) (blocks : Array Block)
    (exitSt : SpillEnv × List (Int × Int) × Bool) (t : Term) (useWalk : Bool := false)
    (allowWalkStep : Bool := true) (condW : CondWrites := none) (condND : CondNonDup := none)
    (condWord : CondWord := none) : Bool :=
  match t with
  | .jmp tgt args => checkEdgeTo cleanSet fc blocks exitSt.1 exitSt.2.1 exitSt.2.2 tgt args useWalk allowWalkStep
  | .br cond tB tA eB eA =>
      checkBranchTerm cleanSet fc blocks exitSt (.br cond tB tA eB eA) tB tA eB eA useWalk allowWalkStep
        condW condND condWord
  | .brCmp op l r tB tA eB eA =>
      checkBranchTerm cleanSet fc blocks exitSt (.brCmp op l r tB tA eB eA) tB tA eB eA useWalk allowWalkStep
        condW condND condWord
  | .brCmpImm op l imm tB tA eB eA =>
      checkBranchTerm cleanSet fc blocks exitSt (.brCmpImm op l imm tB tA eB eA)
        tB tA eB eA useWalk allowWalkStep condW condND condWord
  | .ret v => checkSpillRet fc exitSt useWalk v
  | .unreach => true
  | .retTagWord t w => checkSpillRet fc exitSt useWalk t &&
      SpillVal.le (exitSt.1.get w) fc.summary.calleeRetWord &&
      (!(decide ((spillRange (exitSt.1.get t)).1 ≤ 0 ∧ 0 ≤ (spillRange (exitSt.1.get t)).2)) ||
        SpillVal.le (exitSt.1.get w) fc.summary.calleeRetWordEq0)
private def checkSpillBoxRet (fc : SpillFuncCert) (exitEnv : SpillEnv) (exitBW : List BoxWrite)
    (v : VReg) : Bool :=
  boxWrittenLe exitBW fc.calleeBoxWrites &&
  (!(decide ((spillRange (exitEnv.get v)).1 ≤ 0 ∧ 0 ≤ (spillRange (exitEnv.get v)).2)) ||
    boxWrittenLe exitBW fc.calleeBoxWritesEq0) &&
  (exitEnv.get v == .const 0 || boxWrittenLe exitBW fc.calleeBoxWritesNe0)

def checkSpillBoxTerm (fc : SpillFuncCert) (exitEnv : SpillEnv) (exitBW : List BoxWrite) : Term → Bool
  | .jmp tgt _ => boxWrittenLe exitBW (blockBoxWritten fc tgt)
  | .br _ tB _ eB _ | .brCmp _ _ _ tB _ eB _ | .brCmpImm _ _ _ tB _ eB _ =>
      boxWrittenLe exitBW (blockBoxWritten fc tB) && boxWrittenLe exitBW (blockBoxWritten fc eB)
  | .ret v => checkSpillBoxRet fc exitEnv exitBW v
  | .unreach => true
  | .retTagWord t _ => checkSpillBoxRet fc exitEnv exitBW t
def boxWritesValid (f : Func) (fc : SpillFuncCert) : Bool :=
  let allBws := fc.calleeBoxWrites ++ fc.calleeBoxWritesEq0 ++ fc.calleeBoxWritesNe0 ++
    fc.boxWrittenBlocks.flatMap Prod.snd
  (blockBoxWritten fc 0).isEmpty &&
  (allBws.isEmpty ||
    (listNodup f.params.toList &&
      allBws.all fun e => match f.params[e.1]? with
        | some p => funcPreservesVReg f p
        | none => false))
private def termTargets : Term → List BlockId
  | .jmp tgt _ => [tgt]
  | .br _ tB _ eB _ | .brCmp _ _ _ tB _ eB _ | .brCmpImm _ _ _ tB _ eB _ => [tB, eB]
  | _ => []
private def computeWalkCleanBlocks (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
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
private def stmtsPreserveClean (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat)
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
private def funcPreservesClean (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat)
    (spLo spHi : Int) (fc : SpillFuncCert) (f : Func) : Bool :=
  f.blocks.toList.all fun b =>
    match lookupKey fc.blocks b.id with
    | some e => stmtsPreserveClean acc cert u spLo spHi f.stackAllocBytes (e, blockWritten fc b.id) b.stmts.toList
    | none => false
private def checkSpillBlockWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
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
private def checkSpillFuncWith (acc : SpillCheckOps) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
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
private theorem framesEnd_eq_frameTop : (framesEnd : Nat) = AllocBound.frameTop 32 := by decide
private def checkSpillProgWith (acc : SpillCheckOps) (maxDepth : Nat) (initStackSp : Int)
    (cert : SpillProgCert) (p : Program) : Bool :=
  let (eLo, eHi) := nodeSpBounds initStackSp (depthsOfNode p maxDepth 0)
  -- A program with `alloc` has a floor, and only such a program: it is the one with a stack cell (`cellOf`).
  (cert.allocLo.isSome == p.allocates) &&
  -- The floor is above the frames of 32 calls: the room `verifyAllocCert` bounds the count by.
  -- The frames of the deepest call end below the floor, wherever the entry frame is.
  (cert.allocLo.all fun lo => decide (0x200001000 + lo = (AllocBound.floorTop maxDepth : Int) ∧
    cert.frameLo ≤ 0x200001000 + lo ∧ initStackSp + 4096 * maxDepth ≤ (AllocBound.frameTop maxDepth : Int)) &&
    AllocBound.verifyAllocCert p maxDepth cert.need) &&
  decide (cert.frameLo ≤ 0x300000000 ∧ initStackSp + 4096 * maxDepth ≤ framesEnd) &&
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
/-- Computable whole-program spill-safety checker (frame-relative across call depths `0..maxDepth`). -/
def checkSpillProg (cert : SpillProgCert) (p : Program)
    (initStackSp : Int := 0x200001000) (maxDepth : Nat := 1) : Bool :=
  checkSpillProgWith { acc := fun _ lo hi sa e w s =>
    match s with
    | .call _ _ _ | .callTagWord _ _ _ _ => w.isEmpty
    | _ => checkSpillAccess lo hi cert.frameLo sa e s 0 }
    maxDepth initStackSp cert p
/-- A load or store inside an `alloc` buffer. The buffers start at the floor, above every frame, so no spill is
there. -/
private def regionAccess (allocLo : Option Int) (spLo spHi : Int) (env : SpillEnv) (s : Stmt) : Bool :=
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
/-- The frame-aware checks, with the spill intervals of node `u` (`ancSpillIntervals`, `allReachSpillIntervalsFor`)
read from `ivs`. -/
@[specialize] private def frameOpsWith (ivs : Nat → List (Int × Int) × List (Int × Int)) (cert : SpillProgCert)
    (rodataSize : Nat) : SpillCheckOps :=
  { acc := fun u lo hi sa e w s => regionAccess cert.allocLo lo hi e s ||
      checkSpillAccessFrame lo hi cert.frameLo sa rodataSize (ivs u).1 (ivs u).2 e w s
    boxSpills := fun u => some (ivs u)
    host := fun u lo hi w q n => sysvarPtrOk cert.allocLo lo hi (ivs u).1 (ivs u).2 w q n }
private def frameIntervals (p : Program) (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (u : Nat) : List (Int × Int) × List (Int × Int) :=
  (ancSpillIntervals p fcert ec hs u, allReachSpillIntervalsFor p fcert ec hs u)
private def frameOps (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (cert : SpillProgCert) (p : Program) : SpillCheckOps :=
  frameOpsWith (frameIntervals p fcert ec hs) cert p.rodata.size
/- `frameIntervals` walks the call graph and every function's statements, and the checks ask for it at every
   statement. The compiled form holds each node's value once it is asked for. -/
private def frameOpsFast (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (cert : SpillProgCert) (p : Program) : SpillCheckOps :=
  let held : Array (Thunk (List (Int × Int) × List (Int × Int))) :=
    Array.ofFn (n := p.helpers.size + 1) fun u => Thunk.mk fun _ => frameIntervals p fcert ec hs u.val
  frameOpsWith (fun u => match held[u]? with
    | some t => t.get
    | none => frameIntervals p fcert ec hs u) cert p.rodata.size
@[csimp] private theorem frameOps_eq_fast : @frameOps = @frameOpsFast := by
  funext fcert ec hs cert p
  unfold frameOps frameOpsFast
  refine congrArg (fun ivs => frameOpsWith ivs cert p.rodata.size) (funext fun u => ?_)
  simp only [Array.getElem?_ofFn]
  split
  · next t h =>
    split at h
    · cases h; rfl
    · exact absurd h (by simp)
  · rfl
/-- Frame-spill-aware whole-program checker supporting caller-ancestor spill exclusions,
    IR stack accesses (`.loadStack`/`.storeStack`/`.stackAddr`), clean-written tracking, and `.rodataLoad`. -/
def checkSpillProgFrame (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (initStackSp : Int) (cert : SpillProgCert) (p : Program) : Bool :=
  checkSpillProgWith (frameOps fcert ec hs cert p) fcert.maxDepth initStackSp cert p
/-! ### 1b. The same check, a function at a time

A certificate decides one function per declaration and joins them with `checkSpillProgFrame_of_nodes`. A node is
a function: the entry is `0`, helper `i` is `i + 1`. -/

def spillNode (cert : SpillProgCert) (p : Program) : Nat → Option (SpillFuncCert × Func)
  | 0 => some (cert.entry, p.entry)
  | i + 1 => p.helpers[i]?.bind fun hf => (lookupKey cert.helpers hf.labelPrefix).map fun hfc => (hfc, hf)

/-- The part of `checkSpillProgFrame` that reads one function. -/
def spillNodeCheck (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) (initStackSp : Int)
    (cert : SpillProgCert) (p : Program) (u : Nat) : Bool :=
  match spillNode cert p u with
  | none => false
  | some (fc, f) =>
    let b := nodeSpBounds initStackSp (depthsOfNode p fcert.maxDepth u)
    checkSpillFuncWith (frameOps fcert ec hs cert p) cert u b.1 b.2 fc f

/-- The conditions on the program that are not about one function. -/
def spillProgHeadBase (fcert : FrameLayoutCert) (initStackSp : Int) (cert : SpillProgCert) (p : Program) : Bool :=
  (cert.allocLo.isSome == p.allocates) &&
  (cert.allocLo.all fun lo => decide (0x200001000 + lo = (AllocBound.floorTop fcert.maxDepth : Int) ∧
    cert.frameLo ≤ 0x200001000 + lo ∧
    initStackSp + 4096 * fcert.maxDepth ≤ (AllocBound.frameTop fcert.maxDepth : Int))) &&
  decide (cert.frameLo ≤ 0x300000000 ∧ initStackSp + 4096 * fcert.maxDepth ≤ framesEnd) &&
  cert.entry.summary.calleeInit.isEmpty &&
  cert.entry.summary.calleeEntry.entries.all (fun kv => !kv.2.isCallerBox) &&
  cert.entry.summary.calleeEntry.stackSlots.all (fun sl => !sl.2.isCallerBox) &&
  cert.entry.summary.calleeEntry.boxSlots.all (fun bs => !bs.2.2.isCallerBox)

/-- The program-wide conditions: the cheap ones, and the bound on the buffers. -/
def spillProgHead (fcert : FrameLayoutCert) (initStackSp : Int) (cert : SpillProgCert) (p : Program) : Bool :=
  spillProgHeadBase fcert initStackSp cert p &&
  (cert.allocLo.isNone || AllocBound.verifyAllocCert p fcert.maxDepth cert.need)

theorem checkSpillProgFrame_of_nodes {fcert ec hs initStackSp cert p}
    (hHead : spillProgHead fcert initStackSp cert p = true)
    (hEntry : spillNodeCheck fcert ec hs initStackSp cert p 0 = true)
    (hHelpers : ∀ i, i < p.helpers.size →
      depthsOfNode p fcert.maxDepth (i + 1) = [] ∨ spillNodeCheck fcert ec hs initStackSp cert p (i + 1) = true) :
    checkSpillProgFrame fcert ec hs initStackSp cert p = true := by
  unfold checkSpillProgFrame checkSpillProgWith
  have hAlloc : (cert.allocLo.all fun lo => decide (0x200001000 + lo = (AllocBound.floorTop fcert.maxDepth : Int) ∧
      cert.frameLo ≤ 0x200001000 + lo ∧
      initStackSp + 4096 * fcert.maxDepth ≤ (AllocBound.frameTop fcert.maxDepth : Int)) &&
      AllocBound.verifyAllocCert p fcert.maxDepth cert.need) = true := by
    simp only [spillProgHead, spillProgHeadBase, Bool.and_eq_true] at hHead
    obtain ⟨⟨⟨⟨⟨⟨⟨-, room⟩, -⟩, -⟩, -⟩, -⟩, -⟩, bound⟩ := hHead
    cases h : cert.allocLo with
    | none => rfl
    | some lo =>
      rw [h] at room bound
      simp only [Option.isNone_some, Bool.false_or] at bound
      simp only [Option.all_some, Bool.and_eq_true] at room ⊢
      exact ⟨room, bound⟩
  simp only [spillProgHead, spillProgHeadBase, Bool.and_eq_true] at hHead
  obtain ⟨⟨⟨⟨⟨⟨⟨a, -⟩, c⟩, d⟩, e⟩, f⟩, g⟩, -⟩ := hHead
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨a, by simpa only [Bool.and_eq_true] using hAlloc⟩, c⟩, d⟩, e⟩, f⟩, g⟩, hEntry⟩, ?_⟩
  rw [List.all_eq_true]
  intro i hi
  have hi' : i < p.helpers.size := List.mem_range.mp hi
  rw [Array.getElem?_eq_getElem hi']
  dsimp only
  split
  · rfl
  · rename_i hds
    rcases hHelpers i hi' with h | h
    · exact absurd (by rw [h]; rfl) hds
    · simp only [spillNodeCheck, spillNode, Array.getElem?_eq_getElem hi', Option.bind_some] at h
      cases hl : lookupKey cert.helpers p.helpers[i].labelPrefix with
      | none => simp [hl] at h
      | some hfc => simpa [hl] using h

/-! A large function's check does not fit one declaration either: it is decided in parts, with what all its blocks
use computed once. -/

structure SpillNodeData where
  lo : Int
  hi : Int
  anc : List (Int × Int)
  reach : List (Int × Int)
  clean : List BlockId
  deriving DecidableEq, Repr

/-- `frameOps` at one function, with the spill intervals given. -/
private def nodeOps (cert : SpillProgCert) (rodataSize : Nat) (anc reach : List (Int × Int)) : SpillCheckOps :=
  { acc := fun _ lo hi sa e w s => regionAccess cert.allocLo lo hi e s ||
      checkSpillAccessFrame lo hi cert.frameLo sa rodataSize anc reach e w s
    boxSpills := fun _ => some (anc, reach)
    host := fun _ lo hi w q n => sysvarPtrOk cert.allocLo lo hi anc reach w q n }

def spillNodeData (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) (initStackSp : Int)
    (cert : SpillProgCert) (p : Program) (u : Nat) (fc : SpillFuncCert) (f : Func) : SpillNodeData :=
  let b := nodeSpBounds initStackSp (depthsOfNode p fcert.maxDepth u)
  let anc := ancSpillIntervals p fcert ec hs u
  let reach := allReachSpillIntervalsFor p fcert ec hs u
  ⟨b.1, b.2, anc, reach, computeWalkCleanBlocks (nodeOps cert p.rodata.size anc reach) cert u b.1 b.2 fc f⟩

/-- The blocks a walk may enter clean, from the function's spill intervals. -/
def spillNodeClean (cert : SpillProgCert) (p : Program) (u : Nat) (d : SpillNodeData) (fc : SpillFuncCert)
    (f : Func) : List BlockId :=
  computeWalkCleanBlocks (nodeOps cert p.rodata.size d.anc d.reach) cert u d.lo d.hi fc f

/-- A function's data, one component per declaration. -/
theorem spillNodeData_of_parts {fcert ec hs initStackSp cert p u fc f d}
    (bounds : nodeSpBounds initStackSp (depthsOfNode p fcert.maxDepth u) = (d.lo, d.hi))
    (anc : ancSpillIntervals p fcert ec hs u = d.anc)
    (reach : allReachSpillIntervalsFor p fcert ec hs u = d.reach)
    (clean : spillNodeClean cert p u d fc f = d.clean) :
    spillNodeData fcert ec hs initStackSp cert p u fc f = d := by
  cases d
  simp only [spillNodeData, spillNodeClean] at anc reach clean bounds ⊢
  subst anc reach clean
  simp only [bounds]

/-- A function's data, certificate and body, for the emitter. -/
def spillNodeInfo (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) (initStackSp : Int)
    (cert : SpillProgCert) (p : Program) (u : Nat) : Option (SpillNodeData × SpillFuncCert × Func) :=
  (spillNode cert p u).map fun n => (spillNodeData fcert ec hs initStackSp cert p u n.1 n.2, n.1, n.2)

/-- The conditions on a function that are not about one block. -/
def spillNodeHead (cert : SpillProgCert) (p : Program) (u : Nat) (d : SpillNodeData) (fc : SpillFuncCert)
    (f : Func) : Bool :=
  decide (fc.summary.calleeParams = f.params) &&
  writtenLe fc.summary.calleeInit (blockWritten fc 0) &&
  (fc.summary.calleeWrites ++ fc.calleeWritesEq0 ++ fc.calleeWritesNe0).all (fun iv => decide (iv.2 ≤ -4096)) &&
  (!cert.useAccWalk || !(u == 0 || fc.summary.entryClean) || 0 ∈ d.clean) &&
  (!cert.useAccWalk || !fc.summary.preservesAccClean ||
    (u != 0 && (fc.summary.entryClean ||
      funcPreservesClean (nodeOps cert p.rodata.size d.anc d.reach) cert u d.lo d.hi fc f))) &&
  (!cert.useAccWalk || fc.nonDupParamsEq0.isEmpty ||
    (listNodup f.params.toList &&
      fc.nonDupParamsEq0.all fun i => match f.params[i]? with
        | some p => funcPreservesVReg f p
        | none => false)) &&
  boxWritesValid f fc &&
  (match lookupKey fc.blocks 0 with | some e => fc.summary.calleeEntry.le e | none => false)

def spillNodeBlock (cert : SpillProgCert) (p : Program) (u : Nat) (d : SpillNodeData) (fc : SpillFuncCert)
    (f : Func) (b : Block) : Bool :=
  checkSpillBlockWith (nodeOps cert p.rodata.size d.anc d.reach) cert u d.lo d.hi d.clean fc f b

private theorem stepSpillStmtWith_ops {a b : SpillCheckOps} {u : Nat} (h : a.acc u = b.acc u)
    (hb : a.boxSpills u = b.boxSpills u) (hh : a.host u = b.host u) (cert : SpillProgCert) (lo hi : Int) (sa : Nat)
    (st : SpillEnv × List (Int × Int) × Bool) (s : Stmt) :
    stepSpillStmtWith a cert u lo hi sa st s = stepSpillStmtWith b cert u lo hi sa st s := by
  cases s <;> simp only [stepSpillStmtWith, stepSpillCallWith, SpillCheckOps.boxCtx, h, hb, hh] <;> rfl

private theorem runSpillStmtsWith_ops {a b : SpillCheckOps} {u : Nat} (h : a.acc u = b.acc u)
    (hb : a.boxSpills u = b.boxSpills u) (hh : a.host u = b.host u) (cert : SpillProgCert) (lo hi : Int) (sa : Nat)
    (ss : List Stmt) : ∀ st : SpillEnv × List (Int × Int) × Bool,
    runSpillStmtsWith a cert u lo hi sa st ss = runSpillStmtsWith b cert u lo hi sa st ss := by
  induction ss with
  | nil => intro st; rfl
  | cons s rest ih =>
    intro st
    simp only [runSpillStmtsWith, stepSpillStmtWith_ops h hb hh, ih]

private theorem stmtsPreserveClean_ops {a b : SpillCheckOps} {u : Nat} (h : a.acc u = b.acc u)
    (hb : a.boxSpills u = b.boxSpills u) (hh : a.host u = b.host u) (cert : SpillProgCert) (lo hi : Int) (sa : Nat)
    (ss : List Stmt) : ∀ st : SpillEnv × List (Int × Int),
    stmtsPreserveClean a cert u lo hi sa st ss = stmtsPreserveClean b cert u lo hi sa st ss := by
  induction ss with
  | nil => intro st; rfl
  | cons s rest ih =>
    intro st
    cases s <;> simp only [stmtsPreserveClean, stepSpillStmtWith_ops h hb hh, ih]

/-! A very long block does not fit one declaration: its statements run a piece at a time, with the state between
two pieces as data. -/

abbrev SpillState := SpillEnv × List (Int × Int) × Bool

def spillNodeRun (cert : SpillProgCert) (p : Program) (u : Nat) (d : SpillNodeData) (f : Func) (st : SpillState)
    (ss : List Stmt) : Option SpillState :=
  runSpillStmtsWith (nodeOps cert p.rodata.size d.anc d.reach) cert u d.lo d.hi f.stackAllocBytes st ss

theorem spillNodeRun_step {cert p u d f st mid out} {ss : List Stmt} {k n : Nat}
    (first : spillNodeRun cert p u d f st ((ss.drop k).take n) = some mid)
    (rest : spillNodeRun cert p u d f mid (ss.drop (k + n)) = out) :
    spillNodeRun cert p u d f st (ss.drop k) = out := by
  have append : ∀ (a b : List Stmt) (st : SpillState), spillNodeRun cert p u d f st a = some mid →
      spillNodeRun cert p u d f st (a ++ b) = spillNodeRun cert p u d f mid b := by
    intro a
    induction a with
    | nil =>
      intro b st h
      simp only [spillNodeRun, runSpillStmtsWith, Option.some.injEq] at h
      rw [h, List.nil_append]
    | cons s rest ih =>
      intro b st h
      simp only [spillNodeRun, runSpillStmtsWith, List.cons_append, Option.bind_eq_some_iff] at h ih ⊢
      obtain ⟨st', hs, hr⟩ := h
      rw [hs]
      exact ih b st' hr
  have h := append _ (ss.drop (k + n)) st first
  rw [← List.drop_drop, List.take_append_drop, List.drop_drop] at h
  rw [h]
  exact rest

/-- What a block's check still asks when its statements have run. -/
def spillNodeExit (cert : SpillProgCert) (d : SpillNodeData) (fc : SpillFuncCert) (f : Func) (b : Block)
    (x : SpillState) : Bool :=
  let exitBW := boxWrittenAfterStmts f.params fc.summary.calleeEntry (funcPreservesVReg f)
    (blockBoxWritten fc b.id) b.stmts.toList
  checkSpillTerm d.clean fc f.blocks x b.term cert.useAccWalk (!fc.summary.fixesWalkIdx)
    (lastCallCondWrites cert d.lo d.hi x.1 b.stmts.toList)
    (lastCallCondNonDup cert b.stmts.toList) (lastCallCondWord cert b.stmts.toList) &&
  checkSpillBoxTerm fc x.1 exitBW b.term

theorem spillNodeBlock_of_run {cert p u d fc f b e w c x}
    (entry : lookupKey fc.blocks b.id = some e)
    (written : blockWritten fc b.id = w)
    (clean : (!cert.useAccWalk || b.id ∈ d.clean) = c)
    (run : spillNodeRun cert p u d f (e, w, c) (b.stmts.toList.drop 0) = some x)
    (exit : spillNodeExit cert d fc f b x = true) :
    spillNodeBlock cert p u d fc f b = true := by
  subst written clean
  simp only [spillNodeRun, List.drop_zero] at run
  simp only [spillNodeBlock, checkSpillBlockWith, entry, run]
  exact exit

/-- Whether the walk may enter this block clean and leave it so. -/
def spillNodeSelf (cert : SpillProgCert) (p : Program) (u : Nat) (d : SpillNodeData) (fc : SpillFuncCert) (f : Func)
    (b : Block) : Option BlockId :=
  match lookupKey fc.blocks b.id with
  | some e =>
    match spillNodeRun cert p u d f (e, blockWritten fc b.id, true) b.stmts.toList with
    | some (_, _, true) => some b.id
    | _ => none
  | none => none

theorem spillNodeSelf_of_run {cert p u d fc f b e w x}
    (entry : lookupKey fc.blocks b.id = some e)
    (written : blockWritten fc b.id = w)
    (run : spillNodeRun cert p u d f (e, w, true) (b.stmts.toList.drop 0) = some x) :
    spillNodeSelf cert p u d fc f b = if x.2.2 then some b.id else none := by
  subst written
  simp only [List.drop_zero] at run
  obtain ⟨env, written, flag⟩ := x
  simp only [spillNodeSelf, entry, run]
  cases flag
  all_goals rfl

/-- The clean blocks, given those that keep the walk clean by themselves. -/
def spillCleanFrom (cert : SpillProgCert) (u : Nat) (fc : SpillFuncCert) (f : Func) (self : List BlockId) :
    List BlockId :=
  if !cert.useAccWalk || !(u == 0 || fc.summary.entryClean) then []
  else computeWalkCleanBlocks.go f self f.blocks.size (f.blocks.toList.map (·.id))

theorem spillNodeClean_of_self {cert p u d fc f self}
    (h : f.blocks.toList.filterMap (spillNodeSelf cert p u d fc f) = self)
    (clean : spillCleanFrom cert u fc f self = d.clean) : spillNodeClean cert p u d fc f = d.clean := by
  subst h
  rw [← clean]
  rfl

theorem spillNodeCheck_of_parts {fcert ec hs initStackSp cert p u fc f d}
    (hn : spillNode cert p u = some (fc, f))
    (hd : spillNodeData fcert ec hs initStackSp cert p u fc f = d)
    (hHead : spillNodeHead cert p u d fc f = true)
    (hBlocks : f.blocks.toList.all (spillNodeBlock cert p u d fc f) = true) :
    spillNodeCheck fcert ec hs initStackSp cert p u = true := by
  simp only [spillNodeCheck, hn]
  subst hd
  have h : (frameOps fcert ec hs cert p).acc u =
      (nodeOps cert p.rodata.size (ancSpillIntervals p fcert ec hs u)
        (allReachSpillIntervalsFor p fcert ec hs u)).acc u := rfl
  have hb : (frameOps fcert ec hs cert p).boxSpills u =
      (nodeOps cert p.rodata.size (ancSpillIntervals p fcert ec hs u)
        (allReachSpillIntervalsFor p fcert ec hs u)).boxSpills u := rfl
  have hh : (frameOps fcert ec hs cert p).host u =
      (nodeOps cert p.rodata.size (ancSpillIntervals p fcert ec hs u)
        (allReachSpillIntervalsFor p fcert ec hs u)).host u := rfl
  have hc : ∀ lo hi, computeWalkCleanBlocks (frameOps fcert ec hs cert p) cert u lo hi fc f
      = computeWalkCleanBlocks (nodeOps cert p.rodata.size (ancSpillIntervals p fcert ec hs u)
        (allReachSpillIntervalsFor p fcert ec hs u)) cert u lo hi fc f := by
    intro lo hi
    simp only [computeWalkCleanBlocks, runSpillStmtsWith_ops h hb hh]
  have hp : ∀ lo hi, funcPreservesClean (frameOps fcert ec hs cert p) cert u lo hi fc f
      = funcPreservesClean (nodeOps cert p.rodata.size (ancSpillIntervals p fcert ec hs u)
        (allReachSpillIntervalsFor p fcert ec hs u)) cert u lo hi fc f := by
    intro lo hi
    simp only [funcPreservesClean, stmtsPreserveClean_ops h hb hh]
  have hk : ∀ lo hi clean, checkSpillBlockWith (frameOps fcert ec hs cert p) cert u lo hi clean fc f
      = checkSpillBlockWith (nodeOps cert p.rodata.size (ancSpillIntervals p fcert ec hs u)
        (allReachSpillIntervalsFor p fcert ec hs u)) cert u lo hi clean fc f := by
    intro lo hi clean
    funext blk
    simp only [checkSpillBlockWith, runSpillStmtsWith_ops h hb hh]
  unfold spillNodeBlock at hBlocks
  simp only [spillNodeHead, spillNodeData] at hHead hBlocks
  simp only [checkSpillFuncWith, hc, hp, hk, Bool.and_eq_true] at hHead ⊢
  exact ⟨hHead, hBlocks⟩

/-! ### 2. Call-Graph Reachability, Transfer, Terminator, and Evaluator Soundness -/
private theorem retState_fields (ir : IRState) (dst? : Option VReg) (rv : UInt64) (mem' : UInt64 → UInt8) :
    (retState ir dst? rv mem').stackPtr = ir.stackPtr ∧
    (retState ir dst? rv mem').rodataBase = ir.rodataBase ∧
    (retState ir dst? rv mem').rodataBytes = ir.rodataBytes ∧
    (retState ir dst? rv mem').mem = mem' := by
  cases dst?
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩
private theorem sp_4096_toNat {sp : UInt64} {d : Nat} (hB : sp.toNat + 4096 * d < 2 ^ 64) :
    (sp + 4096 * UInt64.ofNat d).toNat = sp.toNat + 4096 * d := by
  rw [mul_4096_u64, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega
private theorem initFuncIRState_stackPtr (f : Func) (args : List UInt64) (mem : UInt64 → UInt8)
    (sp roB : UInt64) (ro : ByteArray) :
    (initFuncIRState f args mem sp roB ro).stackPtr = sp :=
  bindParallelVals_stackPtr _ _
private theorem checkCertFrames_parts {fcert ec hs} (h : checkCertFrames fcert ec hs = true) :
    fcTotal ec ≤ fcert.maxFrameBytes ∧ ∀ hc ∈ hs, fcTotal hc ≤ fcert.maxFrameBytes := by
  simp only [checkCertFrames, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h
theorem checkFrameLayout_max {fcert p} (h : checkFrameLayout fcert p = true) :
    fcert.maxDepth < maxCallDepth ∧ fcert.maxFrameBytes ≤ 4096 := by
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Nat.lt_of_lt_of_le h.1.1.1 (Nat.sub_le _ _), h.1.1.2⟩
private theorem mem_insertNat {x a : Nat} {xs : List Nat} :
    x ∈ insertNat a xs ↔ x = a ∨ x ∈ xs := by
  unfold insertNat
  by_cases h : a ∈ xs
  · simp only [h, ↓reduceIte]
    exact ⟨Or.inr, fun hEq => hEq.elim (fun ha => ha ▸ h) id⟩
  · simp only [h, ↓reduceIte, List.mem_cons]
private theorem array_lt_of_getElem? {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : i < a.size :=
  Classical.byContradiction fun hn => by
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hn)] at h
    cases h
private theorem mem_dedupNat {x : Nat} {xs : List Nat} : x ∈ dedupNat xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupNat]
  | cons a t ih =>
    simp only [dedupNat, List.foldr_cons, mem_insertNat, List.mem_cons] at ih ⊢
    exact or_congr_right ih
private theorem foldl_min_le : ∀ (xs : List Nat) (a x : Nat), (a ≤ x ∨ x ∈ xs) → xs.foldl min a ≤ x
  | [], a, x, hx => by
    simp only [List.not_mem_nil, or_false] at hx
    exact hx
  | y :: t, a, x, hx => by
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    apply foldl_min_le t (min a y) x
    rcases hx with hLe | hEq | ht
    · exact Or.inl (Nat.le_trans (Nat.min_le_left a y) hLe)
    · exact Or.inl (hEq ▸ Nat.min_le_right a y)
    · exact Or.inr ht
private theorem le_foldl_max : ∀ (xs : List Nat) (a x : Nat), (x ≤ a ∨ x ∈ xs) → x ≤ xs.foldl max a
  | [], a, x, hx => by
    simp only [List.not_mem_nil, or_false] at hx
    exact hx
  | y :: t, a, x, hx => by
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    apply le_foldl_max t (max a y) x
    rcases hx with hLe | hEq | ht
    · exact Or.inl (Nat.le_trans hLe (Nat.le_max_left a y))
    · exact Or.inl (hEq ▸ Nat.le_max_right a y)
    · exact Or.inr ht
private theorem nodeSpBounds_mem {initStackSp : Int} {ds : List Nat} {d : Nat} (h : d ∈ ds) :
    (nodeSpBounds initStackSp ds).1 ≤ initStackSp + 4096 * (d : Int) ∧
    initStackSp + 4096 * (d : Int) ≤ (nodeSpBounds initStackSp ds).2 := by
  cases ds with
  | nil => cases h
  | cons x t =>
    simp only [List.mem_cons] at h
    have hMin := foldl_min_le t x d (h.imp (fun he => Nat.le_of_eq he.symm) id)
    have hMax := le_foldl_max t x d (h.imp Nat.le_of_eq id)
    simp only [nodeSpBounds, minNatList, maxNatList]
    omega
private theorem depthsOfNode_mem {p : Program} {maxDepth u d : Nat}
    (hd : d ≤ maxDepth) (hu : u ∈ reachNodesAtDepth p d) : d ∈ depthsOfNode p maxDepth u := by
  simp only [depthsOfNode, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨Nat.lt_succ_of_le hd, hu⟩
private theorem findHelper?_lbl : ∀ {hs : List Func} {name : String} {hf : Func},
    findHelper? hs name = some hf → hf.labelPrefix = name
  | [], _, _, h => by simp [findHelper?] at h
  | h :: t, name, hf, hF => by
    by_cases hc : (h.labelPrefix == name) = true
    · simp only [findHelper?, List.find?, hc] at hF
      cases hF
      exact beq_iff_eq.mp hc
    · have hB : (h.labelPrefix == name) = false := Bool.eq_false_iff.mpr hc
      simp only [findHelper?, List.find?, hB] at hF
      exact findHelper?_lbl hF
private theorem findHelperIdx_aux : ∀ (hs : List Func) (name : String) (off : Nat),
    (∀ hf, findHelper? hs name = some hf →
      ∃ idx, findHelperIdx? hs name off = some idx ∧ off ≤ idx ∧ hs[idx - off]? = some hf) ∧
    (∀ idx, findHelperIdx? hs name off = some idx →
      ∃ hf, findHelper? hs name = some hf ∧ off ≤ idx ∧ hs[idx - off]? = some hf)
  | [], name, off => ⟨(fun _ h => by simp [findHelper?] at h), (fun _ h => by simp [findHelperIdx?] at h)⟩
  | h :: t, name, off => by
    constructor
    · intro hf hFind
      by_cases hc : (h.labelPrefix == name) = true
      · simp only [findHelper?, List.find?, hc, findHelperIdx?, ↓reduceIte] at hFind ⊢
        cases hFind
        exact ⟨off, rfl, Nat.le_refl _, by simp⟩
      · have hF : (h.labelPrefix == name) = false := Bool.eq_false_iff.mpr hc
        simp only [findHelper?, List.find?, hF, findHelperIdx?, Bool.false_eq_true, ↓reduceIte] at hFind ⊢
        obtain ⟨idx, hI, hLe, hGet⟩ := (findHelperIdx_aux t name (off + 1)).1 hf hFind
        have hSub : idx - off = (idx - (off + 1)) + 1 := by omega
        exact ⟨idx, hI, Nat.le_of_succ_le hLe, by simpa [hSub] using hGet⟩
    · intro idx hIdx
      by_cases hc : (h.labelPrefix == name) = true
      · simp only [findHelper?, List.find?, hc, findHelperIdx?, ↓reduceIte] at hIdx ⊢
        cases hIdx
        exact ⟨h, rfl, Nat.le_refl _, by simp⟩
      · have hF : (h.labelPrefix == name) = false := Bool.eq_false_iff.mpr hc
        simp only [findHelper?, List.find?, hF, findHelperIdx?, Bool.false_eq_true, ↓reduceIte] at hIdx ⊢
        obtain ⟨hf, hFind, hLe, hGet⟩ := (findHelperIdx_aux t name (off + 1)).2 idx hIdx
        have hSub : idx - off = (idx - (off + 1)) + 1 := by omega
        exact ⟨hf, hFind, Nat.le_of_succ_le hLe, by simpa [hSub] using hGet⟩
/-- The helper a statement calls. -/
private def stmtCallee? : Stmt → Option String
  | .call _ lbl _ | .callTagWord _ _ lbl _ => some lbl
  | _ => none
private def CallsIn (b : Block) (lbl : String) : Prop := ∃ s ∈ b.stmts.toList, stmtCallee? s = some lbl
private theorem callsIn_call {b : Block} {dst? lbl args} (h : Stmt.call dst? lbl args ∈ b.stmts.toList) :
    CallsIn b lbl := ⟨_, h, rfl⟩
private theorem callsIn_callTagWord {b : Block} {t w lbl args} (h : Stmt.callTagWord t w lbl args ∈ b.stmts.toList) :
    CallsIn b lbl := ⟨_, h, rfl⟩
private theorem checkStmtsCalls_callee {ranks : List (String × Nat)} {r : Nat} {b : Block} {lbl : String}
    (h : checkStmtsCalls ranks r b.stmts.toList = true) (hc : CallsIn b lbl) :
    ∃ r', lookupRank ranks lbl = some r' ∧ r' < r := by
  obtain ⟨s, hs, hl⟩ := hc
  unfold checkStmtsCalls at h
  have hS := List.all_eq_true.mp h s hs
  cases s with
  | call _ l _ | callTagWord _ _ l _ =>
    cases hl
    dsimp only at hS
    cases hLook : lookupRank ranks lbl with
    | none => rw [hLook] at hS; cases hS
    | some r' => rw [hLook, decide_eq_true_eq] at hS; exact ⟨r', rfl, hS⟩
  | _ => cases hl

private def nodeRank (fcert : FrameLayoutCert) (p : Program) : Nat → Option Nat
  | 0 => some fcert.entryRank
  | i + 1 => match p.helpers[i]? with | some hf => lookupRank fcert.helperRanks hf.labelPrefix | none => none
private theorem checkFrameLayout_node {fcert : FrameLayoutCert} {p : Program}
    (hLay : checkFrameLayout fcert p = true) {u : Nat} {f : Func} (hF : funcOfNode p u = some f) :
    ∃ r, nodeRank fcert p u = some r ∧ checkFuncLayout fcert r f = true := by
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hLay
  cases u with
  | zero =>
    cases hF
    exact ⟨fcert.entryRank, rfl, hLay.1.2⟩
  | succ i =>
    simp only [funcOfNode] at hF
    have hGet : p.helpers[i]? = some f := hF
    have hMem : f ∈ p.helpers.toList := by
      have hLt := array_lt_of_getElem? hGet
      rw [← Array.getElem_eq_iff.mpr hGet]
      exact Array.getElem_mem_toList hLt
    have hR := hLay.2 f hMem
    split at hR
    · rename_i r hr
      exact ⟨r, by simp [nodeRank, hGet, hr], hR⟩
    · cases hR
private theorem directCalleesNode_sound {p : Program} {u v : Nat} (hEdge : v ∈ directCalleesNode p u) :
    ∃ f b fnLabel idx hf, funcOfNode p u = some f ∧ b ∈ f.blocks.toList ∧ CallsIn b fnLabel ∧
      findHelperIdx? p.helpers.toList fnLabel = some idx ∧ v = idx + 1 ∧ p.helpers[idx]? = some hf ∧
      findHelper? p.helpers.toList fnLabel = some hf ∧ hf.labelPrefix = fnLabel := by
  cases hF : funcOfNode p u with
  | none => simp [directCalleesNode, hF] at hEdge
  | some f =>
    simp only [directCalleesNode, hF, directCalleesOfFunc, mem_dedupNat, List.mem_flatMap,
      List.mem_filterMap] at hEdge
    obtain ⟨b, hbMem, s, hsMem, hMap⟩ := hEdge
    have hC : ∃ fnLabel, stmtCallee? s = some fnLabel ∧
        (findHelperIdx? p.helpers.toList fnLabel).map (· + 1) = some v := by
      cases s with
      | call _ l _ | callTagWord _ _ l _ => exact ⟨l, rfl, hMap⟩
      | _ => simp at hMap
    obtain ⟨fnLabel, hL, hMap⟩ := hC
    cases hIdx : findHelperIdx? p.helpers.toList fnLabel with
    | none => simp [hIdx] at hMap
    | some idx =>
      simp only [hIdx, Option.map_some, Option.some.injEq] at hMap
      obtain ⟨hf, hFind, _, hGet⟩ := (findHelperIdx_aux p.helpers.toList fnLabel 0).2 idx hIdx
      have hLbl : hf.labelPrefix = fnLabel := findHelper?_lbl hFind
      exact ⟨f, b, fnLabel, idx, hf, rfl, hbMem, ⟨s, hsMem, hL⟩, hIdx, hMap.symm, by simpa using hGet, hFind, hLbl⟩
private theorem reachNodesAtDepth_rank {fcert : FrameLayoutCert} {p : Program}
    (hLay : checkFrameLayout fcert p = true) :
    ∀ {d u : Nat}, u ∈ reachNodesAtDepth p d →
      ∃ f r, funcOfNode p u = some f ∧ nodeRank fcert p u = some r ∧ r + d ≤ fcert.maxDepth
  | 0, u, hu => by
    simp only [reachNodesAtDepth, List.mem_singleton] at hu
    subst hu
    obtain ⟨r, hr, hChk⟩ := checkFrameLayout_node hLay (u := 0) rfl
    simp only [checkFuncLayout, Bool.and_eq_true, decide_eq_true_eq] at hChk
    exact ⟨p.entry, r, rfl, hr, by omega⟩
  | d + 1, v, hv => by
    simp only [reachNodesAtDepth, mem_dedupNat, List.mem_flatMap] at hv
    obtain ⟨u, hu, hEdge⟩ := hv
    obtain ⟨fu, ru, hFu, hRu, hBd⟩ := reachNodesAtDepth_rank hLay hu
    obtain ⟨fu', b, fnLabel, idx, hf, hFu', hbMem, hsMem, _, rfl, hGet, _, hLbl⟩ :=
      directCalleesNode_sound hEdge
    cases hFu.symm.trans hFu'
    obtain ⟨ru', hRu', hChkU⟩ := checkFrameLayout_node hLay hFu
    cases hRu.symm.trans hRu'
    simp only [checkFuncLayout, Bool.and_eq_true, List.all_eq_true] at hChkU
    obtain ⟨rv, hLook, hLt⟩ := checkStmtsCalls_callee (hChkU.2 b hbMem) hsMem
    have hRankV : nodeRank fcert p (idx + 1) = some rv := by
      dsimp only [nodeRank]
      rw [hGet]
      dsimp only
      rw [hLbl, hLook]
    exact ⟨hf, rv, hGet, hRankV, by omega⟩
private theorem call_edge_depth_le {fcert : FrameLayoutCert} {p : Program}
    (hLay : checkFrameLayout fcert p = true) {d u : Nat} {f b fnLabel hf}
    (hu : u ∈ reachNodesAtDepth p d) (hFu : funcOfNode p u = some f)
    (hb : b ∈ f.blocks.toList) (hs : CallsIn b fnLabel)
    (hFH : findHelper? p.helpers.toList fnLabel = some hf) :
    d + 1 ≤ fcert.maxDepth ∧
    ∃ idx, findHelperIdx? p.helpers.toList fnLabel = some idx ∧
      p.helpers[idx]? = some hf ∧ hf.labelPrefix = fnLabel ∧
      idx + 1 ∈ directCalleesNode p u ∧ idx + 1 ∈ reachNodesAtDepth p (d + 1) := by
  obtain ⟨f', ru, hFu', hRu, hBd⟩ := reachNodesAtDepth_rank hLay hu
  cases hFu.symm.trans hFu'
  obtain ⟨ru', hRu', hChkU⟩ := checkFrameLayout_node hLay hFu
  cases hRu.symm.trans hRu'
  simp only [checkFuncLayout, Bool.and_eq_true, List.all_eq_true] at hChkU
  obtain ⟨rv, hLook, hLt⟩ := checkStmtsCalls_callee (hChkU.2 b hb) hs
  obtain ⟨idx, hIdx, _, hGet⟩ := (findHelperIdx_aux p.helpers.toList fnLabel 0).1 hf hFH
  have hEdge : idx + 1 ∈ directCalleesNode p u := by
    obtain ⟨s, hsMem, hl⟩ := hs
    simp only [directCalleesNode, hFu, directCalleesOfFunc, mem_dedupNat, List.mem_flatMap,
      List.mem_filterMap]
    refine ⟨b, hb, s, hsMem, ?_⟩
    cases s with
    | call _ l _ | callTagWord _ _ l _ => cases hl; simp [hIdx]
    | _ => cases hl
  have hLbl : hf.labelPrefix = fnLabel := findHelper?_lbl hFH
  exact ⟨by omega, idx, hIdx, by simpa using hGet, hLbl, hEdge,
    by simp only [reachNodesAtDepth, mem_dedupNat, List.mem_flatMap]
       exact ⟨u, hu, hEdge⟩⟩
private theorem mem_callersOfNode {p : Program} {u caller : Nat} {f : Func}
    (hFu : funcOfNode p caller = some f) (hEdge : u ∈ directCalleesNode p caller) :
    caller ∈ callersOfNode p u := by
  simp only [callersOfNode, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨?_, hEdge⟩
  cases caller with
  | zero => omega
  | succ i => exact Nat.succ_lt_succ (array_lt_of_getElem? hFu)
private theorem ancestorsAtDist_succ_left {p : Program} {u v anc : Nat}
    (hCaller : u ∈ callersOfNode p v) :
    ∀ m, anc ∈ ancestorsAtDist p u m → anc ∈ ancestorsAtDist p v (m + 1)
  | 0, ha => by
    simp only [ancestorsAtDist, List.mem_singleton] at ha
    subst ha
    simpa [ancestorsAtDist, mem_dedupNat] using hCaller
  | m + 1, ha => by
    simp only [ancestorsAtDist, mem_dedupNat, List.mem_flatMap] at ha
    obtain ⟨w, hw, hwA⟩ := ha
    rw [ancestorsAtDist, mem_dedupNat, List.mem_flatMap]
    exact ⟨w, ancestorsAtDist_succ_left hCaller m hw, hwA⟩
private theorem checkSpillProgWith_floor {acc maxDepth initStackSp cert p}
    (h : checkSpillProgWith acc maxDepth initStackSp cert p = true) : cert.allocLo.isSome = p.allocates := by
  simp only [checkSpillProgWith, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1
private theorem checkSpillProgWith_allocFacts {acc maxDepth initStackSp cert p}
    (h : checkSpillProgWith acc maxDepth initStackSp cert p = true) :
    AllocFacts p cert.need maxDepth cert.frameLo cert.allocLo := by
  intro l eq
  simp only [checkSpillProgWith, Bool.and_eq_true] at h
  have floor := h.1.1.1.1.1.1.1.2
  rw [eq, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at floor
  exact ⟨floor.2, floor.1.1, floor.1.2.1⟩
/-- With a floor, the frames of every depth end below it. -/
private theorem frameTop_le_floorTop (maxDepth : Nat) : AllocBound.frameTop maxDepth ≤ AllocBound.floorTop maxDepth :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_max_left _ _) _)) _
private theorem checkSpillProgWith_framesTop {acc maxDepth initStackSp cert p lo}
    (h : checkSpillProgWith acc maxDepth initStackSp cert p = true) (eq : cert.allocLo = some lo) :
    initStackSp + 4096 * maxDepth ≤ (AllocBound.frameTop maxDepth : Int) := by
  simp only [checkSpillProgWith, Bool.and_eq_true] at h
  have floor := h.1.1.1.1.1.1.1.2
  rw [eq, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at floor
  exact floor.1.2.2
private theorem checkSpillProgWith_frames {acc maxDepth initStackSp cert p lo}
    (h : checkSpillProgWith acc maxDepth initStackSp cert p = true) (eq : cert.allocLo = some lo) :
    initStackSp + 4096 * maxDepth ≤ 0x200001000 + lo := by
  have frames := checkSpillProgWith_framesTop h eq
  simp only [checkSpillProgWith, Bool.and_eq_true] at h
  have floor := h.1.1.1.1.1.1.1.2
  rw [eq, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at floor
  have := frameTop_le_floorTop maxDepth
  have := floor.1.1
  omega
/-- Where the floor is: above every frame and the certificate's `frameLo`, below the cell. -/
private theorem checkSpillProgWith_floorAt {acc maxDepth initStackSp cert p lo}
    (h : checkSpillProgWith acc maxDepth initStackSp cert p = true) (eq : cert.allocLo = some lo) :
    0 ≤ lo ∧ cert.frameLo ≤ 0x200001000 + lo ∧ 0x200001000 + lo ≤ 0x20003FFF8 ∧
      initStackSp + 4096 * maxDepth ≤ 0x200001000 + lo := by
  have facts := checkSpillProgWith_allocFacts h lo eq
  have top := (AllocBound.verify_parts (facts.1)).1
  have unfolded : AllocBound.floorTop maxDepth = 0x200000000 + 4096 * (max maxDepth 32 + 1) := rfl
  exact ⟨by omega, facts.2.2, by omega, checkSpillProgWith_frames h eq⟩
private theorem checkSpillProgWith_floorRange {acc maxDepth initStackSp cert p}
    (h : checkSpillProgWith acc maxDepth initStackSp cert p = true) :
    ∀ lo, cert.allocLo = some lo → 0 ≤ lo ∧ lo ≤ 0x3EFF8 := by
  intro lo eq
  have at_ := checkSpillProgWith_floorAt h eq
  exact ⟨at_.1, by omega⟩
/-- An access `regionAccess` accepts is in no frame: it is apart from any set of addresses below the floor that, for
a load, are also in the stack. -/
private theorem regionAccess_apart {allocLo : Option Int} {sp spLo spHi frameLo : Int} {env : SpillEnv} {s : Stmt}
    {ir : IRState} {walk? : Option SpillWalkSpec} {clean : Bool} {k? : Option Nat}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hPre : SpillEnvModels sp frameLo env ir walk? clean k?)
    (h : regionAccess allocLo spLo spHi env s = true) :
    ∃ lo, allocLo = some lo ∧ ∀ (S : UInt64 → Prop), lo ≤ 0x3EFF8 →
      (∀ a, S a → (a.toNat : Int) < 0x200001000 + lo ∧ (stmtIsStore s = true ∨ 0x200000000 ≤ a.toNat)) →
      0 ≤ lo → stmtMemDisjointFromSpills S ir s := by
  cases eq : allocLo with
  | none => rw [eq] at h; cases h
  | some lo =>
    rw [eq] at h
    refine ⟨lo, rfl, fun S top hS low => ?_⟩
    have models : ∀ (b : VReg) (o : Int16) (v : SpillVal),
        spillShiftAddrRange spLo spHi (env.get b) o = v →
        (∀ f r, v = .noFrame f r → v.Models sp frameLo (ir.vregs b + signExt16 o)) ∧
        (∀ bl bh l h, v = .regionPtr bl bh l h → v.Models sp frameLo (ir.vregs b + signExt16 o)) := by
      intro b o v e
      cases walk? with
      | none =>
        have m := e ▸ spillShiftAddrRange_sound sp spLo spHi frameLo _ _ o hLo hHi (hPre.2 b)
        exact ⟨fun _ _ _ => m, fun _ _ _ _ _ => m⟩
      | some ws =>
        obtain ⟨_, _, _, i, _, _, hRegs⟩ := hPre
        have m := e ▸ spillShiftAddrRange_sound_walk ws i sp spLo spHi frameLo _ _ o hLo hHi (hRegs b)
        exact ⟨fun _ _ e' => by subst e'; exact m, fun _ _ _ _ e' => by subst e'; exact m⟩
    have region : ∀ (b : VReg) (o : Int16) (sz : MemSize) (bl bh l h' : Int),
        spillShiftAddrRange spLo spHi (env.get b) o = .regionPtr bl bh l h' →
        (decide (lo ≤ bl ∧ bh ≤ 0x3EFF8) && spillWritable (.regionPtr bl bh l h') (rodataStride sz)) = true →
        ∀ k < memSizeNat sz, ¬ S (ir.vregs b + signExt16 o + UInt64.ofNat k) := by
      intro b o sz bl bh l h' e ok k hk hIn
      have stride : rodataStride sz = memSizeNat sz := by cases sz <;> rfl
      have m := (models b o _ e).2 _ _ _ _ rfl
      simp only [spillWritable, spillAddr, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [SpillVal.Models, spillAddr] at m
      generalize ir.vregs b + signExt16 o = w at m hIn
      have at_ : (w + UInt64.ofNat k).toNat = w.toNat + k := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have := (hS _ hIn).1
      omega
    have none' : ∀ (b : VReg) (o : Int16) (sz : MemSize) (f : Int) (r : Nat),
        spillShiftAddrRange spLo spHi (env.get b) o = .noFrame f r →
        decide (rodataStride sz ≤ r ∧ lo ≤ f) = true → stmtIsStore s = false →
        ∀ k < memSizeNat sz, ¬ S (ir.vregs b + signExt16 o + UInt64.ofNat k) := by
      intro b o sz f r e ok load k hk hIn
      have stride : rodataStride sz = memSizeNat sz := by cases sz <;> rfl
      rw [decide_eq_true_eq] at ok
      have m := (models b o _ e).1 _ _ rfl
      simp only [SpillVal.Models, spillAddr] at m
      generalize ir.vregs b + signExt16 o = w at m hIn
      have mk := m k (by omega)
      have at_ : (w + UInt64.ofNat k).toNat = (w.toNat + k) % 2 ^ 64 := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod]
      have := hS _ hIn
      rw [load, at_] at this
      simp only [Bool.false_eq_true, false_or] at this
      omega
    cases s with
    | load sz _ b o =>
      simp only [regionAccess] at h
      split at h
      · exact none' b o sz _ _ ‹_› h rfl
      · exact region b o sz _ _ _ _ ‹_› h
      · cases h
    | store sz b o _ | storeImm sz b o _ =>
      simp only [regionAccess] at h
      split at h
      · exact region b o sz _ _ _ _ ‹_› h
      · cases h
    | _ => cases h
/-- The frames of every call end below `floorTop`: a pointer into an `alloc` buffer is in no frame. -/
private theorem checkSpillProgWith_depth {acc maxDepth initStackSp cert p}
    (h : checkSpillProgWith acc maxDepth initStackSp cert p = true) :
    initStackSp + 4096 * maxDepth ≤ framesEnd := by
  simp only [checkSpillProgWith, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.2.2

private theorem checkSpillProgWith_parts {acc maxDepth initStackSp cert p}
    (h : checkSpillProgWith acc maxDepth initStackSp cert p = true) :
    cert.frameLo ≤ 0x300000000 ∧ cert.entry.summary.calleeInit = [] ∧
    (∀ kv ∈ cert.entry.summary.calleeEntry.entries, kv.2.isCallerBox = false) ∧
    ((∀ sl ∈ cert.entry.summary.calleeEntry.stackSlots, sl.2.isCallerBox = false) ∧
     (∀ bs ∈ cert.entry.summary.calleeEntry.boxSlots, bs.2.2.isCallerBox = false)) ∧
    checkSpillFuncWith acc cert 0
      (nodeSpBounds initStackSp (depthsOfNode p maxDepth 0)).1
      (nodeSpBounds initStackSp (depthsOfNode p maxDepth 0)).2 cert.entry p.entry = true ∧
    ∀ i hf, p.helpers[i]? = some hf → ¬ (depthsOfNode p maxDepth (i + 1)).isEmpty →
      ∃ hfc, lookupKey cert.helpers hf.labelPrefix = some hfc ∧
        checkSpillFuncWith acc cert (i + 1)
          (nodeSpBounds initStackSp (depthsOfNode p maxDepth (i + 1))).1
          (nodeSpBounds initStackSp (depthsOfNode p maxDepth (i + 1))).2 hfc hf = true := by
  simp only [checkSpillProgWith, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1.1.1.1.2.1, List.isEmpty_iff.mp h.1.1.1.1.1.2, h.1.1.1.1.2, ⟨h.1.1.1.2, h.1.1.2⟩, h.1.2,
    fun i hf hGet hNe => ?_⟩
  have hLt := array_lt_of_getElem? hGet
  have hI := h.2 i hLt
  rw [hGet] at hI
  have hEmp : (depthsOfNode p maxDepth (i + 1)).isEmpty = false := by
    cases hb : (depthsOfNode p maxDepth (i + 1)).isEmpty
    · rfl
    · exact absurd hb hNe
  simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hI
  cases hLook : lookupKey cert.helpers hf.labelPrefix with
  | none =>
    rw [hLook] at hI
    cases hI
  | some hfc =>
    rw [hLook] at hI
    exact ⟨hfc, rfl, hI⟩
private theorem checkSpillProgWith_at {acc maxDepth initStackSp cert p u d f fcert'}
    (hProg : checkSpillProgWith acc maxDepth initStackSp cert p = true)
    (hd : d ≤ maxDepth) (hu : u ∈ reachNodesAtDepth p d) (hFu : funcOfNode p u = some f)
    (hHas : u = 0 ∧ fcert' = cert.entry ∨
      ∃ i, u = i + 1 ∧ p.helpers[i]? = some f ∧ lookupKey cert.helpers f.labelPrefix = some fcert') :
    checkSpillFuncWith acc cert u
      (nodeSpBounds initStackSp (depthsOfNode p maxDepth u)).1
      (nodeSpBounds initStackSp (depthsOfNode p maxDepth u)).2 fcert' f = true := by
  rcases hHas with ⟨rfl, rfl⟩ | ⟨i, rfl, hGet, hLook⟩
  · cases hFu
    exact (checkSpillProgWith_parts hProg).2.2.2.2.1
  · have hNe : ¬ (depthsOfNode p maxDepth (i + 1)).isEmpty := fun hEmp => by
      have hM := depthsOfNode_mem hd hu
      rw [List.isEmpty_iff.mp hEmp] at hM
      cases hM
    obtain ⟨_, hLook', hFunc⟩ := (checkSpillProgWith_parts hProg).2.2.2.2.2 i f hGet hNe
    cases hLook.symm.trans hLook'
    exact hFunc
private theorem checkSpillFuncWith_parts {acc cert u spLo spHi fc f}
    (h : checkSpillFuncWith acc cert u spLo spHi fc f = true) :
    fc.summary.calleeParams = f.params ∧
    writtenLe fc.summary.calleeInit (blockWritten fc 0) = true ∧
    (∃ e0, lookupKey fc.blocks 0 = some e0 ∧ fc.summary.calleeEntry.le e0 = true) ∧
    (∀ b ∈ f.blocks.toList, checkSpillBlockWith acc cert u spLo spHi
      (computeWalkCleanBlocks acc cert u spLo spHi fc f) fc f b = true) ∧
    (∀ iv ∈ fc.summary.calleeWrites ++ fc.calleeWritesEq0 ++ fc.calleeWritesNe0, iv.2 ≤ -4096) ∧
    (!cert.useAccWalk || !(u == 0 || fc.summary.entryClean) ||
      0 ∈ computeWalkCleanBlocks acc cert u spLo spHi fc f) = true ∧
    (!cert.useAccWalk || !fc.summary.preservesAccClean ||
      (u != 0 && (fc.summary.entryClean || funcPreservesClean acc cert u spLo spHi fc f))) = true ∧
    (!cert.useAccWalk || fc.nonDupParamsEq0.isEmpty ||
      (listNodup f.params.toList &&
        fc.nonDupParamsEq0.all fun i => match f.params[i]? with
          | some p => funcPreservesVReg f p
          | none => false)) = true ∧
    boxWritesValid f fc = true := by
  simp only [checkSpillFuncWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have h0 := h.1.2
  split at h0
  all_goals try contradiction
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, ⟨_, ‹_›, h0⟩, h.2, h.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩
private theorem checkSpillBlockWith_at {acc cert u spLo spHi fc f bid b entryEnv}
    (hFunc : checkSpillFuncWith acc cert u spLo spHi fc f = true)
    (hFind : findBlock? f.blocks.toList bid = some b) (hEnv : lookupKey fc.blocks bid = some entryEnv) :
    let cleanSet := computeWalkCleanBlocks acc cert u spLo spHi fc f
    let initClean := !cert.useAccWalk || bid ∈ cleanSet
    True ∧
    ∃ exitSt, runSpillStmtsWith acc cert u spLo spHi f.stackAllocBytes
        (entryEnv, blockWritten fc bid, initClean) b.stmts.toList = some exitSt ∧
      checkSpillTerm cleanSet fc f.blocks exitSt b.term cert.useAccWalk
        (!fc.summary.fixesWalkIdx) (lastCallCondWrites cert spLo spHi exitSt.1 b.stmts.toList)
        (lastCallCondNonDup cert b.stmts.toList) (lastCallCondWord cert b.stmts.toList) = true ∧
      checkSpillBoxTerm fc exitSt.1
        (boxWrittenAfterStmts f.params fc.summary.calleeEntry (funcPreservesVReg f)
          (blockBoxWritten fc bid) b.stmts.toList) b.term = true := by
  unfold findBlock? at hFind
  have hBlk := (checkSpillFuncWith_parts hFunc).2.2.2.1 b (List.mem_of_find?_eq_some hFind)
  have hBeq := beq_iff_eq.mp (List.find?_some (p := fun (blk : Block) => blk.id == bid) hFind)
  simp only [checkSpillBlockWith, hBeq, hEnv] at hBlk
  split at hBlk
  · cases hBlk
  · simp only [Bool.and_eq_true] at hBlk
    exact ⟨trivial, _, ‹_›, hBlk.1, hBlk.2⟩
private theorem spillEnvModels_syscall {sp frameLo : Int} {env : SpillEnv} {ir : IRState}
    {dst? : Option VReg} {rv : UInt64} {mem' : UInt64 → UInt8} (hMod : SpillEnvModels sp frameLo env ir) :
    SpillEnvModels sp frameLo
      (Option.casesOn (motive := fun _ => SpillEnv) dst? env (fun d => env.set d .unknown))
      (retState ir dst? rv mem') := by
  cases dst? with
  | none => exact hMod
  | some d =>
    refine ⟨hMod.1, fun r => ?_⟩
    by_cases hrd : r = d
    · subst hrd
      simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, SpillVal.Models, spillAddr]
    · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
        Bool.false_eq_true, ↓reduceIte, retState, IRState.setVReg_ne _ d r rv hrd]
      exact hMod.2 r
private theorem spillEnvModels_syscall_walk {sp spLo spHi frameLo : Int} {env : SpillEnv} {ir : IRState}
    {dst? : Option VReg} {sym : String} {args : Array VReg} {rv : UInt64}
    {mem' : UInt64 → UInt8} {md env' : CompileProofs.SvmMeta}
    {walk? : Option SpillWalkSpec} {useWalk accClean : Bool} {k? : Option Nat}
    (hWalk : walk?.isSome = useWalk) (hHi : sp ≤ spHi)
    (hMod : SpillEnvModels sp frameLo env ir walk? accClean k?)
    (hSys : CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem md = some (rv, mem', env')) :
    SpillEnvModels sp frameLo (syscallPostEnv useWalk env dst?) (retState ir dst? rv mem') walk?
      (if useWalk then spillStmtClean spLo spHi env (.syscall dst? sym args) accClean else accClean) k? := by
  dsimp only [syscallPostEnv]
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    cases dst?
    all_goals exact spillEnvModels_syscall hMod
  | some ws =>
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    have hSp : (retState ir dst? rv mem').stackPtr = ir.stackPtr := (retState_fields ir dst? rv mem').1
    have hMemRet : (retState ir dst? rv mem').mem = mem' := (retState_fields ir dst? rv mem').2.2.2
    have hRegsEq : ∀ r, dst? ≠ some r → (retState ir dst? rv mem').vregs r = ir.vregs r := fun r hNe => by
      cases dst? with
      | none => rfl
      | some d => exact IRState.setVReg_ne _ d r rv fun h => hNe (congrArg some h.symm)
    have hScrub := spillEnvModels_scrubWalk sp frameLo env ir (retState ir dst? rv mem')
      dst? (some ws) accClean k? hSp hRegsEq hMod
    obtain ⟨hSp', _, hEx', k', hKEq', hk', hRegs'⟩ := hScrub
    obtain ⟨_, hMem0, _, k0, _, _, hRegs0⟩ := hMod
    refine ⟨hSp', ?_, hEx', k', hKEq', hk', hRegs'⟩
    intro hCl a ha
    simp only [↓reduceIte, spillStmtClean, Bool.and_eq_true] at hCl
    rw [hMemRet, solanaSyscallSem_preserves_accMem hHi hRegs0 hCl.2 hSys a ha.ge_accLo]
    exact hMem0 hCl.1 a ha
private theorem checkSpillCallSummary_shift (callerSp : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary) (w : List (Int × Int))
    (useWalk : Bool := false) (boxCtx? : Option BoxCallCtx := none) :
    checkSpillCallSummary callerSp (callerSp + 4096) callerEnv postEnv dst? args summary w useWalk boxCtx? =
      checkSpillCallSummary 0 4096 callerEnv postEnv dst? args summary w useWalk boxCtx? := by
  simp only [checkSpillCallSummary, show callerSp + 4096 - callerSp = 4096 from by omega,
    show callerSp - (callerSp + 4096) = -4096 from by omega]
  rfl
/-- A `callTagWord` is checked as a call into `t`, then `w` gets what the callee says of its word. -/
private theorem stepSpillStmtWith_callTagWord_inv {acc cert u spLo spHi sa st t w fnLabel args postSt}
    (hStep : stepSpillStmtWith acc cert u spLo spHi sa st (.callTagWord t w fnLabel args) = some postSt) :
    ∃ mid hfc, stepSpillStmtWith acc cert u spLo spHi sa st (.call (some t) fnLabel args) = some mid ∧
      lookupKey cert.helpers fnLabel = some hfc ∧
      postSt = (mid.1.set w (callSiteWordVal cert.useAccWalk hfc.summary.calleeRetWord 4096), mid.2.1, mid.2.2) := by
  simp only [stepSpillStmtWith] at hStep ⊢
  obtain ⟨mid, hMid, hRest⟩ := Option.bind_eq_some_iff.mp hStep
  obtain ⟨hfc, hLook, rfl⟩ := Option.map_eq_some_iff.mp hRest
  exact ⟨mid, hfc, hMid, hLook, rfl⟩

/-- Not yet accepted: the cell is not one of the private addresses of this analysis (lean-svm#173). -/
private theorem allocRoom_none {frameLo lo s mem} (h : lo = none) : AllocRoom frameLo lo s mem := by
  intro _ _ _ _ h'
  cases h.symm.trans h'
private theorem stepSpillStmtWith_alloc (acc cert u spLo spHi stackAllocBytes st d size)
    (hNone : cert.allocLo = none) :
    stepSpillStmtWith acc cert u spLo spHi stackAllocBytes st (.alloc d size) = none := by
  simp [stepSpillStmtWith, checkSpillStmtOwn, checkSpillStmtRange, hNone, spillAllocVal]

private theorem stepSpillStmtWith_plain_check {acc cert u spLo spHi stackAllocBytes st s st'}
    (hNS : ∀ d sym a, s ≠ .syscall d sym a) (hNC : ∀ d l a, s ≠ .call d l a)
    (hNT : ∀ t w l a, s ≠ .callTagWord t w l a)
    (hStep : stepSpillStmtWith acc cert u spLo spHi stackAllocBytes st s = some st') :
    checkSpillStmtRange spLo spHi cert.frameLo stackAllocBytes st.1 st'.1 s cert.useAccWalk st.2.2
      cert.allocLo = true ∧
    acc.acc u spLo spHi stackAllocBytes st.1 st.2.1 s = true ∧
    st'.2.1 = writtenAfterStmt spLo spHi cert.frameLo stackAllocBytes st.1 st.2.1 s ∧
    st'.2.2 = spillStmtClean spLo spHi st.1 s st.2.2 := by
  cases s
  all_goals try exact absurd rfl (hNS _ _ _)
  all_goals try exact absurd rfl (hNC _ _ _)
  all_goals try exact absurd rfl (hNT _ _ _ _)
  all_goals simp only [stepSpillStmtWith] at hStep
  all_goals split at hStep
  all_goals try contradiction
  all_goals cases hStep
  all_goals
    have ok := ‹_›
    simp only [checkSpillStmtOwn_eq, Bool.and_eq_true] at ok
    exact ⟨ok.1.1, ok.2, rfl, rfl⟩
private theorem stepSpillStmtWith_syscall_keeps {acc cert u spLo spHi stackAllocBytes st d sym a st'}
    (hStep : stepSpillStmtWith acc cert u spLo spHi stackAllocBytes st (.syscall d sym a) = some st')
    (other : isMemSym sym = false) (some : cert.allocLo.isSome = true) : syscallKeepsCell spHi st.1 sym a = true := by
  simp only [stepSpillStmtWith, other, cond_false] at hStep
  split at hStep
  · rename_i ok
    rw [Bool.or_eq_true] at ok
    rcases ok with no | ok
    · rw [Option.isNone_iff_eq_none] at no
      rw [no] at some
      cases some
    · exact (Bool.and_eq_true _ _ |>.mp ok).1
  · cases hStep
private theorem stepSpillStmtWith_syscall_host {acc cert u spLo spHi stackAllocBytes st d sym a st' n}
    (hStep : stepSpillStmtWith acc cert u spLo spHi stackAllocBytes st (.syscall d sym a) = some st')
    (other : isMemSym sym = false) (some : cert.allocLo.isSome = true) (len : sysvarSlotBytes? sym = .some n) :
    acc.host u spLo spHi st.2.1 ((a[0]?.map st.1.get).getD .unknown) n = true := by
  simp only [stepSpillStmtWith, other, cond_false] at hStep
  split at hStep
  · rename_i ok
    rw [Bool.or_eq_true] at ok
    rcases ok with no | ok
    · rw [Option.isNone_iff_eq_none] at no
      rw [no] at some
      cases some
    · have := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).2).1
      rwa [len] at this
  · cases hStep
private theorem stepSpillStmtWith_syscall_invoke {acc cert u spLo spHi stackAllocBytes st d a st'}
    (hStep : stepSpillStmtWith acc cert u spLo spHi stackAllocBytes st (.syscall d "sol_invoke_signed_c" a) = some st')
    (some : cert.allocLo.isSome = true) : invokeArgsOk cert.allocLo st.1 a = true := by
  simp only [stepSpillStmtWith, show isMemSym "sol_invoke_signed_c" = false by decide, cond_false] at hStep
  split at hStep
  · rename_i ok
    rw [Bool.or_eq_true] at ok
    rcases ok with no | ok
    · rw [Option.isNone_iff_eq_none] at no
      rw [no] at some
      cases some
    · have := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).2).2
      simpa using this
  · cases hStep
private theorem not_mem_of_slot {sym : String} {n : Nat} (len : sysvarSlotBytes? sym = some n) :
    isMemSym sym = false := by
  cases h : isMemSym sym with
  | false => rfl
  | true =>
    simp only [isMemSym, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl
    all_goals cases len
private theorem stepSpillStmtWith_syscall_mem {acc cert u spLo spHi stackAllocBytes st d sym a st'}
    (hStep : stepSpillStmtWith acc cert u spLo spHi stackAllocBytes st (.syscall d sym a) = some st')
    (isMem : isMemSym sym = true) (clear : cert.allocLo.isSome = true ∨ stackAllocBytes = 0) :
    memArgsOk cert.allocLo st.1 sym a = true := by
  simp only [stepSpillStmtWith, isMem, cond_true] at hStep
  split at hStep
  · rename_i ok
    rw [Bool.or_eq_true] at ok
    refine ok.resolve_right fun local_ => ?_
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at local_
    rcases clear with alloc | empty
    · rw [local_.1] at alloc
      cases alloc
    · simp [empty] at local_
  · cases hStep
private theorem regs_of_env {sp frameLo : Int} {env : SpillEnv} {ir : IRState} {walk? : Option SpillWalkSpec}
    {clean : Bool} {k? : Option Nat} (hPre : SpillEnvModels sp frameLo env ir walk? clean k?) (r : VReg) :
    (env.get r).Models sp frameLo (ir.vregs r) ∨ Opaque (env.get r) (ir.vregs r) := by
  cases walk? with
  | none => exact Or.inl (hPre.2 r)
  | some ws =>
    obtain ⟨_, _, _, _, _, _, hRegs⟩ := hPre
    exact walk_models_or_opaque (hRegs r)
/-- The spans of a memory call of an accepted program. -/
private theorem step_mem_apart {acc cert u sp spLo spHi sa st d sym args st'} {ir : IRState}
    {walk? : Option SpillWalkSpec} {clean : Bool} {k? : Option Nat}
    (hPre : SpillEnvModels sp cert.frameLo st.1 ir walk? clean k?)
    (hStep : stepSpillStmtWith acc cert u spLo spHi sa st (.syscall d sym args) = some st')
    (isMem : isMemSym sym = true) (clear : cert.allocLo.isSome = true ∨ sa = 0) :
    MemApart (Reserved cert.allocLo) sym (evalCallArgs ir args) := by
  have ok := stepSpillStmtWith_syscall_mem hStep isMem clear
  cases walk? with
  | none => exact memArgsOk_apart (walk? := none) (k := 0) hPre.2 ok
  | some ws =>
    obtain ⟨_, _, _, k, _, _, hRegs⟩ := hPre
    exact memArgsOk_apart (walk? := some ws) (k := k) hRegs ok
/-- A host call of an accepted program with `alloc` leaves the stack cell alone, on any memory. -/
private theorem syscall_keeps_of_env {acc cert u sp spLo spHi sa st d sym args st'} {ir : IRState} {rv : UInt64}
    {mem mem' : UInt64 → UInt8} {md env' : Host} {walk? : Option SpillWalkSpec} {clean : Bool} {k? : Option Nat}
    (hHi : sp ≤ spHi) (hPre : SpillEnvModels sp cert.frameLo st.1 ir walk? clean k?)
    (hStep : stepSpillStmtWith acc cert u spLo spHi sa st (.syscall d sym args) = some st')
    (alloc : cert.allocLo.isSome = true)
    (hSys : CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) mem md = some (rv, mem', env')) :
    SameCell mem mem' := by
  intro a ha ha'
  cases isMem : isMemSym sym with
  | true =>
    have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
    exact memCall_keeps (step_mem_apart hPre hStep isMem (Or.inl alloc)) hSys a ⟨by omega, fun _ _ => Or.inr ha⟩
  | false =>
    have regs := regs_of_env hPre
    exact solanaSyscallSem_keeps_cell (ir := { ir with mem := mem }) (frameLo := cert.frameLo) hHi
      (fun r => regs r) (stepSpillStmtWith_syscall_keeps hStep isMem alloc) hSys a ha ha'
private theorem or_right {a b : Bool} (h : (a || b) = true) (no : ¬ a = true) : b = true := by
  rw [Bool.or_eq_true] at h
  exact h.resolve_left no
/-- The bytes of the cell. -/
private abbrev CellByte (a : UInt64) : Prop := stackCell.toNat ≤ a.toNat ∧ a.toNat < stackCell.toNat + 8
/-- The loads and stores of an accepted statement are not on the cell. -/
private theorem stmtKeepsCell_apart {sp spLo spHi frameLo : Int} {sa : Nat} {env : SpillEnv} {s : Stmt}
    {ir : IRState} {walk? : Option SpillWalkSpec} {clean : Bool} {k? : Option Nat}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hPre : SpillEnvModels sp frameLo env ir walk? clean k?)
    (hOk : stmtKeepsCell spLo spHi frameLo sa env s = true) (hna : s.isAlloc = false)
    (hro : ∀ sz d idx o n, s ≠ .rodataLoad sz d idx o n) : stmtMemDisjointFromSpills CellByte ir s := by
  have hSp := hPre.1
  have ptr : ∀ (b : VReg) (o : Int16) (sz : MemSize),
      missesCell spHi (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz) = true →
      ∀ k < memSizeNat sz, ¬ CellByte (ir.vregs b + signExt16 o + UInt64.ofNat k) := by
    intro b o sz ok k hk ⟨ha, ha'⟩
    cases walk? with
    | none =>
      exact stmtKeepsCell_ptr hHi (spillShiftAddrRange_sound sp spLo spHi frameLo _ _ o hLo hHi (hPre.2 b)) ok
        ha ha' k hk rfl
    | some ws =>
      obtain ⟨_, _, _, i, _, _, hRegs⟩ := hPre
      exact stmtKeepsCell_ptr_walk hHi
        (spillShiftAddrRange_sound_walk ws i sp spLo spHi frameLo _ _ o hLo hHi (hRegs b)) ok ha ha' k hk rfl
  have slot : ∀ (o : Int16) (sz : MemSize),
      cellSpan spHi (spillFrameSlotRange spLo spHi frameLo sa o) (rodataStride sz) = true →
      ∀ k < memSizeNat sz, ¬ CellByte (ir.stackPtr + signExt16 o + UInt64.ofNat k) := by
    intro o sz ok k hk ⟨ha, ha'⟩
    have stride : rodataStride sz = memSizeNat sz := by cases sz <;> rfl
    exact Away.ne (n := memSizeNat sz)
      (stride ▸ cellSpan_away hHi (spillFrameSlotRange_sound sp spLo spHi frameLo sa o ir hLo hHi hSp) ok ha ha')
      hk rfl
  cases s with
  | load sz _ b o | store sz b o _ | storeImm sz b o _ => exact ptr b o sz hOk
  | loadStack sz _ o | storeStack sz o _ | storeStackImm sz o _ => exact slot o sz hOk
  | rodataLoad sz d idx o n => exact absurd rfl (hro sz d idx o n)
  | alloc _ _ => cases hna
  | _ => trivial
private theorem stmtKeepsCell_of_env {sp spLo spHi frameLo : Int} {sa : Nat} {env : SpillEnv} {s : Stmt}
    {ir ir1 : IRState} {walk? : Option SpillWalkSpec} {clean : Bool} {k? : Option Nat}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hPre : SpillEnvModels sp frameLo env ir walk? clean k?)
    (hOk : stmtKeepsCell spLo spHi frameLo sa env s = true) (hna : s.isAlloc = false)
    (he : evalIRStmt s ir = some ir1) : SameCell ir.mem ir1.mem := by
  intro a ha ha'
  have apart : (∀ sz d idx o n, s ≠ .rodataLoad sz d idx o n) → stmtMemDisjointFromSpills CellByte ir s :=
    stmtKeepsCell_apart hLo hHi hPre hOk hna
  refine evalIRStmt_keeps_cell hna he ?_ ?_ ?_ ?_
  all_goals
    intro sz
    intros
    rename_i e k hk
    intro eq
    subst e
    exact apart (fun _ _ _ _ _ h => by cases h) k hk (eq ▸ ⟨ha, ha'⟩)
/-- Both sets apart, so their union is. -/
private theorem stmtMemDisjoint_union {S T : UInt64 → Prop} {ir : IRState} {s : Stmt}
    (hS : stmtMemDisjointFromSpills S ir s) (hT : stmtMemDisjointFromSpills T ir s) :
    stmtMemDisjointFromSpills (fun a => S a ∨ T a) ir s := by
  cases s
  all_goals first
    | trivial
    | exact fun k hk h => h.elim (hS k hk) (hT k hk)
    | exact ⟨fun k hk h => h.elim (hS.1 k hk) (hT.1 k hk), hS.2⟩
/-- `stmtAccessSafe` from the spills and the dirty bytes, the cell and, for a `.rodata` load, its address. -/
private theorem stmtAccessSafe_of_keeps {p : Program} {A D : UInt64 → Prop} {sp spLo spHi frameLo : Int}
    {sa : Nat} {env : SpillEnv} {s : Stmt} {ir : IRState} {walk? : Option SpillWalkSpec} {clean : Bool}
    {k? : Option Nat}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hPre : SpillEnvModels sp frameLo env ir walk? clean k?)
    (hOk : p.allocates = true → stmtKeepsCell spLo spHi frameLo sa env s = true)
    (h : stmtMemDisjointFromSpills (if stmtIsStore s then A else D) ir s)
    (hro : ∀ sz d idx o n, s = .rodataLoad sz d idx o n → ∀ k < memSizeNat sz,
      (rodataAddr ir.rodataBase sz o (ir.vregs idx) + UInt64.ofNat k).toNat < stackCell.toNat) :
    stmtAccessSafe (cellOf p) A D ir s := by
  by_cases hna : s.isAlloc = false
  · have cell : stmtMemDisjointFromSpills (cellOf p) ir s := by
      by_cases ro : ∃ sz d idx o n, s = .rodataLoad sz d idx o n
      · obtain ⟨sz, d, idx, o, n, eq⟩ := ro
        have below := hro sz d idx o n eq
        subst eq
        exact ⟨fun k hk c => absurd (below k hk) (Nat.not_lt.mpr c.2.1), h.2⟩
      have apart : p.allocates = true → stmtMemDisjointFromSpills CellByte ir s := fun al =>
        stmtKeepsCell_apart hLo hHi hPre (hOk al) hna
          fun sz d idx o n eq => ro ⟨sz, d, idx, o, n, eq⟩
      cases s
      case rodataLoad sz d idx o n => exact absurd ⟨sz, d, idx, o, n, rfl⟩ ro
      case alloc => cases hna
      all_goals first
        | trivial
        | exact fun k hk c => apart c.1 k hk c.2
    have both := stmtMemDisjoint_union h cell
    cases s
    case alloc => cases hna
    all_goals exact both
  · cases s
    all_goals first
      | exact absurd rfl hna
      | exact h
/-- An accepted statement that is no call keeps the cell, if there is one. -/
private theorem stepSpillStmtWith_keeps {acc cert u spLo spHi sa preSt midSt s}
    (hStep : stepSpillStmtWith acc cert u spLo spHi sa preSt s = some midSt)
    (some : cert.allocLo.isSome = true) : stmtKeepsCell spLo spHi cert.frameLo sa preSt.1 s = true := by
  have no : cert.allocLo.isNone = false := by
    cases h : cert.allocLo
    · rw [h] at some
      cases some
    · rfl
  cases s
  case syscall => rfl
  case call => rfl
  case callTagWord => rfl
  all_goals simp only [stepSpillStmtWith] at hStep
  all_goals split at hStep
  all_goals try contradiction
  all_goals cases hStep
  all_goals
    have ok := ‹_›
    rw [no, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at ok
    exact ok.1.2
/-- An accepted `alloc` has a floor, and the dirty bytes are below it, so not on the cell. -/
private theorem alloc_apart {acc maxDepth initStackSp cert p u spLo spHi sa preSt midSt d size}
    {acc' : SpillCheckOps} {D : UInt64 → Prop} {ir : IRState}
    (hProg : checkSpillProgWith acc maxDepth initStackSp cert p = true)
    (hStep : stepSpillStmtWith acc' cert u spLo spHi sa preSt (.alloc d size) = some midSt)
    (hD : ∀ lo, cert.allocLo = some lo → ∀ a, D a → (a.toNat : Int) < 0x200001000 + lo) :
    stmtMemDisjointFromSpills D ir (.alloc d size) := by
  cases eq : cert.allocLo with
  | none =>
    rw [stepSpillStmtWith_alloc (hNone := eq)] at hStep
    cases hStep
  | some lo =>
    have top := (checkSpillProgWith_floorAt hProg eq).2.2.1
    intro k hk hIn
    change k < 8 at hk
    have cell : stackCell.toNat = 8590196728 := by decide
    have at_ : (stackCell + UInt64.ofNat k).toNat = 8590196728 + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega), cell,
        Nat.mod_eq_of_lt (by omega)]
    have := hD lo eq _ hIn
    omega
private theorem plain_keeps {acc cert u spLo spHi sa preSt midSt s} {ir ir1 : IRState}
    {walk? : Option SpillWalkSpec} {clean : Bool} {k? : Option Nat}
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hStep : stepSpillStmtWith acc cert u spLo spHi sa preSt s = some midSt)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir walk? clean k?)
    (he : evalIRStmt s ir = some ir1) :
    cert.allocLo.isSome = true → s.isAlloc = false → SameCell ir.mem ir1.mem := by
  intro some hna
  refine stmtKeepsCell_of_env (sa := sa) hLo hHi hPre ?_ hna he
  exact stepSpillStmtWith_keeps hStep some
private theorem stepSpillStmtWith_plain_env {acc cert u spLo spHi stackAllocBytes st s st'}
    (hNS : ∀ d sym a, s ≠ .syscall d sym a) (hNC : ∀ d l a, s ≠ .call d l a)
    (hNT : ∀ t w l a, s ≠ .callTagWord t w l a)
    (hStep : stepSpillStmtWith acc cert u spLo spHi stackAllocBytes st s = some st') :
    st'.1 = spillStmtEnvRange spLo spHi cert.frameLo stackAllocBytes st.1 s cert.useAccWalk st.2.2 cert.allocLo := by
  cases s
  all_goals try exact absurd rfl (hNS _ _ _)
  all_goals try exact absurd rfl (hNC _ _ _)
  all_goals try exact absurd rfl (hNT _ _ _ _)
  all_goals simp only [stepSpillStmtWith] at hStep
  all_goals split at hStep
  all_goals try contradiction
  all_goals cases hStep
  all_goals rfl
private theorem stepSpillStmtWith_call_env {acc cert u spLo spHi sa st dst fnLabel args postSt}
    (hStep : stepSpillStmtWith acc cert u spLo spHi sa st (.call dst fnLabel args) = some postSt) :
    ∃ hfc, lookupKey cert.helpers fnLabel = some hfc ∧
      postSt.1 = callPostEnv cert.useAccWalk st.1 dst hfc.summary args
        (spillValLeCall (acc.boxCtx u spLo spHi) st.2.1 (if cert.useAccWalk then st.1.maxAccCountGe else 0)
          (cert.useAccWalk && st.1.hasAcc0NonDup)) := by
  cases hLk : lookupKey cert.helpers fnLabel with
  | none => simp [stepSpillStmtWith, stepSpillCallWith, hLk] at hStep
  | some hfc =>
    simp [stepSpillStmtWith, stepSpillCallWith, hLk] at hStep
    exact ⟨hfc, rfl, hStep.2 ▸ rfl⟩
private theorem stepSpillStmtWith_syscall {acc cert u spLo spHi sa st dst sym args midSt rest postSt}
    (hStep : stepSpillStmtWith acc cert u spLo spHi sa st (.syscall dst sym args) = some midSt)
    (hRest : runSpillStmtsWith acc cert u spLo spHi sa midSt rest = some postSt) :
    runSpillStmtsWith acc cert u spLo spHi sa
      (syscallPostEnv cert.useAccWalk st.1 dst,
        writtenAfterStmt spLo spHi cert.frameLo sa st.1 st.2.1 (.syscall dst sym args),
        if cert.useAccWalk then spillStmtClean spLo spHi st.1 (.syscall dst sym args) st.2.2 else st.2.2)
      rest = some postSt := by
  simp only [stepSpillStmtWith] at hStep
  split at hStep
  · exact Option.some.inj hStep ▸ hRest
  · cases hStep
private theorem spillEnvModels_dropK {sp frameLo : Int} {env : SpillEnv} {ir : IRState}
    {walk? : Option SpillWalkSpec} {clean : Bool} {k? : Option Nat}
    (hM : SpillEnvModels sp frameLo env ir walk? clean k?) :
    SpillEnvModels sp frameLo env ir walk? clean none := by
  cases walk? with
  | none => exact hM
  | some ws =>
    obtain ⟨h1, h2, h3, k, _, hk, hR⟩ := hM
    exact ⟨h1, h2, h3, k, trivial, hk, hR⟩
private theorem bindParallelVals_vregs_ne {st : IRState} {bs : List (VReg × UInt64)} {r : VReg}
    (hNe : ∀ kv ∈ bs, kv.1 ≠ r) : (bindParallelVals st bs).vregs r = st.vregs r := by
  induction bs generalizing st with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, v⟩
    rw [bindParallelVals, ih (fun x hx => hNe x (List.mem_cons_of_mem _ hx)),
      IRState.setVReg_ne _ _ _ _ (Ne.symm (hNe (p, v) (List.mem_cons_self ..)))]
private theorem bindParallelVals_vregs_getElem {st : IRState} {ps : List VReg} {vs : List UInt64}
    {i : Nat} {p : VReg} {v : UInt64}
    (hNodup : listNodup ps = true) (hP : ps[i]? = some p) (hV : vs[i]? = some v) :
    (bindParallelVals st (ps.zip vs)).vregs p = v := by
  induction ps generalizing st vs i with
  | nil => simp at hP
  | cons x xs ih =>
    cases vs with
    | nil => simp at hV
    | cons y ys =>
      simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hNodup
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hP hV
        subst hP hV
        rw [List.zip_cons_cons, bindParallelVals, bindParallelVals_vregs_ne]
        · simp [IRState.setVReg]
        · intro kv hMem hEq
          have hIn : kv.1 ∈ xs := (List.of_mem_zip hMem).1
          exact hNodup.1 kv.1 hIn hEq
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hP hV
        rw [List.zip_cons_cons, bindParallelVals]
        exact ih hNodup.2 hP hV
private theorem evalIRProgStmts_vreg_ne {σ : Type} {p : Program} {sys : IRSyscallSem σ}
    {fuel : Nat} {ss : List Stmt} {ir ir' : IRState} {env env' : σ} {r : VReg}
    (hEv : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (ir', env'))
    (hNe : ∀ s ∈ ss, r ∉ s.defRegs) : ir'.vregs r = ir.vregs r := by
  induction ss generalizing ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at hEv
    cases hEv
    rfl
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at hEv
    have hHead : r ∉ s.defRegs := hNe s (List.mem_cons_self ..)
    have hTail : ∀ t ∈ rest, r ∉ t.defRegs := fun t ht => hNe t (List.mem_cons_of_mem _ ht)
    cases s with
    | syscall dst? sym args =>
      dsimp only at hEv
      split at hEv
      all_goals try contradiction
      rename_i rv1 mem1 env1 _
      have hMid : (retState ir dst? rv1 mem1).vregs r = ir.vregs r := by
        cases dst? with
        | none => rfl
        | some d => exact IRState.setVReg_ne _ _ _ _ (fun h => hHead (by simp [Stmt.defRegs, h]))
      exact (ih hEv hTail).trans hMid
    | call dst? fnLabel args =>
      dsimp only at hEv
      split at hEv
      all_goals try contradiction
      split at hEv
      all_goals try contradiction
      split at hEv
      all_goals try contradiction
      rename_i rv1 mem1 env1 _
      have hMid : (retState ir dst? rv1 mem1).vregs r = ir.vregs r := by
        cases dst? with
        | none => rfl
        | some d => exact IRState.setVReg_ne _ _ _ _ (fun h => hHead (by simp [Stmt.defRegs, h]))
      exact (ih hEv hTail).trans hMid
    | callTagWord t w fnLabel args =>
      dsimp only at hEv
      split at hEv
      all_goals try contradiction
      split at hEv
      all_goals try contradiction
      split at hEv
      all_goals try contradiction
      rename_i a b mem1 env1 _
      have hMid : (((ir.setMem mem1).setVReg t a).setVReg w b).vregs r = ir.vregs r := by
        have ht : r ≠ t := fun h => hHead (by simp [Stmt.defRegs, h])
        have hw : r ≠ w := fun h => hHead (by simp [Stmt.defRegs, h])
        rw [IRState.setVReg_ne _ _ _ _ hw, IRState.setVReg_ne _ _ _ _ ht]
        rfl
      exact (ih hEv hTail).trans hMid
    | _ =>
      dsimp only at hEv
      split at hEv
      all_goals try contradiction
      rename_i ir1 hS
      exact (ih hEv hTail).trans (evalIRStmt_vreg_of_defReg_ne _ _ _ r hHead hS)
private def RetModelsOpt (walk? : Option SpillWalkSpec) (sp frameLo : Int)
    (v : SpillVal) (rv : UInt64) (memIn mem : UInt64 → UInt8)
    (entryClean presClean : Bool := false) (k? : Option Nat := none)
    (params : Array VReg := #[]) (ndEq0 : List Nat := [])
    (vregsIn : VReg → UInt64 := fun _ => 0) (acc0NdEq0 : Bool := false) : Prop :=
  match walk? with
  | none => v.Models sp frameLo rv
  | some ws =>
    (presClean = true →
      (entryClean = true ∨ ∀ a : UInt64, IsWalkHeaderByte ws a → memIn a = ws.initMem a) →
      ∀ a : UInt64, IsWalkHeaderByte ws a → mem a = ws.initMem a) ∧
    (∃ kr ≤ ws.accs.length, (v.isWalkIdxFree = false → k? = some kr) ∧
      v.ModelsWalk ws kr sp frameLo rv) ∧
    (rv = 0 → (∀ i ∈ ndEq0, ∀ p, params[i]? = some p → IsNonDupAccPtr ws (vregsIn p)) ∧
      (acc0NdEq0 = true → ∃ hk0 : 0 < ws.accs.length, (ws.accs[0]'hk0).isDup = false))
private theorem brImm0_eq0 {op : CmpOp} {taken : Bool} {w : UInt64}
    (hOpB : ((op == .eq && taken) || (op == .ne && !taken)) = true)
    (hCond : op.evalU64 w 0 = taken) : w = 0 := by
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals simp_all [CmpOp.evalU64, beq_iff_eq]
/-- The value of register 0 where a helper ends, in either way. -/
private def firstResult {σ : Type} : IRProgOutcome σ → Option (UInt64 × (UInt64 → UInt8) × σ)
  | .halted v m e => some (v, m, e)
  | .haltedTagWord a _ m e => some (a, m, e)
  | .stuck => none
private def wordResult {σ : Type} : IRProgOutcome σ → Option UInt64
  | .haltedTagWord _ b _ _ => some b
  | _ => none
/-- `v` models `w`, with some walk index where there is a walk. -/
private def WordAt (walk? : Option SpillWalkSpec) (sp frameLo : Int) (v : SpillVal) (w : UInt64) : Prop :=
  match walk? with
  | none => v.Models sp frameLo w
  | some ws => ∃ kr ≤ ws.accs.length, v.ModelsWalk ws kr sp frameLo w
/-- What a helper's summary says of its second result. -/
private def WordModels (walk? : Option SpillWalkSpec) (sp frameLo : Int) (s : SpillCallSummary)
    (tag : UInt64) (word? : Option UInt64) : Prop :=
  ∀ b, word? = some b →
    WordAt walk? sp frameLo s.calleeRetWord b ∧ (tag = 0 → WordAt walk? sp frameLo s.calleeRetWordEq0 b)
/-- What the caller's branch on the tag may assume of the second result. -/
private def CondWordModels (walk? : Option SpillWalkSpec) (sp frameLo : Int) (ir : IRState) : CondWord → Prop
  | none => True
  | some (t, w, v) => ir.vregs t = 0 →
      match walk? with
      | none => v.Models sp frameLo (ir.vregs w)
      | some ws => ∀ k, v.ModelsWalk ws k sp frameLo (ir.vregs w)
private def CallerWord (walk? : Option SpillWalkSpec) (sp frameLo : Int) (v : SpillVal) (w : UInt64) : Prop :=
  match walk? with
  | none => v.Models sp frameLo w
  | some ws => ∀ k, v.ModelsWalk ws k sp frameLo w
private theorem callerWord_of_wordAt {walk? : Option SpillWalkSpec} {useWalk : Bool} {sp frameLo : Int}
    {v : SpillVal} {b : UInt64} (hWalk : walk?.isSome = useWalk) (h : WordAt walk? (sp + 4096) frameLo v b) :
    CallerWord walk? sp frameLo (callSiteWordVal useWalk v 4096) b := by
  have hD : sp + 4096 - sp = 4096 := by omega
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    exact hD ▸ callSiteWordVal_sound (callerSp := sp) (Int.le_refl frameLo) h
  | some ws =>
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    obtain ⟨kr, _, hM⟩ := h
    exact fun k => hD ▸ callSiteWordVal_sound_walk (callerSp := sp) (k := k) (Int.le_refl frameLo) hM
private theorem spillEnvModels_setWord {sp frameLo : Int} {env : SpillEnv} {ir : IRState}
    {walk? : Option SpillWalkSpec} {clean : Bool} {k? : Option Nat} {w : VReg} {v : SpillVal} {b : UInt64}
    (hMod : SpillEnvModels sp frameLo env ir walk? clean k?) (hVal : CallerWord walk? sp frameLo v b) :
    SpillEnvModels sp frameLo (env.set w v) (ir.setVReg w b) walk? clean k? := by
  cases walk? with
  | none => exact spillEnvModels_set sp frameLo env ir w v b hMod hVal
  | some ws =>
    obtain ⟨hSp, hMem, hExtra, k, hKEq, hk, hRegs⟩ := hMod
    exact spillEnvModels_set_walk ws k sp frameLo env ir w v b clean hKEq hSp hMem hExtra hk hRegs (hVal k)
private theorem setVReg_self (ir : IRState) (w : VReg) : ir.setVReg w (ir.vregs w) = ir := by
  have h : (ir.setVReg w (ir.vregs w)).vregs = ir.vregs := funext fun r => by
    by_cases hr : r = w
    · subst hr; simp [IRState.setVReg]
    · exact IRState.setVReg_ne _ _ _ _ hr
  cases ir
  simp only [IRState.setVReg] at h ⊢
  rw [h]
private theorem applyCondWord_sound {sp frameLo : Int} {env : SpillEnv} {ir : IRState}
    {walk? : Option SpillWalkSpec} {accClean : Bool} {k? : Option Nat}
    {condWord : CondWord} {t : Term} {taken : Bool}
    (hMod : SpillEnvModels sp frameLo env ir walk? accClean k?)
    (hCW : CondWordModels walk? sp frameLo ir condWord)
    (hCond : match t with
      | .br cond _ _ _ _ => (ir.vregs cond != 0) = taken
      | .brCmpImm op l imm _ _ _ _ => op.evalU64 (ir.vregs l) (signExt32 imm) = taken
      | _ => True) :
    SpillEnvModels sp frameLo (applyCondWord env condWord t taken) ir walk? accClean k? := by
  cases condWord with
  | none => simpa [applyCondWord] using hMod
  | some c =>
    rcases c with ⟨tag, w, v⟩
    have hApply : ir.vregs tag = 0 → SpillEnvModels sp frameLo (env.set w v) ir walk? accClean k? := by
      intro hZ
      have h := spillEnvModels_setWord (w := w) hMod (show CallerWord walk? sp frameLo v (ir.vregs w) by
        have := hCW hZ
        cases walk? <;> exact this)
      rwa [setVReg_self] at h
    cases t with
    | brCmpImm op l imm _ _ _ _ =>
      dsimp only [applyCondWord]
      split
      · rename_i hAll
        simp only [Bool.and_eq_true, beq_iff_eq] at hAll
        rcases hAll with ⟨⟨rfl, hImm0⟩, hOp0⟩
        dsimp only at hCond
        rw [hImm0] at hCond
        exact hApply (brImm0_eq0 hOp0 hCond)
      · exact hMod
    | br cond _ _ _ _ =>
      dsimp only [applyCondWord]
      split
      · rename_i hAll
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hAll
        rcases hAll with ⟨rfl, rfl⟩
        dsimp only at hCond
        exact hApply (bne_eq_false_iff_eq.mp hCond)
      · exact hMod
    | jmp _ _ | brCmp _ _ _ _ _ _ _ | ret _ | retTagWord _ _ | unreach => exact hMod
/-- The second half of a `callTagWord`, after its first result has been bound as by a call. -/
private theorem tagWord_after {cert : SpillProgCert} {walk? : Option SpillWalkSpec} {sp frameLo : Int}
    {env : SpillEnv} {ir : IRState} {clean : Bool} {k? : Option Nat} {t w : VReg} {fnLabel : String}
    {args : Array VReg} {a b : UInt64} {mem' : UInt64 → UInt8} {hfc : SpillFuncCert}
    (hWalk : walk?.isSome = cert.useAccWalk)
    (hLook : lookupKey cert.helpers fnLabel = some hfc)
    (hMid : SpillEnvModels sp frameLo env (retState ir (some t) a mem') walk? clean k?)
    (hWord : WordModels walk? (sp + 4096) frameLo hfc.summary a (some b)) :
    SpillEnvModels sp frameLo (env.set w (callSiteWordVal cert.useAccWalk hfc.summary.calleeRetWord 4096))
      (((ir.setMem mem').setVReg t a).setVReg w b) walk? clean k? ∧
    CondWordModels walk? sp frameLo (((ir.setMem mem').setVReg t a).setVReg w b)
      (lastCallCondWord cert [.callTagWord t w fnLabel args]) := by
  have h := hWord b rfl
  refine ⟨spillEnvModels_setWord hMid (callerWord_of_wordAt hWalk h.1), ?_⟩
  dsimp only [lastCallCondWord, List.getLast?_singleton]
  rw [hLook]
  dsimp only
  by_cases hNo : (t == w || callSiteWordVal cert.useAccWalk hfc.summary.calleeRetWordEq0 4096 == .unknown) = true
  · rw [ite_eq_left hNo]
    trivial
  · rw [ite_eq_right hNo]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hNo
    intro hZ
    have hA : a = 0 := by
      rw [IRState.setVReg_ne _ _ _ _ hNo.1] at hZ
      simpa [IRState.setVReg] using hZ
    have hC := callerWord_of_wordAt hWalk (h.2 hA)
    have hV : (((ir.setMem mem').setVReg t a).setVReg w b).vregs w = b := by simp [IRState.setVReg]
    rw [hV]
    cases walk? <;> exact hC

private theorem stepSpillStmtWith_call_sound {acc fcert cert p} {x : Input}
    {u d : Nat} {spLo spHi : Int} {stackAllocBytes : Nat} {f : Func} {b : Block}
    {preSt postSt : SpillEnv × List (Int × Int) × Bool} {dst? : Option VReg} {fnLabel : String}
    {args : Array VReg} {ir : IRState} {hf : Func}
    (walk? : Option SpillWalkSpec := none) (hWalk : walk?.isSome = cert.useAccWalk)
    {kOrig? : Option Nat}
    (hLay : checkFrameLayout fcert p = true)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hu : u ∈ reachNodesAtDepth p d) (hFu : funcOfNode p u = some f)
    (hb : b ∈ f.blocks.toList) (hs : CallsIn b fnLabel)
    (hSpD : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hMod : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir walk? preSt.2.2 kOrig?)
    (hStep : stepSpillStmtWith acc cert u spLo spHi stackAllocBytes preSt (.call dst? fnLabel args) = some postSt)
    (hFind : findHelper? p.helpers.toList fnLabel = some hf) :
    ∃ idx hfc e0, findHelperIdx? p.helpers.toList fnLabel = some idx ∧
      p.helpers[idx]? = some hf ∧ idx + 1 ∈ directCalleesNode p u ∧
      idx + 1 ∈ reachNodesAtDepth p (d + 1) ∧ d + 1 ≤ fcert.maxDepth ∧
      lookupKey cert.helpers hf.labelPrefix = some hfc ∧ lookupKey hfc.blocks 0 = some e0 ∧
      (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth (idx + 1))).1 ≤
        ((ir.stackPtr + 4096).toNat : Int) ∧
      ((ir.stackPtr + 4096).toNat : Int) ≤
        (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth (idx + 1))).2 ∧
      (ir.stackPtr + 4096).toNat = ir.stackPtr.toNat + 4096 ∧
      (ir.stackPtr + 4096).toNat = x.initStackSp.toNat + 4096 * (d + 1) ∧
      postSt.2.1 = writtenInsertList (instBoxWrites spLo spHi preSt.1 args dst? hfc.calleeBoxWrites)
        (writtenAfterCall hfc.summary.calleeWrites preSt.2.1) ∧
      postSt.2.2 = (if cert.useAccWalk && !hfc.summary.preservesAccClean then false else preSt.2.2) ∧
      (∀ Q : Prop,
        (∀ kCal? : Option Nat,
          (cert.useAccWalk = true → hfc.summary.fixesWalkIdx = true → kCal?.isSome = true) →
          SpillEnvModels ((ir.stackPtr + 4096).toNat : Int) cert.frameLo e0
            (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes)
            walk? (!cert.useAccWalk || 0 ∈ computeWalkCleanBlocks acc cert (idx + 1)
              (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth (idx + 1))).1
              (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth (idx + 1))).2 hfc hf)
            (if cert.useAccWalk && hfc.summary.fixesWalkIdx then kCal? else none) →
          (∀ rv mem', RetModelsOpt walk? ((ir.stackPtr + 4096).toNat : Int) cert.frameLo
              hfc.summary.calleeRetVal rv ir.mem mem' hfc.summary.entryClean hfc.summary.preservesAccClean kCal?
              hf.params hfc.nonDupParamsEq0
              (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                ir.rodataBase ir.rodataBytes).vregs hfc.acc0NonDupEq0 →
            SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo postSt.1 (retState ir dst? rv mem') walk?
              postSt.2.2 kOrig?) →
          Q) → Q) ∧
      checkSpillCallSummary 0 4096 preSt.1
        (callPostEnv cert.useAccWalk preSt.1 dst? hfc.summary args
          (spillValLeCall (acc.boxCtx u spLo spHi) preSt.2.1 (if cert.useAccWalk then preSt.1.maxAccCountGe else 0)
            (cert.useAccWalk && preSt.1.hasAcc0NonDup)))
        dst? args hfc.summary preSt.2.1 cert.useAccWalk (acc.boxCtx u spLo spHi) = true ∧
      writtenLe hfc.summary.calleeInit (blockWritten hfc 0) = true ∧
      acc.acc u spLo spHi stackAllocBytes preSt.1
        (callCallerWrites spLo spHi preSt.1 args dst?
          (hfc.summary.calleeWrites ++ hfc.calleeWritesEq0 ++ hfc.calleeWritesNe0)
          (hfc.calleeBoxWrites ++ hfc.calleeBoxWritesEq0 ++ hfc.calleeBoxWritesNe0))
        (.call dst? fnLabel args) = true ∧
      (∀ iv ∈ hfc.summary.calleeWrites ++ hfc.calleeWritesEq0 ++ hfc.calleeWritesNe0, iv.2 ≤ -4096) ∧
      hfc.summary.calleeEntry.le e0 = true ∧ hfc.summary.calleeParams = hf.params ∧
      (!cert.useAccWalk || hfc.nonDupParamsEq0.isEmpty || listNodup hf.params.toList) = true ∧
      boxWritesValid hf hfc = true ∧
      (∀ r, dst?.any (· == r) = false → postSt.1.get r = preSt.1.get r) ∧
      (∀ r cl n ba, hfc.summary.calleeEntry.get r = .callerBox cl n ba →
        (SpillVal.callerBox cl n ba).Models ((ir.stackPtr + 4096).toNat : Int) cert.frameLo
          ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
            ir.rodataBase ir.rodataBytes).vregs r)) := by
  obtain ⟨hd1, idx, hIdx, hGet, hLblEq, hEdge, hReachV⟩ := call_edge_depth_le hLay hu hFu hb hs hFind
  simp only [stepSpillStmtWith, stepSpillCallWith] at hStep
  split at hStep
  all_goals try contradiction
  rename_i hfc hLook
  split at hStep
  all_goals try contradiction
  rename_i hCondAll
  cases hStep
  simp only [Bool.and_eq_true] at hCondAll
  obtain ⟨⟨hCleanGate, hCond⟩, hAcc⟩ := hCondAll
  have hNe : ¬ (depthsOfNode p fcert.maxDepth (idx + 1)).isEmpty := by
    intro hEmp
    have hMem := depthsOfNode_mem hd1 hReachV
    rw [List.isEmpty_iff.mp hEmp] at hMem
    cases hMem
  obtain ⟨_, hLook', hFuncH⟩ := (checkSpillProgWith_parts hProg).2.2.2.2.2 idx hf hGet hNe
  cases (hLblEq ▸ hLook : lookupKey cert.helpers hf.labelPrefix = some hfc).symm.trans hLook'
  obtain ⟨hParamsEq, hInitLe, ⟨e0, hBlk0, hLe0⟩, _, hWritesBd, hClean0, _, hNdFunc, hBWValid⟩ :=
    checkSpillFuncWith_parts hFuncH
  have hEntryClean : cert.useAccWalk = true → hfc.summary.entryClean = true → preSt.2.2 = true := by
    intro hW hEC
    simpa [hW, hEC] using hCleanGate
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := hSpD ▸ sp_4096_toNat (by omega)
  have hSpCalNat : (ir.stackPtr + 4096).toNat = x.initStackSp.toNat + 4096 * (d + 1) := by
    rw [UInt64.toNat_add, show (4096 : UInt64).toNat = 4096 from rfl, hSpNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hSpCalInc : (ir.stackPtr + 4096).toNat = ir.stackPtr.toNat + 4096 := by
    rw [hSpCalNat, hSpNat, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  have hBdV := nodeSpBounds_mem (initStackSp := x.initStackSp.toNat) (depthsOfNode_mem hd1 hReachV)
  let bCtx? := acc.boxCtx u spLo spHi
  let valLe := spillValLeCall bCtx? preSt.2.1 (if cert.useAccWalk then preSt.1.maxAccCountGe else 0)
    (cert.useAccWalk && preSt.1.hasAcc0NonDup)
  have hBoxSp : ∀ ctx, bCtx? = some ctx →
      ctx.1 + 4096 ≤ (ir.stackPtr.toNat : Int) + 4096 ∧ (ir.stackPtr.toNat : Int) + 4096 ≤ ctx.2.1 + 4096 := by
    intro ctx hEq
    simp only [bCtx?, SpillCheckOps.boxCtx, Option.map_eq_some_iff] at hEq
    rcases hEq with ⟨_, _, rfl⟩
    dsimp only
    exact ⟨by omega, by omega⟩
  have hShift : checkSpillCallSummary (ir.stackPtr.toNat : Int) ((ir.stackPtr.toNat : Int) + 4096)
      preSt.1 (callPostEnv cert.useAccWalk preSt.1 dst? hfc.summary args valLe)
      dst? args hfc.summary preSt.2.1 cert.useAccWalk bCtx? = true := by
    rw [checkSpillCallSummary_shift _ _ _ _ _ _ _ cert.useAccWalk bCtx?]
    exact hCond
  have hIntEq : ((x.initStackSp.toNat + 4096 * (d + 1) : Nat) : Int) =
      (x.initStackSp.toNat : Int) + 4096 * (d : Int) + 4096 := by omega
  have hSpInt : ((x.initStackSp.toNat + 4096 * d : Nat) : Int) + 4096 =
      (x.initStackSp.toNat : Int) + 4096 * (d : Int) + 4096 := by omega
  have hCalSpEq : ((ir.stackPtr + 4096).toNat : Int) = (ir.stackPtr.toNat : Int) + 4096 := by
    rw [hSpCalNat, hSpNat, hIntEq, hSpInt]
  have hRetEq : ∀ rv mem', returnToCallerState ir dst? rv mem' = retState ir dst? rv mem' := fun rv mem' => by
    cases dst?
    all_goals rfl
  have hCleanEq : (!cert.useAccWalk || 0 ∈ computeWalkCleanBlocks acc cert (idx + 1)
      (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth (idx + 1))).1
      (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth (idx + 1))).2 hfc hf) =
      (if cert.useAccWalk then hfc.summary.entryClean else true) := by
    cases hW : cert.useAccWalk
    · simp
    · cases hEC : hfc.summary.entryClean
      · simp [computeWalkCleanBlocks, hW, hEC]
      · simp only [hW, hEC, ↓reduceIte, Bool.or_true, Bool.not_true, Bool.false_or] at hClean0 ⊢
        exact hClean0
  have mkCallModels (kCal? : Option Nat)
      (hModK : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir walk? preSt.2.2 kCal?) :
      SpillEnvModels ((ir.stackPtr + 4096).toNat : Int) cert.frameLo e0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes)
        walk? (!cert.useAccWalk || 0 ∈ computeWalkCleanBlocks acc cert (idx + 1)
          (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth (idx + 1))).1
          (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth (idx + 1))).2 hfc hf)
        (if cert.useAccWalk && hfc.summary.fixesWalkIdx then
          (callFixedIdx? preSt.1 hfc.summary args (-4096) valLe).orElse (fun _ => kCal?)
        else none) := by
    have hDelta : (ir.stackPtr.toNat : Int) - ((ir.stackPtr.toNat : Int) + 4096) = -4096 := by omega
    have hC := spillEnv_le_sound_walk _ _ _ e0 _ walk?
      (if cert.useAccWalk then hfc.summary.entryClean else true)
      (if cert.useAccWalk && hfc.summary.fixesWalkIdx then
        (callFixedIdx? preSt.1 hfc.summary args (-4096) valLe).orElse (fun _ => kCal?)
      else none) hLe0
      (hDelta ▸ spillCall_sound_walk (ir.stackPtr.toNat : Int) ((ir.stackPtr.toNat : Int) + 4096) cert.frameLo
        preSt.1 _ dst? args hfc.summary ir (ir.stackPtr + 4096) preSt.2.1 walk? cert.useAccWalk
        preSt.2.2 kCal? hWalk hEntryClean hModK (by omega) hShift hBoxSp)
    unfold enterCallState at hC
    rw [hParamsEq, hSpNat, hSpInt] at hC
    rw [hSpCalNat, hIntEq, hCleanEq]
    simpa [SpillEnvModels, initFuncIRState] using hC
  have hPostGet : ∀ r, dst?.any (· == r) = false →
      (callPostEnv cert.useAccWalk preSt.1 dst? hfc.summary args valLe).get r = preSt.1.get r := by
    intro r hND
    unfold callPostEnv
    have hSet : ∀ rv, (match dst? with | some d => preSt.1.set d rv | none => preSt.1).get r =
        preSt.1.get r := by
      intro rv
      cases dst? with
      | none => rfl
      | some d =>
        simp only [Option.any_some, beq_eq_false_iff_ne] at hND
        simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_iff_eq, hND, ↓reduceIte]
    cases cert.useAccWalk
    · exact hSet _
    · simpa [SpillEnv.get] using hSet _
  have hCalEntModels : ∀ r cl n ba, hfc.summary.calleeEntry.get r = .callerBox cl n ba →
      (SpillVal.callerBox cl n ba).Models ((ir.stackPtr + 4096).toNat : Int) cert.frameLo
        ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes).vregs r) := by
    have hDelta : (ir.stackPtr.toNat : Int) - ((ir.stackPtr.toNat : Int) + 4096) = -4096 := by omega
    have hCS := hDelta ▸ spillCall_sound_walk (ir.stackPtr.toNat : Int) ((ir.stackPtr.toNat : Int) + 4096)
      cert.frameLo preSt.1 _ dst? args hfc.summary ir (ir.stackPtr + 4096) preSt.2.1 walk? cert.useAccWalk
      preSt.2.2 kOrig? hWalk hEntryClean hMod (by omega) hShift hBoxSp
    intro r cl n ba hGetCB
    cases walk? with
    | none =>
      simp only [SpillEnvModels] at hCS
      have hR := hCS.2 r
      rw [hGetCB] at hR
      unfold enterCallState at hR
      rw [hParamsEq, hSpNat, hSpInt] at hR
      rw [hSpCalNat, hIntEq]
      simpa [initFuncIRState] using hR
    | some ws =>
      simp only [SpillEnvModels] at hCS
      obtain ⟨_, _, _, k, _, _, hRegs⟩ := hCS
      have hR := hRegs r
      rw [hGetCB] at hR
      have hRM : (SpillVal.callerBox cl n ba).Models ((ir.stackPtr.toNat : Int) + 4096) cert.frameLo
          ((enterCallState ir hfc.summary.calleeParams args (ir.stackPtr + 4096)).vregs r) := by
        cases ba with
        | hdrSafe => exact hR.1
        | any | belowAcc => exact hR
      unfold enterCallState at hRM
      rw [hParamsEq, hSpNat, hSpInt] at hRM
      rw [hSpCalNat, hIntEq]
      simpa [initFuncIRState] using hRM
  refine ⟨idx, hfc, e0, hIdx, hGet, hEdge, hReachV, hd1, hLblEq ▸ hLook, hBlk0,
    by omega, by omega, hSpCalInc, hSpCalNat, rfl, ?_, fun _ hQ => ?_,
    hCond, hInitLe, hAcc, hWritesBd, hLe0, hParamsEq, by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hNdFunc ⊢
      rcases hNdFunc with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h.1, hBWValid, hPostGet, hCalEntModels⟩
  · cases cert.useAccWalk
    all_goals simp
  cases walk? with
  | none =>
    have hW : cert.useAccWalk = false := hWalk.symm
    refine hQ none (fun hF => Bool.noConfusion (hW ▸ hF)) (by
      simpa [SpillEnvModels, hW] using mkCallModels none (by simpa [SpillEnvModels, hW] using hMod))
      fun rv mem' hRet => ?_
    have hRes := spillReturn_sound_walk (ir.stackPtr.toNat : Int) ((ir.stackPtr.toNat : Int) + 4096)
      cert.frameLo cert.frameLo preSt.1 _ dst? args hfc.summary ir rv mem' preSt.2.1 none
      cert.useAccWalk preSt.2.2 kOrig? hWalk hEntryClean (Int.le_refl _) hMod (hCalSpEq ▸ hRet) hShift
    simpa [SpillEnvModels, hW, hRetEq, valLe, callMaxAcc] using hRes
  | some ws =>
    have hW : cert.useAccWalk = true := hWalk.symm
    obtain ⟨hSpM, hMemM, hExtraM, k, hKEq, hk, hRegsM⟩ := hMod
    have hModK : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir (some ws)
        preSt.2.2 (some k) := ⟨hSpM, hMemM, hExtraM, k, rfl, hk, hRegsM⟩
    let kCal? := (callFixedIdx? preSt.1 hfc.summary args (-4096) valLe).orElse (fun _ => some k)
    have hKCalSome : kCal?.isSome = true := by
      dsimp only [kCal?]
      cases callFixedIdx? preSt.1 hfc.summary args (-4096) valLe
      all_goals rfl
    refine hQ kCal? (fun _ _ => hKCalSome) (mkCallModels (some k) hModK) fun rv mem' hRet => ?_
    obtain ⟨hRetMem, ⟨kr, hkr, hKrEq, hRW⟩, _⟩ := hRet
    have hDelta : (ir.stackPtr.toNat : Int) - ((ir.stackPtr.toNat : Int) + 4096) = -4096 := by omega
    have hKrFix : hfc.summary.fixesWalkIdx = true →
        (if hfc.summary.fixesWalkIdx = true then
          (callFixedIdx? preSt.1 hfc.summary args
            ((ir.stackPtr.toNat : Int) - ((ir.stackPtr.toNat : Int) + 4096)) valLe).orElse (fun _ => some k)
        else none) = some kr := fun hFix => by
      have hNF : hfc.summary.calleeRetVal.isWalkIdxFree = false := by
        simpa [SpillCallSummary.fixesWalkIdx] using hFix
      rw [hDelta]
      simp only [hFix, ↓reduceIte]
      exact hKrEq hNF
    have hRes := spillReturn_sound_walk (boxCtx? := bCtx?) (ir.stackPtr.toNat : Int)
      ((ir.stackPtr.toNat : Int) + 4096) cert.frameLo cert.frameLo preSt.1 _ dst? args hfc.summary ir rv mem'
      preSt.2.1 (some ws) cert.useAccWalk preSt.2.2 (some k) hWalk hEntryClean (Int.le_refl _) hModK
      ⟨fun hPres hAC => hRetMem hPres (Or.inr (hMemM hAC)), kr, hkr,
        by simpa [valLe, hW] using hKrFix, hCalSpEq ▸ hRW⟩ hShift
    obtain ⟨hSpR, hMemR, hExtraR, k', hK', hk', hRR⟩ := hRes
    rw [hK'] at hk' hRR
    refine ⟨by simpa [hW, hRetEq] using hSpR, ?_, ?_, k, hKEq, hk', ?_⟩
    · simpa [hW, hRetEq] using hMemR
    · simpa [hW, hRetEq, valLe, callMaxAcc] using hExtraR
    · simpa [hW, hRetEq, valLe, callMaxAcc] using hRR
private theorem checkEdgeTo_sound {sp frameLo : Int} {cleanSet : List BlockId}
    {fc : SpillFuncCert} {blocks : Array Block}
    {srcEnv : SpillEnv} {srcW : List (Int × Int)} {srcClean : Bool}
    {tgt : BlockId} {args : Array VReg} {tb : Block} {ir : IRState} {D : Ptr → Prop}
    {walk? : Option SpillWalkSpec} {useWalk : Bool}
    (allowWalkStep : Bool := true) (k? : Option Nat := none) (hWalk : walk?.isSome = useWalk)
    (hEdge : checkEdgeTo cleanSet fc blocks srcEnv srcW srcClean tgt args useWalk allowWalkStep = true)
    (hFind : findBlock? blocks.toList tgt = some tb)
    (hMod : SpillEnvModels sp frameLo srcEnv ir walk? srcClean k?)
    (hW : SpillWrittenModels D ir.stackPtr srcW) :
    ∃ tgtEnv, lookupKey fc.blocks tgt = some tgtEnv ∧
      SpillEnvModels sp frameLo tgtEnv (bindBlockParams tb.params args ir) walk?
        (!useWalk || tgt ∈ cleanSet) (if allowWalkStep then none else k?) ∧
      SpillWrittenModels D (bindBlockParams tb.params args ir).stackPtr (blockWritten fc tgt) := by
  simp only [checkEdgeTo, hFind] at hEdge
  cases hLook : lookupKey fc.blocks tgt with
  | none => simp [hLook] at hEdge
  | some tgtEnv =>
    simp only [hLook, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hEdge
    cases walk? with
    | none =>
      have hUW : useWalk = false := hWalk.symm
      subst hUW
      refine ⟨tgtEnv, rfl, ?_, ?_⟩
      · have hB := spillBlockEntry_sound _ _ _ _ _ _ _ hMod (by simpa [checkSpillEdge] using hEdge.1.2)
        cases allowWalkStep
        all_goals exact hB
      · simpa only [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using writtenLe_sound hEdge.2 hW
    | some ws =>
      have hUW : useWalk = true := hWalk.symm
      subst hUW
      have hClean : (!true || tgt ∈ cleanSet) = true → srcClean = true := fun hTgt => by
        have hOr := hEdge.1.1
        simp_all
      refine ⟨tgtEnv, rfl, spillBlockEntry_sound_walk _ _ _ _ _ _ _ (some ws) true
        srcClean (!true || tgt ∈ cleanSet) allowWalkStep k? rfl hClean hMod hEdge.1.2, ?_⟩
      simpa only [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using writtenLe_sound hEdge.2 hW
private def CondWrittenModels (D : Ptr → Prop) (ir : IRState) (w : List (Int × Int))
    (condW : CondWrites) : Prop :=
  match condW with
  | none => True
  | some (d, w0, w1) =>
      (ir.vregs d = 0 → SpillWrittenModels D ir.stackPtr (writtenInsertList w0 w)) ∧
      (ir.vregs d ≠ 0 → SpillWrittenModels D ir.stackPtr (writtenInsertList w1 w))
private theorem condWrittenModels_mono {D D' : Ptr → Prop} {ir : IRState} {w : List (Int × Int)}
    {condW : CondWrites} (hSub : ∀ a, D' a → D a) (h : CondWrittenModels D ir w condW) :
    CondWrittenModels D' ir w condW := by
  cases condW with
  | none => trivial
  | some c =>
    rcases c with ⟨d, w0, w1⟩
    exact ⟨fun h0 => spillWrittenModels_mono hSub (h.1 h0), fun h1 => spillWrittenModels_mono hSub (h.2 h1)⟩
private theorem applyCondWrites_sound {D : Ptr → Prop} {ir : IRState} {w : List (Int × Int)}
    {condW : CondWrites} {t : Term} {taken : Bool}
    (hW : SpillWrittenModels D ir.stackPtr w) (hCW : CondWrittenModels D ir w condW)
    (hCond : match t with
      | .brCmpImm op l imm _ _ _ _ => op.evalU64 (ir.vregs l) (signExt32 imm) = taken
      | _ => True) :
    SpillWrittenModels D ir.stackPtr (applyCondWrites w condW t taken) := by
  cases condW with
  | none => exact hW
  | some c =>
    rcases c with ⟨d, w0, w1⟩
    cases t with
    | brCmpImm op l imm tB tA eB eA =>
      dsimp only [applyCondWrites]
      split
      · rename_i hLD
        simp only [Bool.and_eq_true, beq_iff_eq] at hLD
        rcases hLD with ⟨rfl, hImm0⟩
        dsimp only at hCond
        rw [hImm0] at hCond
        split
        · rename_i hOp0
          exact hCW.1 (brImm0_eq0 hOp0 hCond)
        · split
          · rename_i _ hOp1
            exact hCW.2 (brImm0_ne0 hOp1 hCond)
          · exact hW
      · exact hW
    | _ => exact hW
private def CondNonDupModels (walk? : Option SpillWalkSpec) (ir : IRState)
    (condND : CondNonDup) : Prop :=
  match walk?, condND with
  | some ws, some (d, rs, acc0Nd) =>
      ir.vregs d = 0 → (∀ r ∈ rs, IsNonDupAccPtr ws (ir.vregs r)) ∧
        (acc0Nd = true → ∃ hk0 : 0 < ws.accs.length, (ws.accs[0]'hk0).isDup = false)
  | _, _ => True
private theorem applyCondNonDup_sound {sp frameLo : Int} {env : SpillEnv} {ir : IRState}
    {walk? : Option SpillWalkSpec} {useWalk accClean : Bool} {k? : Option Nat}
    {condND : CondNonDup} {t : Term} {taken : Bool}
    (hWalk : walk?.isSome = useWalk)
    (hMod : SpillEnvModels sp frameLo env ir walk? accClean k?)
    (hCND : CondNonDupModels walk? ir condND)
    (hCond : match t with
      | .br cond _ _ _ _ => (ir.vregs cond != 0) = taken
      | .brCmpImm op l imm _ _ _ _ => op.evalU64 (ir.vregs l) (signExt32 imm) = taken
      | _ => True) :
    SpillEnvModels sp frameLo (applyCondNonDup env condND t taken useWalk) ir walk? accClean k? := by
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    simpa [applyCondNonDup, hUW] using hMod
  | some ws =>
    have hUW : useWalk = true := hWalk.symm
    dsimp only [applyCondNonDup, refineCondNonDup]
    simp only [hUW, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases condND with
    | none => exact hMod
    | some c =>
      rcases c with ⟨d, rs, acc0Nd⟩
      have hApply : ir.vregs d = 0 → SpillEnvModels sp frameLo
          (if acc0Nd then (env.refineNonDup rs).refineAcc0NonDup d else env.refineNonDup rs)
          ir (some ws) accClean k? := by
        intro hZ
        have h1 := spillEnv_refineNonDup_sound_walk hMod (hCND hZ).1
        cases acc0Nd with
        | false => exact h1
        | true => exact spillEnv_refineAcc0NonDup_sound_walk h1 ((hCND hZ).2 rfl)
      cases t with
      | brCmpImm op l imm _ _ _ _ =>
        dsimp only
        split
        · rename_i hAll
          simp only [Bool.and_eq_true, beq_iff_eq] at hAll
          rcases hAll with ⟨⟨rfl, hImm0⟩, hOp0⟩
          dsimp only at hCond
          rw [hImm0] at hCond
          exact hApply (brImm0_eq0 hOp0 hCond)
        · exact hMod
      | br cond _ _ _ _ =>
        dsimp only
        split
        · rename_i hAll
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hAll
          rcases hAll with ⟨rfl, rfl⟩
          dsimp only at hCond
          exact hApply (bne_eq_false_iff_eq.mp hCond)
        · exact hMod
      | jmp _ _ | brCmp _ _ _ _ _ _ _ | ret _ | retTagWord _ _ | unreach => exact hMod
private theorem checkSpillTerm_jump {sp frameLo : Int} {cleanSet : List BlockId}
    {fc : SpillFuncCert} {blocks : Array Block}
    {exitSt : SpillEnv × List (Int × Int) × Bool} {t : Term} {ir : IRState}
    {tgt : BlockId} {args : Array VReg} {tb : Block} {D : Ptr → Prop}
    {walk? : Option SpillWalkSpec} {useWalk : Bool} {condW : CondWrites} {condND : CondNonDup} {condWord : CondWord}
    (allowWalkStep : Bool := true) (k? : Option Nat := none) (hWalk : walk?.isSome = useWalk)
    (hTerm : checkSpillTerm cleanSet fc blocks exitSt t useWalk allowWalkStep condW condND condWord = true)
    (hMod : SpillEnvModels sp frameLo exitSt.1 ir walk? exitSt.2.2 k?)
    (hW : SpillWrittenModels D ir.stackPtr exitSt.2.1)
    (hCW : CondWrittenModels D ir exitSt.2.1 condW)
    (hCND : CondNonDupModels walk? ir condND)
    (hCWd : CondWordModels walk? sp frameLo ir condWord)
    (hEval : evalIRTerm t ir = .jump tgt args) (hFind : findBlock? blocks.toList tgt = some tb) :
    ∃ tgtEnv, lookupKey fc.blocks tgt = some tgtEnv ∧
      SpillEnvModels sp frameLo tgtEnv (bindBlockParams tb.params args ir) walk?
        (!useWalk || tgt ∈ cleanSet) (if allowWalkStep then none else k?) ∧
      SpillWrittenModels D (bindBlockParams tb.params args ir).stackPtr (blockWritten fc tgt) := by
  cases t
  all_goals simp only [evalIRTerm] at hEval
  all_goals try contradiction
  · obtain ⟨rfl, rfl⟩ := IRTermResult.jump.inj hEval
    exact checkEdgeTo_sound allowWalkStep k? hWalk hTerm hFind hMod hW
  all_goals simp only [checkSpillTerm, checkBranchTerm, Bool.and_eq_true] at hTerm
  all_goals split at hEval
  all_goals obtain ⟨rfl, rfl⟩ := IRTermResult.jump.inj hEval
  all_goals rename_i hCond
  · exact checkEdgeTo_sound allowWalkStep k? hWalk hTerm.1 hFind
      (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo exitSt.1 _ ir true
          walk? useWalk
        exitSt.2.2 k? hWalk hMod hCond) hCND hCond) hCWd hCond)
      (applyCondWrites_sound hW hCW trivial)
  · exact checkEdgeTo_sound allowWalkStep k? hWalk hTerm.2 hFind
      (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo exitSt.1 _ ir
          false walk? useWalk
        exitSt.2.2 k? hWalk hMod (Bool.eq_false_iff.mpr hCond)) hCND (Bool.eq_false_iff.mpr hCond)) hCWd
            (Bool.eq_false_iff.mpr hCond))
      (applyCondWrites_sound hW hCW trivial)
  · exact checkEdgeTo_sound allowWalkStep k? hWalk hTerm.1 hFind
      (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo exitSt.1 _ ir true
          walk? useWalk
        exitSt.2.2 k? hWalk hMod hCond) hCND trivial) hCWd trivial)
      (applyCondWrites_sound hW hCW trivial)
  · exact checkEdgeTo_sound allowWalkStep k? hWalk hTerm.2 hFind
      (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo exitSt.1 _ ir
          false walk? useWalk
        exitSt.2.2 k? hWalk hMod (Bool.eq_false_iff.mpr hCond)) hCND trivial) hCWd trivial)
      (applyCondWrites_sound hW hCW trivial)
  · exact checkEdgeTo_sound allowWalkStep k? hWalk hTerm.1 hFind
      (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo exitSt.1 _ ir true
          walk? useWalk
        exitSt.2.2 k? hWalk hMod hCond) hCND hCond) hCWd hCond)
      (applyCondWrites_sound hW hCW hCond)
  · exact checkEdgeTo_sound allowWalkStep k? hWalk hTerm.2 hFind
      (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo exitSt.1 _ ir
          false walk? useWalk
        exitSt.2.2 k? hWalk hMod (Bool.eq_false_iff.mpr hCond)) hCND (Bool.eq_false_iff.mpr hCond)) hCWd
            (Bool.eq_false_iff.mpr hCond))
      (applyCondWrites_sound hW hCW (Bool.eq_false_iff.mpr hCond))
private theorem node_of_has {p : Program} {cert : SpillProgCert} {u : Nat} {g : Func} {gc : SpillFuncCert}
    (hFu : funcOfNode p u = some g)
    (hHas : u = 0 ∧ gc = cert.entry ∨ ∃ i, u = i + 1 ∧ p.helpers[i]? = some g ∧
      lookupKey cert.helpers g.labelPrefix = some gc) :
    u = 0 ∧ g = p.entry ∨ u ≠ 0 ∧ g ∈ p.helpers.toList := by
  rcases hHas with ⟨rfl, _⟩ | ⟨i, rfl, hGet, _⟩
  · exact Or.inl ⟨rfl, by cases hFu; rfl⟩
  · exact Or.inr ⟨Nat.succ_ne_zero i, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hGet)⟩
private abbrev BlocksSoundWith {σ : Type} (acc : SpillCheckOps) (fcert : FrameLayoutCert)
    (x : Input) (cert : SpillProgCert) (p : Program) (sys : IRSyscallSem σ)
    (walk? : Option SpillWalkSpec) (fuel : Nat) : Prop :=
  ∀ u d hf hfc bid entryEnv ir env rv mem' env' k?,
    d ≤ fcert.maxDepth → u ∈ reachNodesAtDepth p d → funcOfNode p u = some hf →
    (u = 0 ∧ hfc = cert.entry ∨ ∃ i, u = i + 1 ∧ p.helpers[i]? = some hf ∧
      lookupKey cert.helpers hf.labelPrefix = some hfc) →
    ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d →
    lookupKey hfc.blocks bid = some entryEnv →
    SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo entryEnv ir walk?
      (!cert.useAccWalk || bid ∈ computeWalkCleanBlocks acc cert u
        (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
        (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2 hfc hf)
      (if cert.useAccWalk && hfc.summary.fixesWalkIdx then k? else none) →
    (cert.useAccWalk = true → hfc.summary.fixesWalkIdx = true → k?.isSome = true) →
    Room fcert.maxDepth cert.allocLo ir.mem ((needOf cert.need u hf).getD bid 0) →
    firstResult (evalIRProgBlocks p sys hf fuel bid ir env) = some (rv, mem', env') →
    RetModelsOpt walk? (ir.stackPtr.toNat : Int) cert.frameLo hfc.summary.calleeRetVal rv ir.mem mem'
      hfc.summary.entryClean hfc.summary.preservesAccClean k?
      hf.params hfc.nonDupParamsEq0 ir.vregs hfc.acc0NonDupEq0 ∧
    WordModels walk? (ir.stackPtr.toNat : Int) cert.frameLo hfc.summary rv
      (wordResult (evalIRProgBlocks p sys hf fuel bid ir env)) ∧
    Grew cert.allocLo ir.mem mem' ((needOf cert.need u hf).getD bid 0)
private theorem call_condNonDup_of_ret {cert : SpillProgCert} {walk? : Option SpillWalkSpec}
    {sp frameLo : Int} {hf : Func} {hfc : SpillFuncCert} {dst? : Option VReg}
    {fnLabel : String} {args : Array VReg} {ir : IRState} {rv : UInt64} {mem' : Ptr → UInt8}
    {kCal? : Option Nat}
    (hWalk : walk?.isSome = cert.useAccWalk)
    (hLookFn : lookupKey cert.helpers fnLabel = some hfc)
    (hSz : hf.params.size = args.size)
    (hNodup : (!cert.useAccWalk || hfc.nonDupParamsEq0.isEmpty || listNodup hf.params.toList) = true)
    (hRet : RetModelsOpt walk? sp frameLo hfc.summary.calleeRetVal rv ir.mem mem'
      hfc.summary.entryClean hfc.summary.preservesAccClean kCal? hf.params hfc.nonDupParamsEq0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes).vregs hfc.acc0NonDupEq0) :
    CondNonDupModels walk? (retState ir dst? rv mem')
      (lastCallCondNonDup cert [.call dst? fnLabel args]) := by
  cases walk? with
  | none => trivial
  | some ws =>
    have hUW : cert.useAccWalk = true := hWalk.symm
    cases dst? with
    | none => trivial
    | some d0 =>
      simp only [lastCallCondNonDup, mkCondNonDup, List.getLast?_singleton, hLookFn]
      split
      · trivial
      · intro hRv0
        have hD0 : (retState ir (some d0) rv mem').vregs d0 = rv := by simp [retState, IRState.setVReg]
        rw [hD0] at hRv0
        refine ⟨fun r hr => ?_, fun hA0 => (hRet.2.2 hRv0).2 hA0⟩
        obtain ⟨i, hiMem, hFilt⟩ := List.mem_filterMap.mp hr
        cases hArg : args[i]? with
        | none => simp [hArg] at hFilt
        | some r0 =>
          simp only [hArg] at hFilt
          split at hFilt
          · rename_i hNeD
            cases hFilt
            have hNeD' : r ≠ d0 := bne_iff_ne.mp hNeD
            have hVR : (retState ir (some d0) rv mem').vregs r = ir.vregs r :=
              IRState.setVReg_ne _ _ _ _ hNeD'
            rw [hVR]
            have hILt : i < args.size := by
              cases Nat.lt_or_ge i args.size with
              | inl h => exact h
              | inr h => simp [Array.getElem?_eq_none h] at hArg
            have hILtP : i < hf.params.size := hSz ▸ hILt
            have hP : hf.params[i]? = some (hf.params[i]'hILtP) := Array.getElem?_eq_getElem hILtP
            have hNd := (hRet.2.2 hRv0).1 i hiMem _ hP
            have hNeEmp : hfc.nonDupParamsEq0.isEmpty = false := by
              cases hE : hfc.nonDupParamsEq0 with
              | nil => simp [hE] at hiMem
              | cons _ _ => rfl
            have hListNodup : listNodup hf.params.toList = true := by
              simp only [hUW, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hNodup
              exact hNodup.resolve_left (by simp [hNeEmp])
            have hVArg : (args.toList.map ir.vregs)[i]? = some (ir.vregs r) := by
              rw [List.getElem?_map, Array.getElem?_toList, hArg]
              rfl
            have hPList : hf.params.toList[i]? = some (hf.params[i]'hILtP) := by
              rw [Array.getElem?_toList]
              exact hP
            have hCalEq := bindParallelVals_vregs_getElem (st := IRState.mk (fun _ => 0) ir.mem
              (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes) hListNodup hPList hVArg
            simpa [initFuncIRState, hCalEq] using hNd
          · cases hFilt
private theorem calIr_stackPtr {ir : IRState} {x : Input} {d : Nat}
    (hSpD : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d) (hf args mem roB ro) :
    (initFuncIRState hf args mem (ir.stackPtr + 4096) roB ro).stackPtr = ir.stackPtr + 4096 ∧
    (initFuncIRState hf args mem (ir.stackPtr + 4096) roB ro).stackPtr =
      x.initStackSp + 4096 * UInt64.ofNat (d + 1) := by
  have h0 : (initFuncIRState hf args mem (ir.stackPtr + 4096) roB ro).stackPtr = ir.stackPtr + 4096 :=
    initFuncIRState_stackPtr ..
  exact ⟨h0, by
    rw [h0, hSpD]
    exact stackPtr_step x.initStackSp d⟩
private theorem call_ret_env_sound {σ : Type} {acc fcert cert p} {x : Input}
    {sys : IRSyscallSem σ} {walk? : Option SpillWalkSpec} {fuel u d : Nat} {spLo spHi : Int} {sa : Nat}
    {f : Func} {b : Block}
    {preSt postSt : SpillEnv × List (Int × Int) × Bool} {dst? : Option VReg} {fnLabel : String}
    {args : Array VReg} {ir : IRState} {env : σ} {hf : Func} {rv : UInt64} {mem' : Ptr → UInt8} {env' : σ}
    {k? : Option Nat}
    (hWalk : walk?.isSome = cert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (hBlocks : BlocksSoundWith acc fcert x cert p sys walk? fuel)
    (hu : u ∈ reachNodesAtDepth p d) (hFu : funcOfNode p u = some f)
    (hb : b ∈ f.blocks.toList) (hs : CallsIn b fnLabel)
    (hSpD : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir walk? preSt.2.2 k?)
    (hStep : stepSpillStmtWith acc cert u spLo spHi sa preSt (.call dst? fnLabel args) = some postSt)
    (hFind : findHelper? p.helpers.toList fnLabel = some hf)
    (hCall : firstResult (evalIRProgBlocks p sys hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes)
      env) = some (rv, mem', env'))
    (hRoom : Room fcert.maxDepth cert.allocLo ir.mem ((needOf cert.need 1 hf).getD 0 0)) :
    SpillEnvModels ((retState ir dst? rv mem').stackPtr.toNat : Int) cert.frameLo postSt.1
      (retState ir dst? rv mem') walk? postSt.2.2 k? ∧
    (retState ir dst? rv mem').stackPtr = ir.stackPtr ∧
    CondNonDupModels walk? (retState ir dst? rv mem')
      (lastCallCondNonDup cert [.call dst? fnLabel args]) ∧
    (∀ hfc, lookupKey cert.helpers fnLabel = some hfc →
      WordModels walk? ((ir.stackPtr.toNat : Int) + 4096) cert.frameLo hfc.summary rv
        (wordResult (evalIRProgBlocks p sys hf fuel 0
          (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes)
          env))) ∧
    Grew cert.allocLo ir.mem mem' ((needOf cert.need 1 hf).getD 0 0) := by
  obtain ⟨idx, hfc, e0, _, hGet, _, hRV, hd1, hLook, hBlk0,
      _, _, _, _, _, _, hCont, hSum, _, _, _, _, hParamsEq, hNodup, _, _, _⟩ :=
    stepSpillStmtWith_call_sound walk? hWalk hLay hProg hSpHi hu hFu hb hs hSpD hLo hHi hPre hStep hFind
  refine hCont _ fun kCal? hKSome hCM hRF => ?_
  let calIr := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
    ir.rodataBase ir.rodataBytes
  have ⟨hCalSp0, hCalSp⟩ := calIr_stackPtr hSpD hf (args.toList.map ir.vregs) ir.mem
    ir.rodataBase ir.rodataBytes
  have hCalMem : calIr.mem = ir.mem := bindParallelVals_mem ..
  have hB := hBlocks (idx + 1) (d + 1) hf hfc 0 e0 calIr env rv mem' env' kCal?
    hd1 hRV hGet (Or.inr ⟨idx, rfl, hGet, hLook⟩) hCalSp hBlk0 (hCalSp0.symm ▸ hCM) hKSome (hCalMem ▸ hRoom) hCall
  rw [hCalSp0, hCalMem] at hB
  have hRet := hRF rv mem' hB.1
  have hSpRet := (retState_fields ir dst? rv mem').1
  have hLblEq : hf.labelPrefix = fnLabel :=
    beq_iff_eq.mp (List.find?_some (p := fun (h : Func) => h.labelPrefix == fnLabel) hFind)
  have hSz : hf.params.size = args.size := by
    simp only [checkSpillCallSummary, Bool.and_eq_true, beq_iff_eq] at hSum
    exact hParamsEq ▸ hSum.1.1.1
  refine ⟨hSpRet ▸ hRet, hSpRet, call_condNonDup_of_ret hWalk (hLblEq ▸ hLook) hSz hNodup hB.1,
    fun hfc' hLk => ?_, hB.2.2⟩
  cases Option.some.inj ((hLblEq ▸ hLook : lookupKey cert.helpers fnLabel = some hfc).symm.trans hLk)
  have hInt : ((ir.stackPtr + 4096).toNat : Int) = (ir.stackPtr.toNat : Int) + 4096 := by
    have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h1 : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := hSpD ▸ sp_4096_toNat (by omega)
    have h2 : (ir.stackPtr + 4096).toNat = x.initStackSp.toNat + 4096 * (d + 1) := by
      rw [hSpD, stackPtr_step]
      exact sp_4096_toNat (by omega)
    omega
  exact hInt ▸ hB.2.1
private theorem evalIRProgStmts_spill_step_with {acc : SpillCheckOps} {fcert cert p} {x : Input}
    {walk? : Option SpillWalkSpec} {fuel : Nat}
    (hWalk : walk?.isSome = cert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (hBlocksIH : BlocksSoundWith acc fcert x cert p CompileProofs.solanaSyscallSem walk? fuel)
    {u d : Nat} {f : Func} {b : Block} (hu : u ∈ reachNodesAtDepth p d) (hFu : funcOfNode p u = some f)
    (hb : b ∈ f.blocks.toList) {spLo spHi : Int} {ss : List Stmt} (hSub : ∀ s ∈ ss, s ∈ b.stmts.toList)
    {preSt postSt : SpillEnv × List (Int × Int) × Bool} {ir ir' : IRState} {env env' : Host}
    {k? : Option Nat}
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hSpD : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hRun : runSpillStmtsWith acc cert u spLo spHi f.stackAllocBytes preSt ss = some postSt)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir walk? preSt.2.2 k?)
    (hEval : evalIRProgBlocks.evalIRProgStmts p CompileProofs.solanaSyscallSem fuel ss ir env = some (ir', env'))
    (hFits : Fits p cert.need fcert.maxDepth cert.allocLo ir.mem ss) :
    SpillEnvModels (ir'.stackPtr.toNat : Int) cert.frameLo postSt.1 ir' walk? postSt.2.2 k? ∧
    ir'.stackPtr = ir.stackPtr ∧
    CondNonDupModels walk? ir' (lastCallCondNonDup cert ss) ∧
    CondWordModels walk? (ir'.stackPtr.toNat : Int) cert.frameLo ir' (lastCallCondWord cert ss) ∧
    Grew cert.allocLo ir.mem ir'.mem (bytesOf cert.need ss) := by
  have facts := checkSpillProgWith_allocFacts hProg
  induction ss generalizing preSt ir env with
  | nil => rw [evalIRProgStmts_nil] at hEval
           cases hEval
           refine ⟨Option.some.inj hRun ▸ hPre, rfl, ?_, trivial, fun _ => Nat.le_add_right _ _⟩
           cases walk?
           all_goals trivial
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at hEval
    obtain ⟨midSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have hTail : ∀ t ∈ rest, t ∈ b.stmts.toList := fun t ht => hSub t (List.mem_cons_of_mem _ ht)
    cases s with
    | syscall dst sym args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i rv1 mem1 env1 hSys
      have hRest' := stepSpillStmtWith_syscall hStep hRest
      have hSpRet := (retState_fields ir dst rv1 mem1).1
      have hMemRet : (retState ir dst rv1 mem1).mem = mem1 := (retState_fields ir dst rv1 mem1).2.2.2
      obtain ⟨hFits', hLe⟩ := hFits.host (mem' := mem1) fun some =>
        syscall_keeps_of_env hHi hPre hStep some hSys
      have hIH := ih hTail (hSpRet ▸ hLo) (hSpRet ▸ hHi) (hSpRet.trans hSpD) hRest'
        (hSpRet ▸ spillEnvModels_syscall_walk hWalk hHi hPre hSys) hEval (hMemRet.symm ▸ hFits')
      have hGrew := Grew.after hLe (hMemRet ▸ hIH.2.2.2.2)
      refine ⟨hIH.1, hIH.2.1.trans hSpRet, ?_⟩
      cases rest with
      | nil =>
        refine ⟨?_, trivial, hGrew⟩
        cases walk?
        all_goals trivial
      | cons _ _ => exact ⟨hIH.2.2.1, hIH.2.2.2.1, hGrew⟩
    | call dst fnLabel args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i hf hFind
      split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      rename_i rv mem' env1 hCall
      obtain ⟨hRet, hSpRet, hCND1, _, hCalG⟩ := call_ret_env_sound hWalk hLay hSpHi hProg hBlocksIH hu hFu hb
        (callsIn_call (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi hPre
        (by simpa only [stepSpillStmtWith] using hStep) hFind (by rw [hCall]; rfl)
        (hFits.enter (i := 0) rfl hFind)
      obtain ⟨hFits', hLe⟩ := hFits.back (i := 0) rfl hFind hCalG
      have hMemRet : (retState ir dst rv mem').mem = mem' := (retState_fields ir dst rv mem').2.2.2
      have hIH := ih hTail (hSpRet ▸ hLo) (hSpRet ▸ hHi) (hSpRet.trans hSpD) hRest hRet hEval (hMemRet.symm ▸ hFits')
      have hGrew := Grew.after hLe (hMemRet ▸ hIH.2.2.2.2)
      refine ⟨hIH.1, hIH.2.1.trans hSpRet, ?_⟩
      cases rest with
      | nil =>
        rw [evalIRProgStmts_nil] at hEval
        cases hEval
        exact ⟨hCND1, trivial, hGrew⟩
      | cons _ _ => exact ⟨hIH.2.2.1, hIH.2.2.2.1, hGrew⟩
    | callTagWord t w fnLabel args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i hf hFind
      split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      rename_i a1 b1 mem' env1 hCall
      obtain ⟨mid0, hfc, hCallStep, hLook, rfl⟩ := stepSpillStmtWith_callTagWord_inv hStep
      obtain ⟨hMid, hSpRet, _, hWd, hCalG⟩ := call_ret_env_sound hWalk hLay hSpHi hProg hBlocksIH hu hFu hb
        (callsIn_callTagWord (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi hPre
        (by simpa only [stepSpillStmtWith] using hCallStep) hFind (by rw [hCall]; rfl)
        (hFits.enter (i := 0) rfl hFind)
      obtain ⟨hFits', hLe⟩ := hFits.back (i := 0) rfl hFind hCalG
      have hWM := hWd hfc hLook
      rw [hCall] at hWM
      obtain ⟨hAfter, hCW⟩ := tagWord_after (args := args) (t := t) (w := w) hWalk hLook hMid hWM
      have hSpW : (((ir.setMem mem').setVReg t a1).setVReg w b1).stackPtr = ir.stackPtr := hSpRet
      have hIH := ih hTail (hSpW ▸ hLo) (hSpW ▸ hHi) (hSpW.trans hSpD) hRest (hSpW ▸ hAfter) hEval hFits'
      have hGrew := Grew.after hLe (show Grew cert.allocLo mem' ir'.mem (bytesOf cert.need rest) from
        hIH.2.2.2.2)
      refine ⟨hIH.1, hIH.2.1.trans hSpW, ?_⟩
      cases rest with
      | nil =>
        rw [evalIRProgStmts_nil] at hEval
        cases hEval
        refine ⟨?_, hSpW ▸ hCW, hGrew⟩
        cases walk?
        all_goals trivial
      | cons _ _ => exact ⟨hIH.2.2.1, hIH.2.2.2.1, hGrew⟩
    | _ =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i ir1 hS
      have ⟨hChk, _, _, hCleanEq⟩ := stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hStep
      have hSp1 := evalIRStmt_sp _ ir ir1 hS
      obtain ⟨hFits', hLe⟩ := hFits.plain (plain_keeps hLo hHi hStep hPre hS) hS
      have hIH := ih hTail (hSp1 ▸ hLo) (hSp1 ▸ hHi) (hSp1.trans hSpD) hRest
        (hSp1 ▸ hCleanEq ▸ spillTransferRange_sound_walk (ir.stackPtr.toNat : Int) spLo spHi cert.frameLo
          f.stackAllocBytes preSt.1 midSt.1 _ ir ir1 walk? cert.useAccWalk preSt.2.2 k? hWalk hLo hHi
          hPre hS cert.allocLo (hFits.room facts) hChk) hEval hFits'
      have hGrew := Grew.after hLe hIH.2.2.2.2
      refine ⟨hIH.1, hIH.2.1.trans hSp1, ?_⟩
      cases rest with
      | nil =>
        refine ⟨?_, trivial, hGrew⟩
        cases walk?
        all_goals trivial
      | cons _ _ => exact ⟨hIH.2.2.1, hIH.2.2.2.1, hGrew⟩
private theorem evalIRStmt_preserve_accMem {ws : SpillWalkSpec} {spLo spHi frameLo : Int} {sa : Nat}
    {preEnv postEnv : SpillEnv} {s : Stmt} {ir ir1 : IRState}
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo preEnv ir (some ws) false)
    (hInMem : ∀ a : UInt64, IsWalkHeaderByte ws a → ir.mem a = ws.initMem a)
    (hS : evalIRStmt s ir = some ir1)
    {lo : Option Int}
    (hChk : checkSpillStmtRange spLo spHi frameLo sa preEnv postEnv s true false lo = true)
    (hClean : spillStmtClean spLo spHi preEnv s true = true) :
    ∀ a : UInt64, IsWalkHeaderByte ws a → ir1.mem a = ws.initMem a := by
  obtain ⟨hSp0, _, hEx0, k0, _, hk0, hRegs0⟩ := hPre
  have hPreT : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo preEnv ir (some ws) true :=
    ⟨hSp0, fun _ => hInMem, hEx0, k0, trivial, hk0, hRegs0⟩
  cases s with
  | store sz b o v | storeImm sz b o imm =>
    have hMT := spillTransferRange_sound_walk (ir.stackPtr.toNat : Int) spLo spHi frameLo sa
      preEnv postEnv _ ir ir1 (some ws) true true none rfl hLo hHi hPreT hS lo (fun _ _ _ h => by cases h)
      (by simpa [checkSpillStmtRange, spillStmtEnvRange] using hChk)
    exact hMT.2.1 (by simpa [spillStmtClean] using hClean)
  | storeStack sz o v | storeStackImm sz o imm =>
    have hMT := spillTransferRange_sound_walk (ir.stackPtr.toNat : Int) spLo spHi frameLo sa
      preEnv postEnv _ ir ir1 (some ws) true true none rfl hLo hHi hPreT hS lo (fun _ _ _ h => by cases h)
      (by simpa [checkSpillStmtRange, spillStmtEnvRange] using hChk)
    exact hMT.2.1 rfl
  | alloc d size =>
    intro a ha
    have low : stackCell.toNat + 8 ≤ a.toNat := by
      have := ha.ge_accLo
      have cell : stackCell.toNat = 8590196728 := by decide
      have lo : ACC_MEM_LO.toNat = 0x400000000 := by decide
      omega
    refine (evalIRStmt_alloc_mem_above hS a low).trans (hInMem a ha)
  | syscall _ _ _ | call _ _ _ => cases hS
  | callTagWord _ _ _ _ => cases hS
  | binOp _ _ _ _ | binImm _ _ _ _ =>
    simp only [evalIRStmt] at hS
    split at hS
    · cases hS
    · split at hS
      · cases hS
      · cases hS
        exact hInMem
  | _ =>
    simp only [evalIRStmt, Option.some.injEq] at hS
    subst hS
    exact hInMem
private theorem evalIRProgStmts_preserve_accMem {acc : SpillCheckOps} {fcert cert p} {x : Input}
    {ws : SpillWalkSpec} {fuel : Nat}
    (hUW : cert.useAccWalk = true)
    (hLay : checkFrameLayout fcert p = true)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (hBlocksIH : BlocksSoundWith acc fcert x cert p CompileProofs.solanaSyscallSem (some ws) fuel)
    {u d : Nat} {f : Func} {b : Block} (hu : u ∈ reachNodesAtDepth p d) (hFu : funcOfNode p u = some f)
    (hb : b ∈ f.blocks.toList) {spLo spHi : Int} {ss : List Stmt} (hSub : ∀ s ∈ ss, s ∈ b.stmts.toList)
    {preSt postSt : SpillEnv × List (Int × Int) × Bool} {ir ir' : IRState} {env env' : Host}
    (hPreC : preSt.2.2 = false)
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hSpD : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hRun : runSpillStmtsWith acc cert u spLo spHi f.stackAllocBytes preSt ss = some postSt)
    (hPres : stmtsPreserveClean acc cert u spLo spHi f.stackAllocBytes (preSt.1, preSt.2.1) ss = true)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir (some ws) false)
    (hInMem : ∀ a : UInt64, IsWalkHeaderByte ws a → ir.mem a = ws.initMem a)
    (hEval : evalIRProgBlocks.evalIRProgStmts p CompileProofs.solanaSyscallSem fuel ss ir env = some (ir', env'))
    (hFits : Fits p cert.need fcert.maxDepth cert.allocLo ir.mem ss) :
    ∀ a : UInt64, IsWalkHeaderByte ws a → ir'.mem a = ws.initMem a := by
  have facts := checkSpillProgWith_allocFacts hProg
  induction ss generalizing preSt ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at hEval
    cases hEval
    exact hInMem
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at hEval
    obtain ⟨midSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have hTail : ∀ t ∈ rest, t ∈ b.stmts.toList := fun t ht => hSub t (List.mem_cons_of_mem _ ht)
    have hEqPre : (preSt.1, preSt.2.1, false) = preSt := by
      rcases preSt with ⟨e, w, c⟩
      dsimp only at hPreC
      subst hPreC
      rfl
    cases s with
    | syscall dst sym args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i rv1 mem1 env1 hSys
      simp only [stmtsPreserveClean, hEqPre, hStep, Bool.and_eq_true] at hPres
      have hMidC : midSt.2.2 = false := by
        simp only [stepSpillStmtWith] at hStep
        split at hStep
        · rw [← Option.some.inj hStep]
          simp [hPreC, spillStmtClean]
        · cases hStep
      have hSpRet := (retState_fields ir dst rv1 mem1).1
      have hMemRet : (retState ir dst rv1 mem1).mem = mem1 := (retState_fields ir dst rv1 mem1).2.2.2
      have hMidMod : SpillEnvModels ((retState ir dst rv1 mem1).stackPtr.toNat : Int) cert.frameLo
          midSt.1 (retState ir dst rv1 mem1) (some ws) false := by
        have hStepEq : midSt.1 = syscallPostEnv cert.useAccWalk preSt.1 dst := by
          simp only [stepSpillStmtWith] at hStep
          split at hStep
          · rw [← Option.some.inj hStep]
          · cases hStep
        have hModS := spillEnvModels_syscall_walk (spLo := spLo) (dst? := dst)
          (by simpa using hUW.symm) hHi (hPreC ▸ hPre) hSys
        have hCleanF : (if cert.useAccWalk then spillStmtClean spLo spHi preSt.1 (.syscall dst sym args) preSt.2.2
            else preSt.2.2) = false := by
          simp [hUW, hPreC, spillStmtClean]
        rw [hCleanF] at hModS
        exact hSpRet ▸ hStepEq ▸ hModS
      have hMem1 : ∀ a : UInt64, IsWalkHeaderByte ws a → (retState ir dst rv1 mem1).mem a = ws.initMem a := by
        intro a ha
        obtain ⟨_, _, _, k0, _, _, hRegs0⟩ := hPre
        have hSysPres : syscallPreservesAccClean spHi preSt.1 sym args = true := by
          simpa [spillStmtClean] using hPres.1
        rw [hMemRet, solanaSyscallSem_preserves_accMem hHi hRegs0 hSysPres hSys a ha.ge_accLo]
        exact hInMem a ha
      obtain ⟨hFits', _⟩ := hFits.host (mem' := mem1) fun some =>
        syscall_keeps_of_env hHi hPre hStep some hSys
      exact ih hTail hMidC (hSpRet ▸ hLo) (hSpRet ▸ hHi) (hSpRet.trans hSpD) hRest hPres.2 hMidMod hMem1 hEval
        (hMemRet.symm ▸ hFits')
    | call dst fnLabel args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i hf hFind
      split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      rename_i rv mem' env1 hCall
      simp only [stmtsPreserveClean, hEqPre, hStep] at hPres
      cases hLook : lookupKey cert.helpers fnLabel with
      | none =>
        rw [hLook] at hPres
        exact Bool.noConfusion hPres
      | some hfc =>
        rw [hLook] at hPres
        simp only [Bool.and_eq_true] at hPres
        have hMidC : midSt.2.2 = false := by
          simp only [stepSpillStmtWith, stepSpillCallWith, hLook] at hStep
          split at hStep
          all_goals try contradiction
          cases hStep
          simp [hUW, hPres.1, hPreC]
        obtain ⟨idx, hfc', e0, _, hGet, _, hRV, hd1, hLook', hBlk0,
            _, _, _, _, _, _, hCont, _, _, _, _, _, _, _, _, _, _⟩ :=
          stepSpillStmtWith_call_sound (some ws) (by simpa using hUW.symm) hLay hProg hSpHi hu hFu hb
            (callsIn_call (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi (hPreC ▸ hPre)
            (by simpa only [stepSpillStmtWith] using hStep) hFind
        have hLblEq : hf.labelPrefix = fnLabel := findHelper?_lbl hFind
        have hEqHfc : hfc' = hfc := Option.some.inj (hLook'.symm.trans (hLblEq ▸ hLook))
        subst hEqHfc
        have hRetMem : ∀ a : UInt64, IsWalkHeaderByte ws a → mem' a = ws.initMem a := by
          refine hCont _ fun kCal? hKSome hCM _ => ?_
          let calIr := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
            ir.rodataBase ir.rodataBytes
          have ⟨hCalSp0, hCalSp⟩ := calIr_stackPtr hSpD hf (args.toList.map ir.vregs) ir.mem
            ir.rodataBase ir.rodataBytes
          have hCalMem : calIr.mem = ir.mem := bindParallelVals_mem ..
          have hRet := hBlocksIH (idx + 1) (d + 1) hf hfc' 0 e0 calIr env rv mem' env1 kCal?
            hd1 hRV hGet (Or.inr ⟨idx, rfl, hGet, hLook'⟩) hCalSp hBlk0 (hCalSp0.symm ▸ hCM) hKSome (hCalMem ▸ hFits.enter (i := 0) rfl hFind) (by rw [hCall]; rfl)
          exact hRet.1.1 hPres.1 (Or.inr (hCalMem ▸ hInMem))
        obtain ⟨hMidMod, hSpRet, _, _, hCalG⟩ := call_ret_env_sound (by simpa using hUW.symm) hLay hSpHi hProg
          hBlocksIH hu hFu hb (callsIn_call (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi (hPreC ▸ hPre)
          (by simpa only [stepSpillStmtWith] using hStep) hFind (by rw [hCall]; rfl)
          (hFits.enter (i := 0) rfl hFind)
        obtain ⟨hFits', _⟩ := hFits.back (i := 0) rfl hFind hCalG
        have hMemR : (retState ir dst rv mem').mem = mem' := (retState_fields ir dst rv mem').2.2.2
        have hMemRet : ∀ a : UInt64, IsWalkHeaderByte ws a → (retState ir dst rv mem').mem a = ws.initMem a := by
          cases dst
          all_goals exact hRetMem
        exact ih hTail hMidC (hSpRet ▸ hLo) (hSpRet ▸ hHi) (hSpRet.trans hSpD) hRest hPres.2
          (hMidC ▸ hMidMod) hMemRet hEval (hMemR.symm ▸ hFits')
    | callTagWord t w fnLabel args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i hf hFind
      split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      rename_i rv b1 mem' env1 hCall
      obtain ⟨mid0, hfcW, hCallStep, hLookW, rfl⟩ := stepSpillStmtWith_callTagWord_inv hStep
      simp only [stmtsPreserveClean, hEqPre, hStep] at hPres
      cases hLook : lookupKey cert.helpers fnLabel with
      | none =>
        rw [hLook] at hPres
        exact Bool.noConfusion hPres
      | some hfc =>
        rw [hLook] at hPres
        simp only [Bool.and_eq_true] at hPres
        have hMidC : mid0.2.2 = false := by
          simp only [stepSpillStmtWith, stepSpillCallWith, hLook] at hCallStep
          split at hCallStep
          all_goals try contradiction
          cases hCallStep
          simp [hUW, hPres.1, hPreC]
        obtain ⟨idx, hfc', e0, _, hGet, _, hRV, hd1, hLook', hBlk0,
            _, _, _, _, _, _, hCont, _, _, _, _, _, _, _, _, _, _⟩ :=
          stepSpillStmtWith_call_sound (some ws) (by simpa using hUW.symm) hLay hProg hSpHi hu hFu hb
            (callsIn_callTagWord (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi (hPreC ▸ hPre)
            (by simpa only [stepSpillStmtWith] using hCallStep) hFind
        have hLblEq : hf.labelPrefix = fnLabel := findHelper?_lbl hFind
        have hEqHfc : hfc' = hfc := Option.some.inj (hLook'.symm.trans (hLblEq ▸ hLook))
        subst hEqHfc
        have hRetMem : ∀ a : UInt64, IsWalkHeaderByte ws a → mem' a = ws.initMem a := by
          refine hCont _ fun kCal? hKSome hCM _ => ?_
          let calIr := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
            ir.rodataBase ir.rodataBytes
          have ⟨hCalSp0, hCalSp⟩ := calIr_stackPtr hSpD hf (args.toList.map ir.vregs) ir.mem
            ir.rodataBase ir.rodataBytes
          have hCalMem : calIr.mem = ir.mem := bindParallelVals_mem ..
          have hRet := hBlocksIH (idx + 1) (d + 1) hf hfc' 0 e0 calIr env rv mem' env1 kCal?
            hd1 hRV hGet (Or.inr ⟨idx, rfl, hGet, hLook'⟩) hCalSp hBlk0 (hCalSp0.symm ▸ hCM) hKSome (hCalMem ▸ hFits.enter (i := 0) rfl hFind) (by rw [hCall]; rfl)
          exact hRet.1.1 hPres.1 (Or.inr (hCalMem ▸ hInMem))
        obtain ⟨hMidMod, hSpRet, _, hWd, hCalG⟩ := call_ret_env_sound (by simpa using hUW.symm) hLay hSpHi hProg
          hBlocksIH hu hFu hb (callsIn_callTagWord (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi (hPreC ▸ hPre)
          (by simpa only [stepSpillStmtWith] using hCallStep) hFind (by rw [hCall]; rfl)
          (hFits.enter (i := 0) rfl hFind)
        obtain ⟨hFits', _⟩ := hFits.back (i := 0) rfl hFind hCalG
        have hWM := hWd hfcW hLookW
        rw [hCall] at hWM
        have hAfter := (tagWord_after (args := args) (t := t) (w := w) (by simpa using hUW.symm) hLookW hMidMod hWM).1
        have hSpW : (((ir.setMem mem').setVReg t rv).setVReg w b1).stackPtr = ir.stackPtr := hSpRet
        exact ih (preSt := (mid0.1.set w (callSiteWordVal cert.useAccWalk hfcW.summary.calleeRetWord 4096),
            mid0.2.1, mid0.2.2)) hTail hMidC (hSpW ▸ hLo) (hSpW ▸ hHi) (hSpW.trans hSpD) hRest hPres.2
          (hMidC ▸ hSpW ▸ hAfter) hRetMem hEval hFits'
    | _ =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i ir1 hS
      simp only [stmtsPreserveClean, hEqPre, hStep, Bool.and_eq_true] at hPres
      have ⟨hChk, _, _, hCleanEq⟩ := stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hStep
      have hSp1 := evalIRStmt_sp _ ir ir1 hS
      have hMidC : midSt.2.2 = false := by
        rw [hCleanEq, hPreC]
        rfl
      have hMidMod := hSp1 ▸ hMidC ▸ hCleanEq ▸ spillTransferRange_sound_walk (ir.stackPtr.toNat : Int)
        spLo spHi cert.frameLo f.stackAllocBytes preSt.1 midSt.1 _ ir ir1 (some ws) cert.useAccWalk
        preSt.2.2 none (by simpa using hUW.symm) hLo hHi (hPreC ▸ hPre) hS cert.allocLo
        (hFits.room facts) hChk
      obtain ⟨hFits', _⟩ := hFits.plain (plain_keeps hLo hHi hStep hPre hS) hS
      have hMem1 := evalIRStmt_preserve_accMem hLo hHi hPre hInMem hS (hUW ▸ hPreC ▸ hChk) hPres.1
      exact ih hTail hMidC (hSp1 ▸ hLo) (hSp1 ▸ hHi) (hSp1.trans hSpD) hRest hPres.2 hMidMod hMem1 hEval hFits'
private theorem evalIRProgBlocks_spill_sound_with {acc fcert cert p} {x : Input}
    {walk? : Option SpillWalkSpec}
    (hWalk : walk?.isSome = cert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (fuel : Nat) : BlocksSoundWith acc fcert x cert p CompileProofs.solanaSyscallSem walk? fuel := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEval
            unfold evalIRProgBlocks at hEval
            cases hEval
  | succ fuel ih =>
    intro u d hf hfc bid entryEnv ir env rv mem' env' k? hd hu hFu hHas hSpD hBlkEnv hMod hKSome hRoom hEval
    have facts := checkSpillProgWith_allocFacts hProg
    have node := node_of_has hFu hHas
    unfold evalIRProgBlocks at hEval ⊢
    cases hFind : findBlock? hf.blocks.toList bid with
    | none => rw [hFind] at hEval; cases hEval
    | some blk => ?_
    rw [hFind] at hEval
    dsimp only at hEval ⊢
    cases hStmts : evalIRProgBlocks.evalIRProgStmts p CompileProofs.solanaSyscallSem fuel blk.stmts.toList ir env with
    | none => rw [hStmts] at hEval; cases hEval
    | some res => ?_
    obtain ⟨ir1, env1⟩ := res
    rw [hStmts] at hEval
    dsimp only at hEval ⊢
    have hFuncH := checkSpillProgWith_at hProg hd hu hFu hHas
    have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := hSpD ▸ sp_4096_toNat (by omega)
    have hBd := nodeSpBounds_mem (initStackSp := x.initStackSp.toNat) (depthsOfNode_mem hd hu)
    obtain ⟨_, exitSt, hRun, hTermChk, _⟩ := checkSpillBlockWith_at hFuncH hFind hBlkEnv
    obtain ⟨hFits, hNeed⟩ := hRoom.block facts node hFind
    have ⟨hExitMod, hSp1, hExitCND, hExitCW, hBody⟩ := evalIRProgStmts_spill_step_with hWalk hLay hSpHi hProg ih hu hFu
      (List.mem_of_find?_eq_some hFind) (fun _ h => h) (hSpNat ▸ hBd.1) (hSpNat ▸ hBd.2) hSpD
      hRun hMod hStmts hFits
    have hOut : Grew cert.allocLo ir.mem ir1.mem ((needOf cert.need u hf).getD bid 0) := fun some => by
      have := hBody some
      have := hNeed some
      omega
    have hFuncParts := checkSpillFuncWith_parts hFuncH
    have hPresParam : ∀ i ∈ hfc.nonDupParamsEq0, ∀ p, hf.params[i]? = some p →
        cert.useAccWalk = true → funcPreservesVReg hf p = true := fun i hiMem p hP hUW => by
      have hNdF := hFuncParts.2.2.2.2.2.2.2
      simp only [hUW, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hNdF
      rcases hNdF with hEmp | ⟨_, hAll⟩
      · rw [List.isEmpty_iff.mp hEmp] at hiMem
        cases hiMem
      · simp only [List.all_eq_true] at hAll
        have hI := hAll i hiMem
        simpa [hP] using hI
    have hExit : ∀ rvReg, checkSpillRet hfc exitSt cert.useAccWalk rvReg = true →
        RetModelsOpt walk? (ir.stackPtr.toNat : Int) cert.frameLo hfc.summary.calleeRetVal (ir1.vregs rvReg) ir.mem
          ir1.mem hfc.summary.entryClean hfc.summary.preservesAccClean k? hf.params hfc.nonDupParamsEq0 ir.vregs
          hfc.acc0NonDupEq0 := by
      intro rvReg hTermChk
      simp only [checkSpillRet, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hTermChk
      have hLeRet := hTermChk.1.1.1.1.1
      have hCleanRet := hTermChk.1.2
      have hNdRet := hTermChk.2
      cases walk? with
      | none =>
        exact spillVal_le_sound _ _ (exitSt.1.get _) hfc.summary.calleeRetVal (ir1.vregs _)
          hLeRet ((hSp1 ▸ hExitMod).2 _)
      | some ws =>
        have hUW : cert.useAccWalk = true := hWalk.symm
        obtain ⟨hMemRet, _, k, hKEq, hk, hRegs⟩ := (hSp1 ▸ hExitMod).2
        refine ⟨fun hP hInMem a ha => ?_, ⟨k, hk, fun hNF => ?_, spillVal_le_sound_walk ws k _ _ (exitSt.1.get _)
          hfc.summary.calleeRetVal (ir1.vregs _) hLeRet (hRegs _)⟩, fun hRv0 => ?_⟩
        · by_cases hEC : hfc.summary.entryClean = true
          · have hExC : exitSt.2.2 = true := by
              simp [hUW, hP, hEC] at hCleanRet
              exact hCleanRet
            exact hMemRet hExC a ha
          · have hECf : hfc.summary.entryClean = false := Bool.eq_false_iff.mpr hEC
            have hInM : ∀ a : UInt64, IsWalkHeaderByte ws a → ir.mem a = ws.initMem a :=
              hInMem.resolve_left hEC
            have hFuncPres := hFuncParts.2.2.2.2.2.2.1
            simp only [hUW, hP, hECf, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hFuncPres
            obtain ⟨hU0, hFP⟩ := hFuncPres
            simp only [funcPreservesClean, List.all_eq_true] at hFP
            have hBlkPres := hFP blk (List.mem_of_find?_eq_some hFind)
            have hBeq := beq_iff_eq.mp (List.find?_some (p := fun (b : Block) => b.id == bid) hFind)
            rw [hBeq, hBlkEnv] at hBlkPres
            have hInitF : (!cert.useAccWalk || bid ∈ computeWalkCleanBlocks acc cert u
                (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
                (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2 hfc hf) = false := by
              simp [computeWalkCleanBlocks, hUW, hECf, beq_false_of_ne hU0]
            exact evalIRProgStmts_preserve_accMem hUW hLay hSpHi hProg ih hu hFu
              (List.mem_of_find?_eq_some hFind) (fun _ h => h) hInitF (hSpNat ▸ hBd.1) (hSpNat ▸ hBd.2)
              hSpD hRun hBlkPres (spillEnvModels_dropK (hInitF ▸ hMod)) hInM hStmts hFits a ha
        · have hFix : hfc.summary.fixesWalkIdx = true := by
            simp [SpillCallSummary.fixesWalkIdx, hNF]
          obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp (hKSome hUW hFix)
          have hKEq' : k = k0 := by simpa [hUW, hFix, hk0] using hKEq
          rw [hk0, hKEq']
        · have hR := spillRange_modelsWalk (ir.stackPtr.toNat : Int) cert.frameLo _ _ (hRegs rvReg)
          have hZ : ((ir1.vregs rvReg).toNat : Int) = 0 := by simp [hRv0]
          have hBoth : (hfc.nonDupParamsEq0.all fun j => match hfc.summary.calleeParams[j]? with
              | some q => (exitSt.1.get q).isNonDupAcc
              | none => false) = true ∧
              (hfc.acc0NonDupEq0 = false ∨ exitSt.1.hasAcc0NonDup = true) := by
            rcases hNdRet with (hF | hNR) | hA
            · exact absurd hUW (by simp [hF])
            · simp only [decide_eq_false_iff_not] at hNR
              omega
            · exact hA
          refine ⟨fun i hiMem p hP => ?_, fun hA0 => ?_⟩
          · have hAllNd := List.all_eq_true.mp hBoth.1
            have hI := hAllNd i hiMem
            rw [hFuncParts.1, hP] at hI
            have hNd1 := isNonDupAcc_modelsWalk hI (hRegs p)
            have hPresP := hPresParam i hiMem p hP hUW
            simp only [funcPreservesVReg, List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hPresP
            have hBlkPres := (hPresP blk (List.mem_of_find?_eq_some hFind)).2
            have hVeq := evalIRProgStmts_vreg_ne hStmts (fun s hs => of_decide_eq_true (hBlkPres s hs))
            exact hVeq ▸ hNd1
          · exact exitSt.1.hasAcc0NonDup_sound hRegs (hBoth.2.resolve_left (by simp [hA0]))
    cases hTerm : evalIRTerm blk.term ir1 with
    | trap => rw [hTerm] at hEval; cases hEval
    | ret a =>
      rw [hTerm] at hEval
      cases hEval
      cases ht : blk.term
      all_goals rw [ht] at hTerm hTermChk
      all_goals simp only [evalIRTerm] at hTerm
      all_goals try split at hTerm
      all_goals try contradiction
      rename_i rvReg
      cases hTerm
      exact ⟨hExit rvReg (by simpa only [checkSpillTerm] using hTermChk), fun _ h => (by cases h), hOut⟩
    | retTagWord a b =>
      rw [hTerm] at hEval
      cases hEval
      cases ht : blk.term
      all_goals rw [ht] at hTerm hTermChk
      all_goals simp only [evalIRTerm] at hTerm
      all_goals try split at hTerm
      all_goals try contradiction
      rename_i tReg wReg
      cases hTerm
      simp only [checkSpillTerm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hTermChk
      obtain ⟨⟨hChkRet, hLeW⟩, hLe0⟩ := hTermChk
      have hW : ∀ v, SpillVal.le (exitSt.1.get wReg) v = true →
          WordAt walk? (ir.stackPtr.toNat : Int) cert.frameLo v (ir1.vregs wReg) := by
        intro v hLe
        cases walk? with
        | none => exact spillVal_le_sound _ _ (exitSt.1.get _) v (ir1.vregs _) hLe ((hSp1 ▸ hExitMod).2 _)
        | some ws =>
          obtain ⟨_, _, k, _, hk, hRegs⟩ := (hSp1 ▸ hExitMod).2
          exact ⟨k, hk, spillVal_le_sound_walk ws k _ _ (exitSt.1.get _) v (ir1.vregs _) hLe (hRegs _)⟩
      refine ⟨hExit tReg hChkRet, fun bv hb => ?_, hOut⟩
      cases hb
      refine ⟨hW _ hLeW, fun hZ => hW _ (hLe0.resolve_left fun hF => ?_)⟩
      have hR : (spillRange (exitSt.1.get tReg)).1 ≤ ((ir1.vregs tReg).toNat : Int) ∧
          ((ir1.vregs tReg).toNat : Int) ≤ (spillRange (exitSt.1.get tReg)).2 := by
        cases walk? with
        | none => exact spillRange_models (ir.stackPtr.toNat : Int) cert.frameLo _ _ ((hSp1 ▸ hExitMod).2 tReg)
        | some ws =>
          obtain ⟨_, _, _, _, _, hRegs⟩ := (hSp1 ▸ hExitMod).2
          exact spillRange_modelsWalk (ir.stackPtr.toNat : Int) cert.frameLo _ _ (hRegs tReg)
      simp only [decide_eq_false_iff_not] at hF
      rw [hZ] at hR
      exact hF (by simpa using hR)
    | jump tgt args =>
      rw [hTerm] at hEval
      dsimp only at hEval ⊢
      cases hTgt : findBlock? hf.blocks.toList tgt with
      | none => rw [hTgt] at hEval; cases hEval
      | some tb => ?_
      rw [hTgt] at hEval
      dsimp only at hEval ⊢
      by_cases hSz : (args.size == tb.params.size) = true
      case neg => rw [ite_eq_right hSz] at hEval; cases hEval
      rw [ite_eq_left hSz] at hEval ⊢
      obtain ⟨tgtEnv, hTgtEnv, hTgtMod, _⟩ := checkSpillTerm_jump (D := fun _ => False)
        (!hfc.summary.fixesWalkIdx) (if cert.useAccWalk && hfc.summary.fixesWalkIdx then k? else none)
        hWalk hTermChk hExitMod (fun _ _ _ _ _ hF => hF)
        (by
          cases lastCallCondWrites cert
              (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
              (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2
              exitSt.1 blk.stmts.toList with
          | none => trivial
          | some _ => exact ⟨fun _ _ _ _ _ _ hF => hF, fun _ _ _ _ _ _ hF => hF⟩)
        hExitCND hExitCW hTerm hTgt
      have hSpB : (LowerProofs.bindBlockParams tb.params args ir1).stackPtr = ir.stackPtr := by
        simpa [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using hSp1
      have hTgtMod' : SpillEnvModels ((LowerProofs.bindBlockParams tb.params args ir1).stackPtr.toNat : Int)
          cert.frameLo tgtEnv (LowerProofs.bindBlockParams tb.params args ir1) walk?
          (!cert.useAccWalk || tgt ∈ computeWalkCleanBlocks acc cert u
            (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
            (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2 hfc hf)
          (if cert.useAccWalk && hfc.summary.fixesWalkIdx then k? else none) := by
        cases hP : hfc.summary.fixesWalkIdx
        all_goals cases hU : cert.useAccWalk
        all_goals simpa [LowerProofs.bindBlockParams, bindParallelVals_stackPtr, hP, hU] using hTgtMod
      have hBind : (LowerProofs.bindBlockParams tb.params args ir1).mem = ir1.mem := by
        simp [LowerProofs.bindBlockParams, bindParallelVals_mem]
      obtain ⟨hRoom1, le⟩ := hRoom.jump hBody hNeed (AllocBound.jump_target hTerm)
      have hRoomT : Room fcert.maxDepth cert.allocLo (LowerProofs.bindBlockParams tb.params args ir1).mem
          ((needOf cert.need u hf).getD tgt 0) := hBind.symm ▸ hRoom1
      have hRec := hSpB ▸ ih u d hf hfc tgt tgtEnv (LowerProofs.bindBlockParams tb.params args ir1) env1 rv mem' env' k?
        hd hu hFu hHas (hSpB.trans hSpD) hTgtEnv hTgtMod' hKSome hRoomT hEval
      have hGrew : Grew cert.allocLo ir.mem mem' ((needOf cert.need u hf).getD bid 0) :=
        Grew.after le (hBind ▸ hRec.2.2)
      refine ⟨?_, hRec.2.1, hGrew⟩
      replace hRec := hRec.1
      cases walk? with
      | none => exact hRec
      | some ws =>
        have hUW : cert.useAccWalk = true := hWalk.symm
        refine ⟨fun hP hInMem a ha => ?_, hRec.2.1, fun hRv0 => ⟨fun i hiMem p hP => ?_, (hRec.2.2 hRv0).2⟩⟩
        · by_cases hEC : hfc.summary.entryClean = true
          · exact hRec.1 hP (Or.inl hEC) a ha
          · have hECf : hfc.summary.entryClean = false := Bool.eq_false_iff.mpr hEC
            have hInM : ∀ b : UInt64, IsWalkHeaderByte ws b → ir.mem b = ws.initMem b :=
              hInMem.resolve_left hEC
            have hFuncPres := hFuncParts.2.2.2.2.2.2.1
            simp only [hUW, hP, hECf, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hFuncPres
            obtain ⟨hU0, hFP⟩ := hFuncPres
            simp only [funcPreservesClean, List.all_eq_true] at hFP
            have hBlkPres := hFP blk (List.mem_of_find?_eq_some hFind)
            have hBeq := beq_iff_eq.mp (List.find?_some (p := fun (b : Block) => b.id == bid) hFind)
            rw [hBeq, hBlkEnv] at hBlkPres
            have hInitF : (!cert.useAccWalk || bid ∈ computeWalkCleanBlocks acc cert u
                (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
                (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2 hfc hf) = false := by
              simp [computeWalkCleanBlocks, hUW, hECf, beq_false_of_ne hU0]
            have hMem1 := evalIRProgStmts_preserve_accMem hUW hLay hSpHi hProg ih hu hFu
              (List.mem_of_find?_eq_some hFind) (fun _ h => h) hInitF (hSpNat ▸ hBd.1) (hSpNat ▸ hBd.2)
              hSpD hRun hBlkPres (spillEnvModels_dropK (hInitF ▸ hMod)) hInM hStmts hFits
            have hMemB : ∀ b : UInt64, IsWalkHeaderByte ws b →
                (LowerProofs.bindBlockParams tb.params args ir1).mem b = ws.initMem b := by
              simpa [LowerProofs.bindBlockParams, bindParallelVals_mem] using hMem1
            exact hRec.1 hP (Or.inr hMemB) a ha
        · have hNdB := (hRec.2.2 hRv0).1 i hiMem p hP
          have hPresP := hPresParam i hiMem p hP hUW
          simp only [funcPreservesVReg, List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hPresP
          have hTbNe : ∀ kv ∈ tb.params.toList.zip (args.toList.map ir1.vregs), kv.1 ≠ p := fun kv hKv =>
            (hPresP tb (List.mem_of_find?_eq_some hTgt)).1 kv.1 (List.of_mem_zip hKv).1
          have hVBind : (LowerProofs.bindBlockParams tb.params args ir1).vregs p = ir1.vregs p :=
            bindParallelVals_vregs_ne hTbNe
          have hVStmts : ir1.vregs p = ir.vregs p :=
            evalIRProgStmts_vreg_ne hStmts (fun s hs => of_decide_eq_true ((hPresP blk (List.mem_of_find?_eq_some
                hFind)).2 s hs))
          exact (hVBind.trans hVStmts) ▸ hNdB
/-! ### 3. Universal `ReachD` Soundness & `RuntimeAdmissibility.access` Discharge -/
theorem inFrameSpill_bounds_gen {sp : UInt64} {base total : Nat} {a : Ptr}
    (hLo : total ≤ sp.toNat) (hHi : sp.toNat < 2 ^ 64) (hTot : total ≤ 4096)
    (hSpill : inFrameSpill sp base total a) :
    base < total ∧ (sp.toNat : Int) - (total : Int) ≤ (a.toNat : Int) ∧
      (a.toNat : Int) < (sp.toNat : Int) - (base : Int) := by
  obtain ⟨off, k, hoLo, hoHi, hk, rfl⟩ := hSpill
  have hSE : (signExt16 off).toNat = 2 ^ 64 - (-off.toInt).toNat := by
    unfold signExt16
    have hMod : (Int64.ofInt off.toInt).toUInt64.toNat = (off.toInt % (2 ^ 64 : Int)).toNat := by
      change (BitVec.ofInt 64 off.toInt).toNat = (off.toInt % (2 ^ 64 : Int)).toNat
      rw [BitVec.toNat_ofInt]
      rfl
    rw [hMod]
    have hEmod : off.toInt % (2 ^ 64 : Int) = off.toInt + (2 ^ 64 : Int) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hEmod]
    omega
  let d := (-off.toInt).toNat
  have hMid : (sp + signExt16 off).toNat = sp.toNat - d := by
    rw [UInt64.toNat_add, hSE]
    change (sp.toNat + (2 ^ 64 - d)) % 2 ^ 64 = sp.toNat - d
    have hEq : sp.toNat + (2 ^ 64 - d) = (sp.toNat - d) + 2 ^ 64 := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hFin : (sp + signExt16 off + UInt64.ofNat k).toNat = sp.toNat - d + k := by
    rw [UInt64.toNat_add, hMid, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  omega
private theorem writtenAfterStmt_store_walk (D : UInt64 → Prop) (sp spLo spHi frameLo : Int) (sa : Nat)
    (env : SpillEnv) (w : List (Int × Int)) (s : Stmt) (ir ir' : IRState)
    (ws : SpillWalkSpec) (k : Nat) (sz : MemSize) (b : VReg) (o : Int16)
    (hEqS : (∃ v, s = .store sz b o v) ∨ (∃ imm, s = .storeImm sz b o imm))
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (ir.vregs r))
    (hW : SpillWrittenModels D ir.stackPtr w) (hEval : evalIRStmt s ir = some ir') :
    SpillWrittenModels (ProgramRefinement.stmtNextDirty D ir s) ir'.stackPtr
      (writtenAfterStmt spLo spHi frameLo sa env w s) := by
  by_cases hWalkB : (env.get b).isWalk = true
  · have hNotStack : ∀ n, writtenInsertVal spLo spHi (spillShiftAddrRange spLo spHi (env.get b) o) n w = w := by
      intro n
      have hCore : writtenInsertVal spLo spHi (spillShiftAddrRangeCore spLo spHi (env.get b) o) n w = w := by
        generalize hP : env.get b = pv at hWalkB ⊢
        cases pv with
        | accWalk next kind =>
          cases next
          · dsimp only [spillShiftAddrRangeCore]
            split
            all_goals simp [writtenInsertVal, spillAddr]
          · simp [spillShiftAddrRangeCore, writtenInsertVal, spillAddr]
        | accWalkOff _ _ =>
          dsimp only [spillShiftAddrRangeCore]
          split
          all_goals simp [writtenInsertVal, spillAddr]
        | accIdx _ _ _ | accDupByte | accWalkDataLen | accWalkStride _
          | accCount | accCountGe _ _ | accRem _ _ | ixBound _ _ _ _ | accIxLen | acc0 _ =>
          simp [spillShiftAddrRangeCore, writtenInsertVal, spillAddr]
        | callerBox _ _ _ =>
          dsimp only [spillShiftAddrRangeCore, spillAddr]
          split
          all_goals simp [writtenInsertVal, spillAddr]
        | _ => exact Bool.noConfusion hWalkB
      unfold spillShiftAddrRange
      split
      case h_2 => exact hCore
      split
      case h_2 => simp [writtenInsertVal, spillAddr]
      split
      all_goals simp [writtenInsertVal, spillAddr]
    have hSub : ∀ a, ProgramRefinement.stmtNextDirty D ir s a → D a :=
      fun _ => ProgramRefinement.stmtNextDirty_sub D ir _
    have hSp' := ProgramBlockRefinement.evalIRStmt_sp s ir ir' hEval
    rcases hEqS with ⟨v, rfl⟩ | ⟨imm, rfl⟩
    all_goals
      simp only [writtenAfterStmt, hNotStack]
      exact hSp' ▸ spillWrittenModels_mono hSub hW
  · have hNW : (env.get b).isWalk = false := Bool.eq_false_iff.mpr hWalkB
    have hBMod : (env.get b).Models sp frameLo (ir.vregs b) :=
      models_of_modelsWalk_not_walk hNW (hRegs b)
    have hEnv1 : SpillEnvModels sp frameLo { entries := [(b, env.get b)] } ir := ⟨hSp, fun r => by
      by_cases hrb : r = b
      · subst hrb
        simpa [SpillEnv.get, SpillEnv.getList] using hBMod
      · simp [SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrb), SpillVal.Models, spillAddr]⟩
    rcases hEqS with ⟨v, rfl⟩ | ⟨imm, rfl⟩
    · have hEqW : writtenAfterStmt spLo spHi frameLo sa env w (.store sz b o v) =
          writtenAfterStmt spLo spHi frameLo sa { entries := [(b, env.get b)] } w (.store sz b o v) := by
        simp [writtenAfterStmt, SpillEnv.get, SpillEnv.getList]
      rw [hEqW]
      exact writtenAfterStmt_sound D sp spLo spHi frameLo sa { entries := [(b, env.get b)] } w
        (.store sz b o v) ir ir' hLo hHi hEnv1 hW hEval
    · have hEqW : writtenAfterStmt spLo spHi frameLo sa env w (.storeImm sz b o imm) =
          writtenAfterStmt spLo spHi frameLo sa { entries := [(b, env.get b)] } w (.storeImm sz b o imm) := by
        simp [writtenAfterStmt, SpillEnv.get, SpillEnv.getList]
      rw [hEqW]
      exact writtenAfterStmt_sound D sp spLo spHi frameLo sa { entries := [(b, env.get b)] } w
        (.storeImm sz b o imm) ir ir' hLo hHi hEnv1 hW hEval
private theorem writtenAfterStmt_sound_walk (D : UInt64 → Prop) (sp spLo spHi frameLo : Int) (sa : Nat)
    (env : SpillEnv) (w : List (Int × Int)) (s : Stmt) (ir ir' : IRState)
    (walk? : Option SpillWalkSpec := none) {accClean : Bool}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hEnv : SpillEnvModels sp frameLo env ir walk? accClean)
    (hW : SpillWrittenModels D ir.stackPtr w) (hEval : evalIRStmt s ir = some ir') :
    SpillWrittenModels (ProgramRefinement.stmtNextDirty D ir s) ir'.stackPtr
      (writtenAfterStmt spLo spHi frameLo sa env w s) := by
  cases walk? with
  | none =>
    exact writtenAfterStmt_sound D sp spLo spHi frameLo sa env w s ir ir' hLo hHi hEnv hW hEval
  | some ws =>
    obtain ⟨hSp, _, _, k, _, _, hRegs⟩ := hEnv
    have hSp' := ProgramBlockRefinement.evalIRStmt_sp s ir ir' hEval
    cases s with
    | store sz b o v =>
      exact writtenAfterStmt_store_walk D sp spLo spHi frameLo sa env w _ ir ir'
        ws k sz b o (Or.inl ⟨v, rfl⟩) hLo hHi hSp hRegs hW hEval
    | storeImm sz b o imm =>
      exact writtenAfterStmt_store_walk D sp spLo spHi frameLo sa env w _ ir ir'
        ws k sz b o (Or.inr ⟨imm, rfl⟩) hLo hHi hSp hRegs hW hEval
    | storeStack sz o _ | storeStackImm sz o _ =>
      exact writtenAfterStmt_sound D sp spLo spHi frameLo sa { entries := [] } w _ ir ir'
        hLo hHi ⟨hSp, fun _ => trivial⟩ hW hEval
    | syscall _ _ _ | call _ _ _ => simp [evalIRStmt] at hEval
    | _ =>
      rw [hSp']
      exact hW
private theorem stepSpillStmtWith_plain_sound {acc cert u spLo spHi sa D preSt midSt s ir ir1}
    (walk? : Option SpillWalkSpec := none) (hWalk : walk?.isSome = cert.useAccWalk)
    {k? : Option Nat}
    (hNS : ∀ d sym a, s ≠ .syscall d sym a) (hNC : ∀ d l a, s ≠ .call d l a)
    (hNT : ∀ t w l a, s ≠ .callTagWord t w l a)
    (hRoom : AllocRoom cert.frameLo cert.allocLo s ir.mem)
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hStep : stepSpillStmtWith acc cert u spLo spHi sa preSt s = some midSt)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir walk? preSt.2.2 k?)
    (hW : SpillWrittenModels D ir.stackPtr preSt.2.1)
    (he : evalIRStmt s ir = some ir1) :
    ir1.stackPtr = ir.stackPtr ∧
    SpillEnvModels (ir1.stackPtr.toNat : Int) cert.frameLo midSt.1 ir1 walk? midSt.2.2 k? ∧
    SpillWrittenModels (stmtNextDirty D ir s) ir1.stackPtr midSt.2.1 := by
  have ⟨hChk, _, hWEq, hCleanEq⟩ := stepSpillStmtWith_plain_check hNS hNC hNT hStep
  have hSp1 := evalIRStmt_sp _ ir ir1 he
  exact ⟨hSp1,
    hSp1 ▸ hCleanEq ▸ spillTransferRange_sound_walk _ spLo spHi cert.frameLo sa preSt.1 midSt.1 _ ir ir1
      walk? cert.useAccWalk preSt.2.2 k? hWalk hLo hHi hPre he cert.allocLo hRoom hChk,
    hWEq ▸ writtenAfterStmt_sound_walk D _ spLo spHi cert.frameLo sa preSt.1 preSt.2.1 s ir ir1
      walk? hLo hHi (spillEnvModels_dropK hPre) hW he⟩
private theorem calleeInit_written_below_sound {D P : Ptr → Prop} {callerSp calleeSp : UInt64}
    {callerWritten calleeInit : List (Int × Int)}
    (hCalSp : calleeSp.toNat = callerSp.toNat + 4096)
    (hP : ∀ a : Ptr, a.toNat < callerSp.toNat → ¬ P a)
    (hW : SpillWrittenModels D callerSp callerWritten)
    (hInitOk : ∀ iv ∈ calleeInit,
      decide (iv.2 ≤ -(4096 : Int)) = true ∧ ivCoveredBy (iv.1 + 4096, iv.2 + 4096) callerWritten = true) :
    SpillWrittenModels (fun a => D a ∨ P a) calleeSp calleeInit := by
  intro iv hMem a hLo hHi hBad
  obtain ⟨hBd, hCov⟩ := hInitOk iv hMem
  have hLeNeg : iv.2 ≤ -4096 := decide_eq_true_eq.mp hBd
  rcases hBad with hD | hP_a
  · exact ivCoveredBy_sound hW hCov a (by omega) (by omega) hD
  · exact hP a (by omega) hP_a
private theorem calleeInit_written_sound {D : Ptr → Prop} {callerSp calleeSp : UInt64} {hc : FuncCert}
    {callerWritten calleeInit : List (Int × Int)}
    (hTot : fcTotal hc ≤ 4096) (hCalLo : 4096 ≤ calleeSp.toNat) (hCalHi : calleeSp.toNat < 2 ^ 64)
    (hCalSp : calleeSp.toNat = callerSp.toNat + 4096)
    (hW : SpillWrittenModels D callerSp callerWritten)
    (hInitOk : ∀ iv ∈ calleeInit,
      decide (iv.2 ≤ -(4096 : Int)) = true ∧ ivCoveredBy (iv.1 + 4096, iv.2 + 4096) callerWritten = true) :
    SpillWrittenModels (fun a => D a ∨ inFrameSpill calleeSp (fcBase hc) (fcTotal hc) a)
      calleeSp calleeInit :=
  calleeInit_written_below_sound hCalSp (fun _ hLt hSpill => by
    obtain ⟨_, hSpLo, _⟩ := inFrameSpill_bounds_gen (by omega) hCalHi hTot hSpill
    omega) hW hInitOk
theorem laterSpills_ge_caller {fcert : FrameLayoutCert} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} {d : Nat} {callerSp : UInt64}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hNoWrap : x.initStackSp.toNat + 4096 * maxCallDepth < 2 ^ 64)
    (hSp : callerSp = x.initStackSp + 4096 * UInt64.ofNat d) (hd : d < maxCallDepth) :
    ∀ a : Ptr, a.toNat < callerSp.toNat → ¬ LaterSpills x hs d a := by
  intro a hLt ⟨_, d', hc', hdLt, hdMax, hMem', hSpill⟩
  have hTot : fcTotal hc' ≤ 4096 := Nat.le_trans ((checkCertFrames_parts hCert).2 hc' hMem') hMaxF
  have hSp' := sp_4096_toNat (sp := x.initStackSp) (d := d') (by omega)
  have hSpC : callerSp.toNat = x.initStackSp.toNat + 4096 * d := hSp ▸ sp_4096_toNat (by omega)
  obtain ⟨_, hALo, _⟩ := inFrameSpill_bounds_gen (by omega) (by omega) hTot hSpill
  omega
private theorem writtenAfterCall_fold_sound {callerSp : UInt64} :
    ∀ (zs : List (Int × Int)) {D0 : Ptr → Prop} {acc : List (Int × Int)},
      SpillWrittenModels D0 callerSp acc →
      SpillWrittenModels
        (fun a => D0 a ∧ ∀ z ∈ zs, ¬ ((callerSp.toNat : Int) + (z.1 + 4096) ≤ (a.toNat : Int) ∧
          (a.toNat : Int) < (callerSp.toNat : Int) + (z.2 + 4096)))
        callerSp (zs.foldl (fun a iv => writtenInsert (iv.1 + 4096, iv.2 + 4096) a) acc)
  | [], _, _, hW => fun iv hMem a hLo hHi ⟨hD, _⟩ => hW iv hMem a hLo hHi hD
  | z :: rest, D0, _, hW => by
    simp only [List.foldl_cons]
    have hZ := writtenInsert_sound
      (D := fun a => D0 a ∧ ¬ ((callerSp.toNat : Int) + (z.1 + 4096) ≤ (a.toNat : Int) ∧
        (a.toNat : Int) < (callerSp.toNat : Int) + (z.2 + 4096)))
      (sp := callerSp) (iv := (z.1 + 4096, z.2 + 4096))
      (fun _ hLo hHi ⟨_, hNot⟩ => hNot ⟨hLo, hHi⟩)
      (spillWrittenModels_mono (fun _ => And.left) hW)
    exact spillWrittenModels_mono (fun a ⟨hD0, hAll⟩ => ⟨⟨hD0, fun hIn =>
      hAll z (List.mem_cons_self ..) hIn⟩, fun w hw => hAll w (List.mem_cons_of_mem _ hw)⟩)
      (writtenAfterCall_fold_sound rest hZ)
private theorem writtenAfterCall_sound {D D_blk E P : Ptr → Prop} {callerSp calSp : UInt64}
    {callerWritten calleeWrites : List (Int × Int)}
    (hCalSp : calSp.toNat = callerSp.toNat + 4096)
    (hLat : ∀ a : Ptr, a.toNat < callerSp.toNat → ¬ E a)
    (hSub : ∀ a, D_blk a → D a ∨ E a)
    (hPSub : ∀ a, P a → D a)
    (hPAnc : ∀ iv ∈ calleeWrites.map (fun iv => (iv.1 + 4096, iv.2 + 4096)), ∀ a : Ptr,
      (callerSp.toNat : Int) + iv.1 ≤ (a.toNat : Int) →
      (a.toNat : Int) < (callerSp.toNat : Int) + iv.2 → ¬ P a)
    (hCW : ∀ iv ∈ calleeWrites, iv.2 ≤ -4096)
    (hW : SpillWrittenModels D callerSp callerWritten)
    (hBlkW : SpillWrittenModels D_blk calSp calleeWrites) :
    SpillWrittenModels (fun a => D_blk a ∨ P a ∨ E a) callerSp
      (writtenAfterCall calleeWrites callerWritten) := by
  have hFilt : SpillWrittenModels (fun a => D a ∨ P a ∨ E a) callerSp (writtenFilterCall callerWritten) := by
    intro iv hMem a hLo hHi hBad
    simp only [writtenFilterCall, List.mem_filter, decide_eq_true_eq] at hMem
    rcases hBad with hD | hP | hE
    · exact hW iv hMem.1 a hLo hHi hD
    · exact hW iv hMem.1 a hLo hHi (hPSub a hP)
    · exact hLat a (by omega) hE
  refine spillWrittenModels_mono (fun a hBad => ?_) (writtenAfterCall_fold_sound calleeWrites hFilt)
  refine ⟨?_, fun z hz ⟨hLo, hHi⟩ => ?_⟩
  · rcases hBad with hDB | hP | hE
    · exact (hSub a hDB).elim Or.inl (fun h => Or.inr (Or.inr h))
    · exact Or.inr (Or.inl hP)
    · exact Or.inr (Or.inr hE)
  · have hZBd := hCW z hz
    rcases hBad with hDB | hP | hE
    · exact hBlkW z hz a (by omega) (by omega) hDB
    · exact hPAnc (z.1 + 4096, z.2 + 4096) (List.mem_map.mpr ⟨z, hz, rfl⟩) a hLo hHi hP
    · exact hLat a (by omega) hE
private theorem writtenAfterCall_extra_sound {D_blk E P : Ptr → Prop} {callerSp calSp : UInt64}
    {wBase extra : List (Int × Int)}
    (hCalSpEq : calSp.toNat = callerSp.toNat + 4096)
    (hLat : ∀ a : Ptr, a.toNat < callerSp.toNat → ¬ E a)
    (hPAnc : ∀ iv ∈ extra.map (fun iv => (iv.1 + 4096, iv.2 + 4096)), ∀ a : Ptr,
      (callerSp.toNat : Int) + iv.1 ≤ (a.toNat : Int) → (a.toNat : Int) < (callerSp.toNat : Int) + iv.2 → ¬ P a)
    (hBd : ∀ iv ∈ extra, iv.2 ≤ -4096)
    (hW : SpillWrittenModels (fun a => D_blk a ∨ P a ∨ E a) callerSp wBase)
    (hBlkW : SpillWrittenModels D_blk calSp extra) :
    SpillWrittenModels (fun a => D_blk a ∨ P a ∨ E a) callerSp
      (extra.foldl (fun acc iv => writtenInsert (iv.1 + 4096, iv.2 + 4096) acc) wBase) := by
  refine spillWrittenModels_mono (fun a hBad => ?_) (writtenAfterCall_fold_sound extra hW)
  by_cases hIn : ∃ z ∈ extra, (callerSp.toNat : Int) + (z.1 + 4096) ≤ (a.toNat : Int) ∧
      (a.toNat : Int) < (callerSp.toNat : Int) + (z.2 + 4096)
  · rcases hIn with ⟨z, hz, hLo, hHi⟩
    exfalso
    rcases hBad with hDB | hP | hE
    · exact hBlkW z hz a (by omega) (by omega) hDB
    · exact hPAnc (z.1 + 4096, z.2 + 4096) (List.mem_map.mpr ⟨z, hz, rfl⟩) a hLo hHi hP
    · have hZBd := hBd z hz
      exact hLat a (by omega) hE
  · exact ⟨hBad, fun z hz h => hIn ⟨z, hz, h⟩⟩
private theorem boxWritesValid_parts {f : Func} {fc : SpillFuncCert}
    (hV : boxWritesValid f fc = true) :
    blockBoxWritten fc 0 = [] ∧
    (∀ bw ∈ [fc.calleeBoxWrites, fc.calleeBoxWritesEq0, fc.calleeBoxWritesNe0] ++
        fc.boxWrittenBlocks.map Prod.snd,
      ∀ e ∈ bw, listNodup f.params.toList = true ∧
        ∃ p, f.params[e.1]? = some p ∧ funcPreservesVReg f p = true) := by
  simp only [boxWritesValid, Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true,
    List.all_eq_true] at hV
  refine ⟨hV.1, fun bw hBw e he => ?_⟩
  have hInAll : e ∈ fc.calleeBoxWrites ++ fc.calleeBoxWritesEq0 ++ fc.calleeBoxWritesNe0 ++
      fc.boxWrittenBlocks.flatMap Prod.snd := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hBw
    rcases hBw with (rfl | rfl | rfl) | ⟨kv, hMem, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))
    · exact List.mem_append_left _ (List.mem_append_right _ he)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨kv, hMem, he⟩)
  rcases hV.2 with hEmp | ⟨hNd, hAll⟩
  · rw [hEmp] at hInAll
    cases hInAll
  · have hP := hAll e hInAll
    cases hGet : f.params[e.1]? with
    | none => simp [hGet] at hP
    | some p =>
      simp only [hGet] at hP
      exact ⟨hNd, p, rfl, hP⟩
private theorem writtenAfterCall_box_sound {D_blk E P : Ptr → Prop}
    {spLo spHi frameLo : Int} {preEnv : SpillEnv} {args : Array VReg} {dst? : Option VReg}
    {hf : Func} {ir : IRState} {walk? : Option SpillWalkSpec} {accClean : Bool} {k? : Option Nat}
    {wBase : List (Int × Int)} {bw : List BoxWrite}
    (hLat : ∀ a : Ptr, a.toNat < ir.stackPtr.toNat → ¬ E a)
    (hPAnc : ∀ iv ∈ instBoxWrites spLo spHi preEnv args dst? bw, ∀ a : Ptr,
      (ir.stackPtr.toNat : Int) + iv.1 ≤ (a.toNat : Int) →
      (a.toNat : Int) < (ir.stackPtr.toNat : Int) + iv.2 → ¬ P a)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo preEnv ir walk? accClean k?)
    (_hSz : hf.params.size = args.size)
    (hNodup : bw ≠ [] → listNodup hf.params.toList = true)
    (hW : SpillWrittenModels (fun a => D_blk a ∨ P a ∨ E a) ir.stackPtr wBase)
    (hBW : SpillBoxWrittenModels hf.params D_blk
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes).vregs bw) :
    SpillWrittenModels (fun a => D_blk a ∨ P a ∨ E a) ir.stackPtr
      (writtenInsertList (instBoxWrites spLo spHi preEnv args dst? bw) wBase) := by
  refine spillWrittenModels_mono (fun a hBad => ?_) (writtenInsertList_sound hW)
  by_cases hIn : ∃ z ∈ instBoxWrites spLo spHi preEnv args dst? bw,
      (ir.stackPtr.toNat : Int) + z.1 ≤ (a.toNat : Int) ∧
      (a.toNat : Int) < (ir.stackPtr.toNat : Int) + z.2
  · rcases hIn with ⟨z, hz, hLo, hHi⟩
    exfalso
    obtain ⟨e, he, r, bl, bh, l, hArg, _, hEnvR, _, _, hLe0, _, _, rfl⟩ := instBoxWrites_mem_elim hz
    obtain ⟨p, hp, hClean⟩ := hBW e he
    have hNd : listNodup hf.params.toList = true := hNodup (fun h => by
      rw [h] at he
      cases he)
    have hVregMod : (SpillVal.stackPtr bl bh l l).Models (ir.stackPtr.toNat : Int) frameLo (ir.vregs r) := by
      cases walk? with
      | none =>
        have hM := hPre.2 r
        rwa [hEnvR] at hM
      | some ws =>
        obtain ⟨_, _, _, k, _, _, hRegs⟩ := hPre
        have hM := hRegs r
        rw [hEnvR] at hM
        simpa [SpillVal.ModelsWalk] using hM
    have hPtrEq : ((ir.vregs r).toNat : Int) = (ir.stackPtr.toNat : Int) + l := by
      simp only [SpillVal.Models, spillAddr] at hVregMod
      omega
    have hVArg : (args.toList.map ir.vregs)[e.1]? = some (ir.vregs r) := by
      rw [List.getElem?_map, Array.getElem?_toList, hArg]
      rfl
    have hCalVreg : (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes).vregs p = ir.vregs r :=
      bindParallelVals_vregs_getElem hNd (by simpa [Array.getElem?_toList] using hp) hVArg
    rcases hBad with hDB | hP | hE
    · rw [hCalVreg] at hClean
      exact hClean a (by omega) (by omega) hDB
    · exact hPAnc (l + e.2.1, l + e.2.2) hz a hLo hHi hP
    · exact hLat a (by omega) hE
  · exact ⟨hBad, fun z hz h => hIn ⟨z, hz, h⟩⟩
private abbrev BlocksWrittenWith (acc : SpillCheckOps) (fcert : FrameLayoutCert) (_ec : FuncCert)
    (hs : List FuncCert) (x : Input) (cert : SpillProgCert) (p : Program)
    (walk? : Option SpillWalkSpec) (fuel : Nat) : Prop :=
  ∀ u d hf hfc bid entryEnv ir env rv mem' env' D,
    d ≤ fcert.maxDepth → u ∈ reachNodesAtDepth p d → funcOfNode p u = some hf →
    (u = 0 ∧ hfc = cert.entry ∨ ∃ i, u = i + 1 ∧ p.helpers[i]? = some hf ∧
      lookupKey cert.helpers hf.labelPrefix = some hfc) →
    ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d →
    lookupKey hfc.blocks bid = some entryEnv →
    SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo entryEnv ir walk?
      (!cert.useAccWalk || bid ∈ computeWalkCleanBlocks acc cert u
        (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
        (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2 hfc hf) →
    SpillWrittenModels D ir.stackPtr (blockWritten hfc bid) →
    SpillBoxWrittenModels hf.params D ir.vregs (blockBoxWritten hfc bid) →
    (∀ r cl n ba, funcPreservesVReg hf r = true →
      hfc.summary.calleeEntry.get r = .callerBox cl n ba →
      (SpillVal.callerBox cl n ba).Models (ir.stackPtr.toNat : Int) cert.frameLo (ir.vregs r)) →
    Room fcert.maxDepth cert.allocLo ir.mem ((needOf cert.need u hf).getD bid 0) →
    firstResult (evalIRProgBlocks p CompileProofs.solanaSyscallSem hf fuel bid ir env) = some (rv, mem', env') →
    SpillWrittenModels (evalIRBlocksDirty p hs x hf fuel d bid ir env D) ir.stackPtr hfc.summary.calleeWrites ∧
    (rv = 0 →
      SpillWrittenModels (evalIRBlocksDirty p hs x hf fuel d bid ir env D) ir.stackPtr hfc.calleeWritesEq0) ∧
    (rv ≠ 0 →
      SpillWrittenModels (evalIRBlocksDirty p hs x hf fuel d bid ir env D) ir.stackPtr hfc.calleeWritesNe0) ∧
    SpillBoxWrittenModels hf.params (evalIRBlocksDirty p hs x hf fuel d bid ir env D) ir.vregs
      hfc.calleeBoxWrites ∧
    (rv = 0 → SpillBoxWrittenModels hf.params (evalIRBlocksDirty p hs x hf fuel d bid ir env D) ir.vregs
      hfc.calleeBoxWritesEq0) ∧
    (rv ≠ 0 → SpillBoxWrittenModels hf.params (evalIRBlocksDirty p hs x hf fuel d bid ir env D) ir.vregs
      hfc.calleeBoxWritesNe0)
private theorem evalIRStmtsDirtyWith_plain {eb p hs x fuel d s rest ir env D}
    (hNS : ∀ d0 sym0 a0, s ≠ .syscall d0 sym0 a0) (hNC : ∀ d0 l0 a0, s ≠ .call d0 l0 a0)
    (hNT : ∀ t0 w0 l0 a0, s ≠ .callTagWord t0 w0 l0 a0) :
    ProgramEndToEnd.evalIRStmtsDirtyWith eb p hs x fuel d (s :: rest) ir env D =
      match evalIRStmt s ir with
      | none => none
      | some ir1 =>
        ProgramEndToEnd.evalIRStmtsDirtyWith eb p hs x fuel d rest ir1 env
          (ProgramRefinement.stmtNextDirty D ir s) := by
  cases s
  all_goals try exact absurd rfl (hNS _ _ _)
  all_goals try exact absurd rfl (hNC _ _ _)
  all_goals try exact absurd rfl (hNT _ _ _ _)
  all_goals rfl
theorem evalIRStmtsDirtyWith_plain_some {eb p hs x fuel d s rest ir env D D' ir' env'}
    (hNS : ∀ d0 sym0 a0, s ≠ .syscall d0 sym0 a0) (hNC : ∀ d0 l0 a0, s ≠ .call d0 l0 a0)
    (hNT : ∀ t0 w0 l0 a0, s ≠ .callTagWord t0 w0 l0 a0)
    (hEv : ProgramEndToEnd.evalIRStmtsDirtyWith eb p hs x fuel d (s :: rest) ir env D = some (D', ir', env')) :
    ∃ ir1, evalIRStmt s ir = some ir1 ∧
      ProgramEndToEnd.evalIRStmtsDirtyWith eb p hs x fuel d rest ir1 env
        (ProgramRefinement.stmtNextDirty D ir s) = some (D', ir', env') := by
  rw [evalIRStmtsDirtyWith_plain hNS hNC hNT] at hEv
  cases hS : evalIRStmt s ir with
  | none =>
    rw [hS] at hEv
    cases hEv
  | some ir1 =>
    rw [hS] at hEv
    exact ⟨ir1, rfl, hEv⟩
private theorem call_written_step {acc fcert cert p ec hs} {x : Input}
    {walk? : Option SpillWalkSpec} {fuel : Nat}
    (hWalk : walk?.isSome = cert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (_hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (hBlocks : BlocksWrittenWith acc fcert ec hs x cert p walk? fuel)
    {u d : Nat} {f : Func} {b : Block} (hd : d ≤ fcert.maxDepth) (hu : u ∈ reachNodesAtDepth p d)
    (hFu : funcOfNode p u = some f) (hb : b ∈ f.blocks.toList)
    {spLo spHi : Int} {sa : Nat} {preSt postSt : SpillEnv × List (Int × Int) × Bool}
    {dst? : Option VReg} {fnLabel : String} {args : Array VReg} {D P : Ptr → Prop}
    {ir : IRState} {env : Host} {hf : Func} {rv : UInt64} {mem' : Ptr → UInt8} {env' : Host}
    {k? : Option Nat}
    (hStmt : CallsIn b fnLabel)
    (hSp0 : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir walk? preSt.2.2 k?)
    (hW : SpillWrittenModels D ir.stackPtr preSt.2.1)
    (hStep : stepSpillCallWith acc cert u spLo spHi sa preSt dst? fnLabel args = some postSt)
    (hFind : findHelper? p.helpers.toList fnLabel = some hf)
    (hCall : firstResult (evalIRProgBlocks p CompileProofs.solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes)
      env) = some (rv, mem', env'))
    (hRoom : Room fcert.maxDepth cert.allocLo ir.mem ((needOf cert.need 1 hf).getD 0 0))
    (hPSub : ∀ a, P a → D a)
    (hPAnc : ∀ (hfc : SpillFuncCert), acc.acc u spLo spHi sa preSt.1
        (callCallerWrites spLo spHi preSt.1 args dst?
          (hfc.summary.calleeWrites ++ hfc.calleeWritesEq0 ++ hfc.calleeWritesNe0)
          (hfc.calleeBoxWrites ++ hfc.calleeBoxWritesEq0 ++ hfc.calleeBoxWritesNe0))
        (.call dst? fnLabel args) = true →
      ∀ iv ∈ callCallerWrites spLo spHi preSt.1 args dst?
          (hfc.summary.calleeWrites ++ hfc.calleeWritesEq0 ++ hfc.calleeWritesNe0)
          (hfc.calleeBoxWrites ++ hfc.calleeBoxWritesEq0 ++ hfc.calleeBoxWritesNe0), ∀ a : Ptr,
        (ir.stackPtr.toNat : Int) + iv.1 ≤ (a.toNat : Int) →
        (a.toNat : Int) < (ir.stackPtr.toNat : Int) + iv.2 → ¬ P a) :
    SpillEnvModels ((retState ir dst? rv mem').stackPtr.toNat : Int) cert.frameLo postSt.1
      (retState ir dst? rv mem') walk? postSt.2.2 k? ∧
    (retState ir dst? rv mem').stackPtr = ir.stackPtr ∧
    SpillWrittenModels (fun a =>
      evalIRBlocksDirty p hs x hf fuel (d + 1) 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env (fun b => D b ∨ LaterSpills x hs d b) a ∨
      P a ∨ LaterSpills x hs d a)
      (retState ir dst? rv mem').stackPtr postSt.2.1 ∧
    CondWrittenModels (fun a =>
      evalIRBlocksDirty p hs x hf fuel (d + 1) 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env (fun b => D b ∨ LaterSpills x hs d b) a ∨
      P a ∨ LaterSpills x hs d a)
      (retState ir dst? rv mem') postSt.2.1
      (lastCallCondWrites cert spLo spHi postSt.1 [.call dst? fnLabel args]) ∧
    CondNonDupModels walk? (retState ir dst? rv mem')
      (lastCallCondNonDup cert [.call dst? fnLabel args]) := by
  obtain ⟨idx, hfc, e0, _, hGet, _, hRV, hd1, hLook, hBlk0, _, _,
      hSpCalInc, _, hWEq, _, hCont, hSum, hInitLe, hAcc, hWritesBd, _, hParamsEq, hNodup,
      hBWValid, hPostGet, hCalEntModels⟩ :=
    stepSpillStmtWith_call_sound walk? hWalk hLay hProg hSpHi hu hFu hb hStmt hSp0 hLo hHi hPre
      (by simpa only [stepSpillStmtWith] using hStep) hFind
  refine hCont _ fun kCal? hKSome hCM hRF => ?_
  let calIr := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
    ir.rodataBase ir.rodataBytes
  have ⟨hCalSp0, hCalSp⟩ := calIr_stackPtr hSp0 hf (args.toList.map ir.vregs) ir.mem
    ir.rodataBase ir.rodataBytes
  have hCalMem : calIr.mem = ir.mem := bindParallelVals_mem ..
  have hRetB := evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg fuel (idx + 1) (d + 1) hf hfc 0 e0
    calIr env rv mem' env' kCal? hd1 hRV hGet (Or.inr ⟨idx, rfl, hGet, hLook⟩) hCalSp hBlk0
    (hCalSp0.symm ▸ hCM) hKSome (hCalMem ▸ hRoom) hCall
  replace hRetB := hRetB.1
  rw [hCalSp0, hCalMem] at hRetB
  have hRetM : SpillEnvModels ((retState ir dst? rv mem').stackPtr.toNat : Int) cert.frameLo postSt.1
      (retState ir dst? rv mem') walk? postSt.2.2 k? :=
    (retState_fields ir dst? rv mem').1 ▸ hRF rv mem' hRetB
  have ⟨hMaxD, hMaxF⟩ := checkFrameLayout_max hLay
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hHiEq : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  have hNW : x.initStackSp.toNat + 4096 * maxCallDepth < 2 ^ 64 := by
    have : maxCallDepth = 64 := rfl
    omega
  have hSpRet := (retState_fields ir dst? rv mem').1
  simp only [checkSpillCallSummary, Bool.and_eq_true, List.all_eq_true] at hSum
  have hLat := laterSpills_ge_caller hMaxF hCert hNW hSp0 (Nat.lt_of_le_of_lt hd hMaxD)
  have hCalSpEq : calIr.stackPtr.toNat = ir.stackPtr.toNat + 4096 := hCalSp0 ▸ hSpCalInc
  have hWCal0 : SpillWrittenModels (fun a => D a ∨ LaterSpills x hs d a) calIr.stackPtr
      (blockWritten hfc 0) :=
    writtenLe_sound hInitLe (calleeInit_written_below_sound hCalSpEq hLat hW hSum.1.2)
  have ⟨hBW0Emp, hBWParts⟩ := boxWritesValid_parts hBWValid
  have hBWCal0 : SpillBoxWrittenModels hf.params (fun a => D a ∨ LaterSpills x hs d a)
      calIr.vregs (blockBoxWritten hfc 0) := by
    rw [hBW0Emp]
    intro _ h
    cases h
  obtain ⟨hBlkW, hBlkW0, hBlkW1, hBlkBW, hBlkBW0, hBlkBW1⟩ := hBlocks (idx + 1) (d + 1) hf hfc 0 e0 calIr
    env rv mem' env' (fun a => D a ∨ LaterSpills x hs d a) hd1 hRV hGet (Or.inr ⟨idx, rfl, hGet, hLook⟩)
    hCalSp hBlk0 (hCalSp0.symm ▸ spillEnvModels_dropK hCM) hWCal0 hBWCal0
    (fun r cl n ba _ hGetCB => hCalSp0.symm ▸ hCalEntModels r cl n ba hGetCB) (hCalMem ▸ hRoom) hCall
  have hLblEq : hf.labelPrefix = fnLabel :=
    beq_iff_eq.mp (List.find?_some (p := fun (h : Func) => h.labelPrefix == fnLabel) hFind)
  have hSz : hf.params.size = args.size := by
    simp only [beq_iff_eq] at hSum
    exact hParamsEq ▸ hSum.1.1.1
  have hPAncSub : ∀ (cw' : List (Int × Int)) (bw' : List BoxWrite),
      (∀ iv ∈ cw', iv ∈ hfc.summary.calleeWrites ++ hfc.calleeWritesEq0 ++ hfc.calleeWritesNe0) →
      (∀ e ∈ bw', e ∈ hfc.calleeBoxWrites ++ hfc.calleeBoxWritesEq0 ++ hfc.calleeBoxWritesNe0) →
      (∀ iv ∈ cw'.map (fun iv => (iv.1 + 4096, iv.2 + 4096)), ∀ a : Ptr,
        (ir.stackPtr.toNat : Int) + iv.1 ≤ (a.toNat : Int) →
        (a.toNat : Int) < (ir.stackPtr.toNat : Int) + iv.2 → ¬ P a) ∧
      (∀ iv ∈ instBoxWrites spLo spHi preSt.1 args dst? bw', ∀ a : Ptr,
        (ir.stackPtr.toNat : Int) + iv.1 ≤ (a.toNat : Int) →
        (a.toNat : Int) < (ir.stackPtr.toNat : Int) + iv.2 → ¬ P a) := by
    intro cw' bw' hSubC hSubB
    refine ⟨fun iv hIv => hPAnc hfc hAcc iv (List.mem_append_left _ (by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hIv
        exact List.mem_map.mpr ⟨j, hSubC j hj, rfl⟩)),
      fun iv hIv => hPAnc hfc hAcc iv (List.mem_append_right _ (by
        simp only [instBoxWrites, List.mem_filterMap] at hIv ⊢
        obtain ⟨e, he, hSome⟩ := hIv
        exact ⟨e, hSubB e he, hSome⟩))⟩
  have hSubBase := hPAncSub hfc.summary.calleeWrites hfc.calleeBoxWrites
    (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
    (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
  have hWPost0 : SpillWrittenModels (fun a =>
      evalIRBlocksDirty p hs x hf fuel (d + 1) 0 calIr env (fun b => D b ∨ LaterSpills x hs d b) a ∨
      P a ∨ LaterSpills x hs d a) ir.stackPtr (writtenAfterCall hfc.summary.calleeWrites preSt.2.1) :=
    writtenAfterCall_sound (P := P)
      (D_blk := evalIRBlocksDirty p hs x hf fuel (d + 1) 0 calIr env (fun a => D a ∨ LaterSpills x hs d a))
      hCalSpEq hLat (fun _ h => (evalIRBlocksDirty_sub h).elim id
        (fun hL => Or.inr (ProgramEndToEnd.LaterSpills_mono (Nat.le_succ d) hL)))
      hPSub hSubBase.1 (fun iv hIv => hWritesBd iv (List.mem_append_left _ (List.mem_append_left _ hIv))) hW hBlkW
  have hNdOf : ∀ bw ∈ [hfc.calleeBoxWrites, hfc.calleeBoxWritesEq0, hfc.calleeBoxWritesNe0],
      bw ≠ [] → listNodup hf.params.toList = true := fun bw hBw hNe => by
    cases bw with
    | nil => exact absurd rfl hNe
    | cons e _ => exact (hBWParts (e :: _) (List.mem_append_left _ hBw) e (List.mem_cons_self ..)).1
  have hWPost : SpillWrittenModels (fun a =>
      evalIRBlocksDirty p hs x hf fuel (d + 1) 0 calIr env (fun b => D b ∨ LaterSpills x hs d b) a ∨
      P a ∨ LaterSpills x hs d a) ir.stackPtr postSt.2.1 := by
    rw [hWEq]
    exact writtenAfterCall_box_sound hLat hSubBase.2 hPre hSz
      (hNdOf _ (List.mem_cons_self ..)) hWPost0 hBlkBW
  have hCND := call_condNonDup_of_ret (dst? := dst?) hWalk (hLblEq ▸ hLook) hSz hNodup hRetB
  refine ⟨hRetM, hSpRet, hSpRet.symm ▸ hWPost, ?_, hCND⟩
  cases dst? with
  | none => trivial
  | some d0 =>
    have hLookFn : lookupKey cert.helpers fnLabel = some hfc := hLblEq ▸ hLook
    simp only [lastCallCondWrites, List.getLast?_singleton, hLookFn, CondWrittenModels, hSpRet]
    have hVR : (retState ir (some d0) rv mem').vregs d0 = rv := by simp [retState, IRState.setVReg]
    rw [hVR]
    have hPostInstEq : ∀ bw, instBoxWrites spLo spHi postSt.1 args (some d0) bw =
        instBoxWrites spLo spHi preSt.1 args (some d0) bw := fun bw => instBoxWrites_env_eq hPostGet
    have hSubEq0 := hPAncSub hfc.calleeWritesEq0 hfc.calleeBoxWritesEq0
      (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
      (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
    have hSubNe0 := hPAncSub hfc.calleeWritesNe0 hfc.calleeBoxWritesNe0
      (fun _ h => List.mem_append_right _ h)
      (fun _ h => List.mem_append_right _ h)
    refine ⟨fun hRv0 => ?_, fun hRv1 => ?_⟩
    · simp only [callCallerWrites, writtenInsertList, List.foldl_append, List.foldl_map, hPostInstEq]
      exact writtenAfterCall_box_sound hLat hSubEq0.2 hPre hSz
        (hNdOf _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (writtenAfterCall_extra_sound hCalSpEq hLat hSubEq0.1
          (fun iv hIv => hWritesBd iv (List.mem_append_left _ (List.mem_append_right _ hIv)))
          hWPost (hBlkW0 hRv0))
        (hBlkBW0 hRv0)
    · simp only [callCallerWrites, writtenInsertList, List.foldl_append, List.foldl_map, hPostInstEq]
      exact writtenAfterCall_box_sound hLat hSubNe0.2 hPre hSz
        (hNdOf _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        (writtenAfterCall_extra_sound hCalSpEq hLat hSubNe0.1
          (fun iv hIv => hWritesBd iv (List.mem_append_right _ hIv))
          hWPost (hBlkW1 hRv1))
        (hBlkBW1 hRv1)
private theorem evalIRProgStmts_written_step {acc : SpillCheckOps} {fcert ec hs cert p} {x : Input}
    {walk? : Option SpillWalkSpec} {fuel : Nat}
    (hWalk : walk?.isSome = cert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (_hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (hBlocksIH : BlocksWrittenWith acc fcert ec hs x cert p walk? fuel)
    {u d : Nat} {f : Func} {b : Block} (hd : d ≤ fcert.maxDepth) (hu : u ∈ reachNodesAtDepth p d)
    (hFu : funcOfNode p u = some f) (hb : b ∈ f.blocks.toList)
    {spLo spHi : Int} {ss : List Stmt} (hSub : ∀ s ∈ ss, s ∈ b.stmts.toList)
    {preSt postSt : SpillEnv × List (Int × Int) × Bool} {ir ir' : IRState} {env env' : Host}
    {D D' : Ptr → Prop} {k? : Option Nat}
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hSpD : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hRun : runSpillStmtsWith acc cert u spLo spHi f.stackAllocBytes preSt ss = some postSt)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir walk? preSt.2.2 k?)
    (hW : SpillWrittenModels D ir.stackPtr preSt.2.1)
    (hEvD : evalIRStmtsDirtyWith (fun p hs x hf d' => evalIRBlocksDirty p hs x hf fuel d')
      p hs x fuel d ss ir env D = some (D', ir', env'))
    (hFits : Fits p cert.need fcert.maxDepth cert.allocLo ir.mem ss) :
    SpillWrittenModels D' ir'.stackPtr postSt.2.1 ∧
    CondWrittenModels D' ir' postSt.2.1 (lastCallCondWrites cert spLo spHi postSt.1 ss) := by
  have facts := checkSpillProgWith_allocFacts hProg
  induction ss generalizing preSt ir env D with
  | nil =>
    dsimp only [evalIRStmtsDirtyWith] at hEvD
    cases hEvD
    cases hRun
    exact ⟨hW, trivial⟩
  | cons s rest ih =>
    obtain ⟨midSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have hTail : ∀ t ∈ rest, t ∈ b.stmts.toList := fun t ht => hSub t (List.mem_cons_of_mem _ ht)
    cases s with
    | syscall dst sym args =>
      dsimp only [evalIRStmtsDirtyWith] at hEvD
      split at hEvD
      all_goals try contradiction
      rename_i rv1 mem1 env1 hSys
      have hRest' := stepSpillStmtWith_syscall hStep hRest
      have hSpRet := (retState_fields ir dst rv1 mem1).1
      have hW1 := writtenAfterSyscall_sound_walk D (ir.stackPtr.toNat : Int) spLo spHi cert.frameLo
        f.stackAllocBytes preSt.1 preSt.2.1 dst sym args ir rv1 mem1 env env1 walk? preSt.2.2
        hLo hHi (spillEnvModels_dropK hPre) hW hSys
      obtain ⟨hFits', _⟩ := hFits.host (mem' := mem1) fun some =>
        syscall_keeps_of_env hHi hPre hStep some hSys
      have hMemR : (retState ir dst rv1 mem1).mem = mem1 := (retState_fields ir dst rv1 mem1).2.2.2
      have hRes := ih hTail (hSpRet ▸ hLo) (hSpRet ▸ hHi) (hSpRet.trans hSpD) hRest'
        (hSpRet ▸ spillEnvModels_syscall_walk hWalk hHi hPre hSys) hW1 hEvD (hMemR.symm ▸ hFits')
      cases rest with
      | nil => exact ⟨hRes.1, trivial⟩
      | cons _ _ => exact hRes
    | call dst fnLabel args =>
      dsimp only [evalIRStmtsDirtyWith] at hEvD
      split at hEvD
      all_goals try contradiction
      rename_i hf hFind
      split at hEvD
      all_goals try contradiction
      split at hEvD
      all_goals try contradiction
      rename_i rv1 mem1 env1 hCall
      obtain ⟨hRetEnv, hSpRet, hWMid, hCWMid, _⟩ := call_written_step (P := fun _ => False)
        hWalk hLay hCert _hSpLo hSpHi hProg hBlocksIH hd hu hFu hb
        (callsIn_call (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi hPre hW
        (by simpa only [stepSpillStmtWith] using hStep) hFind (by rw [hCall]; rfl)
        (hFits.enter (i := 0) rfl hFind) (fun _ => False.elim) (fun _ _ _ _ _ _ _ hF => hF)
      obtain ⟨_, _, _, _, hCalG⟩ := call_ret_env_sound hWalk hLay hSpHi hProg
        (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg fuel) hu hFu hb
        (callsIn_call (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi hPre
        (by simpa only [stepSpillStmtWith] using hStep) hFind (by rw [hCall]; rfl)
        (hFits.enter (i := 0) rfl hFind)
      obtain ⟨hFits', _⟩ := hFits.back (i := 0) rfl hFind hCalG
      have hMemR : (retState ir dst rv1 mem1).mem = mem1 := (retState_fields ir dst rv1 mem1).2.2.2
      cases rest with
      | nil =>
        dsimp only [evalIRStmtsDirtyWith] at hEvD
        cases hEvD
        cases hRest
        exact ⟨spillWrittenModels_mono (fun _ => Or.inl) hWMid,
          condWrittenModels_mono (fun _ => Or.inl) hCWMid⟩
      | cons _ _ =>
        exact ih hTail (hSpRet ▸ hLo) (hSpRet ▸ hHi) (hSpRet.trans hSpD) hRest hRetEnv
          (spillWrittenModels_mono (fun _ => Or.inl) hWMid) hEvD (hMemR.symm ▸ hFits')
    | callTagWord t w fnLabel args =>
      dsimp only [evalIRStmtsDirtyWith] at hEvD
      split at hEvD
      all_goals try contradiction
      rename_i hf hFind
      split at hEvD
      all_goals try contradiction
      split at hEvD
      all_goals try contradiction
      rename_i a1 b1 mem1 env1 hCall
      obtain ⟨mid0, hfcW, hCallStep, hLookW, rfl⟩ := stepSpillStmtWith_callTagWord_inv hStep
      obtain ⟨hRetEnv, hSpRet, hWMid, hCWMid, _⟩ := call_written_step (P := fun _ => False)
        hWalk hLay hCert _hSpLo hSpHi hProg hBlocksIH hd hu hFu hb
        (callsIn_callTagWord (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi hPre hW
        (by simpa only [stepSpillStmtWith] using hCallStep) hFind (by rw [hCall]; rfl)
        (hFits.enter (i := 0) rfl hFind) (fun _ => False.elim) (fun _ _ _ _ _ _ _ hF => hF)
      obtain ⟨_, _, _, hWd, hCalG⟩ := call_ret_env_sound hWalk hLay hSpHi hProg
        (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg fuel) hu hFu hb
        (callsIn_callTagWord (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi hPre
        (by simpa only [stepSpillStmtWith] using hCallStep) hFind (by rw [hCall]; rfl)
        (hFits.enter (i := 0) rfl hFind)
      obtain ⟨hFits', _⟩ := hFits.back (i := 0) rfl hFind hCalG
      have hWM := hWd hfcW hLookW
      rw [hCall] at hWM
      have hAfter := (tagWord_after (args := args) (t := t) (w := w) hWalk hLookW hRetEnv hWM).1
      have hSpW : (((ir.setMem mem1).setVReg t a1).setVReg w b1).stackPtr = ir.stackPtr := hSpRet
      cases rest with
      | nil =>
        dsimp only [evalIRStmtsDirtyWith] at hEvD
        cases hEvD
        cases hRest
        exact ⟨spillWrittenModels_mono (fun _ => Or.inl) hWMid, trivial⟩
      | cons _ _ =>
        exact ih (preSt := (mid0.1.set w (callSiteWordVal cert.useAccWalk hfcW.summary.calleeRetWord 4096),
            mid0.2.1, mid0.2.2)) hTail (hSpW ▸ hLo) (hSpW ▸ hHi) (hSpW.trans hSpD) hRest (hSpW ▸ hAfter)
          (spillWrittenModels_mono (fun _ => Or.inl) hWMid) hEvD hFits'
    | _ =>
      obtain ⟨ir1, hS, hEvRest⟩ :=
        evalIRStmtsDirtyWith_plain_some (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
          (fun _ _ _ _ h => by cases h) hEvD
      obtain ⟨hSp1, hM1, hW1⟩ :=
        stepSpillStmtWith_plain_sound walk? hWalk (fun _ _ _ h => by cases h)
          (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (hFits.room facts) hLo hHi hStep hPre hW hS
      obtain ⟨hFits', _⟩ := hFits.plain (plain_keeps hLo hHi hStep hPre hS) hS
      have hRes := ih hTail (hSp1 ▸ hLo) (hSp1 ▸ hHi) (hSp1.trans hSpD) hRest hM1 hW1 hEvRest hFits'
      cases rest with
      | nil => exact ⟨hRes.1, trivial⟩
      | cons _ _ => exact hRes
private theorem boxWrittenInsert_idx {e x : BoxWrite} {ws : List BoxWrite}
    (hm : e ∈ boxWrittenInsert x ws) : e.1 = x.1 ∨ ∃ e0 ∈ ws, e0.1 = e.1 := by
  induction ws generalizing x with
  | nil =>
    simp only [boxWrittenInsert, List.mem_singleton] at hm
    rw [hm]
    exact Or.inl rfl
  | cons hd tl ihW =>
    simp only [boxWrittenInsert] at hm
    split at hm
    · rename_i hOv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOv
      rcases ihW hm with hEq | ⟨e0, he0, he0Eq⟩
      · dsimp only at hEq
        exact Or.inl (hEq.trans hOv.1.1)
      · exact Or.inr ⟨e0, List.mem_cons_of_mem hd he0, he0Eq⟩
    · cases hm with
      | head => exact Or.inr ⟨e, List.mem_cons_self .., rfl⟩
      | tail _ hm' =>
        rcases ihW hm' with hEq | ⟨e0, he0, he0Eq⟩
        · exact Or.inl hEq
        · exact Or.inr ⟨e0, List.mem_cons_of_mem hd he0, he0Eq⟩
private theorem boxWrittenAfterStmt_pres {params : Array VReg} {entryEnv : SpillEnv}
    {pres : VReg → Bool} {bw : List BoxWrite} {s : Stmt}
    (hBWPres : ∀ e ∈ bw, ∃ p, params[e.1]? = some p ∧ pres p = true) :
    ∀ e ∈ boxWrittenAfterStmt params entryEnv pres bw s,
      ∃ p, params[e.1]? = some p ∧ pres p = true := by
  intro e he
  cases s with
  | store sz base o _ | storeImm sz base o _ =>
    dsimp only [boxWrittenAfterStmt] at he
    split at he
    · rename_i hPrB
      split at he
      · rename_i idx cl n ba hFind _
        split at he
        · rcases boxWrittenInsert_idx he with hEq | ⟨e0, he0, he0Eq⟩
          · dsimp only at hEq
            rw [hEq]
            exact ⟨base, findParamIdx_sound hFind, hPrB⟩
          · obtain ⟨p, hp, hpr⟩ := hBWPres e0 he0
            rw [← he0Eq]
            exact ⟨p, hp, hpr⟩
        · exact hBWPres e he
      · exact hBWPres e he
    · exact hBWPres e he
  | call _ _ _ | callTagWord _ _ _ _ | syscall _ _ _ => cases he
  | _ => exact hBWPres e he
private theorem evalIRProgStmts_boxWritten_step {p hs x fuel d} {f : Func} {b : Block}
    {fc : SpillFuncCert} {frameLo : Int} {ss : List Stmt}
    (hb : b ∈ f.blocks.toList) (hSub : ∀ s ∈ ss, s ∈ b.stmts.toList)
    {bw : List BoxWrite} {ir ir' : IRState} {env env' : Host} {D D' : Ptr → Prop}
    (hBW : SpillBoxWrittenModels f.params D ir.vregs bw)
    (hBWPres : ∀ e ∈ bw, ∃ p, f.params[e.1]? = some p ∧ funcPreservesVReg f p = true)
    (hEntMod : ∀ r cl n ba, funcPreservesVReg f r = true →
      fc.summary.calleeEntry.get r = .callerBox cl n ba →
      (SpillVal.callerBox cl n ba).Models (ir.stackPtr.toNat : Int) frameLo (ir.vregs r))
    (hEvD : evalIRStmtsDirtyWith (fun p hs x hf d' => evalIRBlocksDirty p hs x hf fuel d')
      p hs x fuel d ss ir env D = some (D', ir', env')) :
    SpillBoxWrittenModels f.params D' ir'.vregs
      (boxWrittenAfterStmts f.params fc.summary.calleeEntry (funcPreservesVReg f) bw ss) ∧
    (∀ r, funcPreservesVReg f r = true → ir'.vregs r = ir.vregs r) := by
  induction ss generalizing bw ir env D with
  | nil =>
    dsimp only [evalIRStmtsDirtyWith] at hEvD
    cases hEvD
    exact ⟨hBW, fun _ _ => rfl⟩
  | cons s rest ih =>
    have hTail : ∀ t ∈ rest, t ∈ b.stmts.toList := fun t ht => hSub t (List.mem_cons_of_mem _ ht)
    have hDefNe : ∀ r, funcPreservesVReg f r = true → r ∉ s.defRegs := by
      intro r hr
      simp only [funcPreservesVReg, List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hr
      exact of_decide_eq_true ((hr b hb).2 s (hSub s (List.mem_cons_self ..)))
    cases s with
    | syscall dst sym args =>
      dsimp only [evalIRStmtsDirtyWith] at hEvD
      split at hEvD
      all_goals try contradiction
      rename_i rv1 mem1 env1 hSys
      have hV1 : ∀ r, funcPreservesVReg f r = true →
          (retState ir dst rv1 mem1).vregs r = ir.vregs r := fun r hr => by
        cases dst with
        | none => rfl
        | some d0 =>
          have hNe : d0 ≠ r := fun hEq => hDefNe r hr (by simp [Stmt.defRegs, hEq])
          simp [retState, IRState.setVReg, hNe.symm]
      have hSp1 := (retState_fields ir dst rv1 mem1).1
      have ⟨hRes, hV2⟩ := ih hTail (bw := []) (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun r cl n ba hr hCB => by
          rw [hSp1, hV1 r hr]
          exact hEntMod r cl n ba hr hCB) hEvD
      exact ⟨hRes, fun r hr => (hV2 r hr).trans (hV1 r hr)⟩
    | call dst fnLabel args =>
      dsimp only [evalIRStmtsDirtyWith] at hEvD
      split at hEvD
      all_goals try contradiction
      split at hEvD
      all_goals try contradiction
      split at hEvD
      all_goals try contradiction
      rename_i rv1 mem1 env1 hCall
      have hV1 : ∀ r, funcPreservesVReg f r = true →
          (retState ir dst rv1 mem1).vregs r = ir.vregs r := fun r hr => by
        cases dst with
        | none => rfl
        | some d0 =>
          have hNe : d0 ≠ r := fun hEq => hDefNe r hr (by simp [Stmt.defRegs, hEq])
          simp [retState, IRState.setVReg, hNe.symm]
      have hSp1 := (retState_fields ir dst rv1 mem1).1
      have ⟨hRes, hV2⟩ := ih hTail (bw := []) (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun r cl n ba hr hCB => by
          rw [hSp1, hV1 r hr]
          exact hEntMod r cl n ba hr hCB) hEvD
      exact ⟨hRes, fun r hr => (hV2 r hr).trans (hV1 r hr)⟩
    | callTagWord t w fnLabel args =>
      dsimp only [evalIRStmtsDirtyWith] at hEvD
      split at hEvD
      all_goals try contradiction
      split at hEvD
      all_goals try contradiction
      split at hEvD
      all_goals try contradiction
      rename_i a b1 mem1 env1 hCall
      have hV1 : ∀ r, funcPreservesVReg f r = true →
          (((ir.setMem mem1).setVReg t a).setVReg w b1).vregs r = ir.vregs r := fun r hr => by
        have ht : r ≠ t := fun hEq => hDefNe r hr (by simp [Stmt.defRegs, hEq])
        have hw : r ≠ w := fun hEq => hDefNe r hr (by simp [Stmt.defRegs, hEq])
        rw [IRState.setVReg_ne _ _ _ _ hw, IRState.setVReg_ne _ _ _ _ ht]
        rfl
      have hSp1 : (((ir.setMem mem1).setVReg t a).setVReg w b1).stackPtr = ir.stackPtr := rfl
      have ⟨hRes, hV2⟩ := ih hTail (bw := []) (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun r cl n ba hr hCB => by
          rw [hSp1, hV1 r hr]
          exact hEntMod r cl n ba hr hCB) hEvD
      exact ⟨hRes, fun r hr => (hV2 r hr).trans (hV1 r hr)⟩
    | _ =>
      obtain ⟨ir1, hS, hEvRest⟩ :=
        evalIRStmtsDirtyWith_plain_some (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
          (fun _ _ _ _ h => by cases h) hEvD
      have hSp1 := ProgramBlockRefinement.evalIRStmt_sp _ ir ir1 hS
      have hV1 : ∀ r, funcPreservesVReg f r = true → ir1.vregs r = ir.vregs r := fun r hr =>
        evalIRStmt_vreg_of_defReg_ne _ ir ir1 r (hDefNe r hr) hS
      have hBW1 := boxWrittenAfterStmt_sound f.params fc.summary.calleeEntry (funcPreservesVReg f)
        D (ir.stackPtr.toNat : Int) frameLo bw _ ir ir1
        (fun r hr => ⟨hDefNe r hr, fun cl n ba hCB => hEntMod r cl n ba hr hCB⟩) hBW hBWPres hS
      have ⟨hRes, hV2⟩ := ih hTail hBW1
        (boxWrittenAfterStmt_pres (entryEnv := fc.summary.calleeEntry) hBWPres)
        (fun r cl n ba hr hCB => by
          rw [hSp1, hV1 r hr]
          exact hEntMod r cl n ba hr hCB) hEvRest
      exact ⟨hRes, fun r hr => (hV2 r hr).trans (hV1 r hr)⟩
private theorem evalIRProgBlocks_written_sound {acc : SpillCheckOps} {fcert ec hs cert p} {x : Input}
    {walk? : Option SpillWalkSpec} (hWalk : walk?.isSome = cert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (fuel : Nat) : BlocksWrittenWith acc fcert ec hs x cert p walk? fuel := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEval
    unfold evalIRProgBlocks at hEval
    cases hEval
  | succ fuel ih =>
    intro u d hf hfc bid entryEnv ir env rv mem' env' D hd hu hFu hHas hSpD hBlkEnv hMod hW hBW hEntMod hRoom hEval
    have facts := checkSpillProgWith_allocFacts hProg
    have node := node_of_has hFu hHas
    unfold evalIRProgBlocks at hEval
    cases hFind : findBlock? hf.blocks.toList bid with
    | none => rw [hFind] at hEval; cases hEval
    | some blk => ?_
    rw [hFind] at hEval
    dsimp only at hEval
    cases hStmts : evalIRProgBlocks.evalIRProgStmts p CompileProofs.solanaSyscallSem fuel blk.stmts.toList ir env with
    | none => rw [hStmts] at hEval; cases hEval
    | some res => ?_
    obtain ⟨ir1, env1⟩ := res
    rw [hStmts] at hEval
    dsimp only at hEval
    have hFuncH := checkSpillProgWith_at hProg hd hu hFu hHas
    have hBWValid := (checkSpillFuncWith_parts hFuncH).2.2.2.2.2.2.2.2
    have ⟨_, hBWParts⟩ := boxWritesValid_parts hBWValid
    have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := hSpD ▸ sp_4096_toNat (by omega)
    have hBd := nodeSpBounds_mem (initStackSp := x.initStackSp.toNat) (depthsOfNode_mem hd hu)
    obtain ⟨_, exitSt, hRun, hTermChk, hBoxTermChk⟩ := checkSpillBlockWith_at hFuncH hFind hBlkEnv
    obtain ⟨D1, hStmtsD⟩ := ProgramEndToEnd.evalIRStmtsDirty_of_eval (p := p) (hs := hs) (x := x)
      (depth := d) (D := D) hStmts
    have hEqEnd : evalIRStmtsDirtyWith (fun p hs x hf d' => evalIRBlocksDirty p hs x hf fuel d')
        p hs x fuel d blk.stmts.toList ir env D = some (D1, ir1, env1) := hStmtsD
    obtain ⟨hFits, hNeed⟩ := hRoom.block facts node hFind
    have ⟨hExitMod, hSp1, hExitCND, hExitCWd, hBody⟩ := evalIRProgStmts_spill_step_with hWalk hLay hSpHi hProg
      (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg fuel) hu hFu
      (List.mem_of_find?_eq_some hFind) (fun _ h => h) (hSpNat ▸ hBd.1) (hSpNat ▸ hBd.2) hSpD
      hRun hMod hStmts hFits
    obtain ⟨hExitW, hExitCW⟩ := evalIRProgStmts_written_step hWalk hLay hCert hSpLo hSpHi hProg ih hd hu hFu
      (List.mem_of_find?_eq_some hFind) (fun _ h => h) (hSpNat ▸ hBd.1) (hSpNat ▸ hBd.2) hSpD
      hRun hMod hW hEqEnd hFits
    have hBWPresOf : ∀ bid0 e, e ∈ blockBoxWritten hfc bid0 →
        ∃ p, hf.params[e.1]? = some p ∧ funcPreservesVReg hf p = true := by
      intro bid0 e he
      unfold blockBoxWritten at he
      cases hLk : lookupKey hfc.boxWrittenBlocks bid0 with
      | none =>
        rw [hLk] at he
        cases he
      | some bws =>
        rw [hLk] at he
        dsimp only [Option.getD] at he
        unfold lookupKey at hLk
        obtain ⟨kv, hKvMem, hKvEq⟩ := Option.map_eq_some_iff.mp hLk
        have hInMap : bws ∈ hfc.boxWrittenBlocks.map Prod.snd :=
          List.mem_map.mpr ⟨kv, List.mem_of_find?_eq_some hKvMem, hKvEq⟩
        exact (hBWParts bws (List.mem_append_right _ hInMap) e he).2
    obtain ⟨hExitBW, hVreg1⟩ := evalIRProgStmts_boxWritten_step (fc := hfc) (frameLo := cert.frameLo)
      (List.mem_of_find?_eq_some hFind) (fun _ h => h) hBW (hBWPresOf bid) hEntMod hEqEnd
    have hVregBW : ∀ bw, (∀ e ∈ bw, ∃ p, hf.params[e.1]? = some p ∧ funcPreservesVReg hf p = true) →
        SpillBoxWrittenModels hf.params D1 ir1.vregs bw →
        SpillBoxWrittenModels hf.params D1 ir.vregs bw := by
      intro bw hPr hM e he
      obtain ⟨p, hp, hCl⟩ := hM e he
      obtain ⟨p', hp', hpr⟩ := hPr e he
      have hpeq : p' = p := Option.some.inj (hp'.symm.trans hp)
      subst hpeq
      exact ⟨p', hp, by simpa only [hVreg1 p' hpr] using hCl⟩
    by_cases hX : ∃ v, evalIRTerm blk.term ir1 = .ret v ∨ ∃ w, evalIRTerm blk.term ir1 = .retTagWord v w
    · obtain ⟨v, hv⟩ := hX
      have hRvEq : rv = v := by
        rcases hv with h | ⟨_, h⟩
        all_goals rw [h] at hEval; cases hEval; rfl
      subst hRvEq
      have hChk : ∃ rvReg, rv = ir1.vregs rvReg ∧ checkSpillRet hfc exitSt cert.useAccWalk rvReg = true ∧
          checkSpillBoxRet hfc exitSt.1
            (boxWrittenAfterStmts hf.params hfc.summary.calleeEntry (funcPreservesVReg hf)
              (blockBoxWritten hfc bid) blk.stmts.toList) rvReg = true := by
        cases ht : blk.term
        all_goals rw [ht] at hv hTermChk hBoxTermChk
        all_goals simp only [evalIRTerm] at hv
        all_goals rcases hv with h | ⟨_, h⟩
        all_goals try split at h
        all_goals try contradiction
        all_goals cases h
        · exact ⟨_, rfl, by simpa only [checkSpillTerm] using hTermChk,
            by simpa only [checkSpillBoxTerm] using hBoxTermChk⟩
        · simp only [checkSpillTerm, Bool.and_eq_true] at hTermChk
          exact ⟨_, rfl, hTermChk.1.1, by simpa only [checkSpillBoxTerm] using hBoxTermChk⟩
      obtain ⟨rvReg, rfl, hTermChk, hBoxTermChk⟩ := hChk
      have hDone : evalIRBlocksDirty p hs x hf (fuel + 1) d bid ir env D = D1 := by
        dsimp only [evalIRBlocksDirty]
        simp only [hFind, hStmtsD]
        rcases hv with h | ⟨_, h⟩
        all_goals rw [h]
      rw [hDone]
      simp only [checkSpillRet, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hTermChk
      simp only [checkSpillBoxRet, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hBoxTermChk
      have hRv0Range : ir1.vregs rvReg = 0 →
          (spillRange (exitSt.1.get rvReg)).1 ≤ 0 ∧ 0 ≤ (spillRange (exitSt.1.get rvReg)).2 := by
        intro hRv0
        have hR : (spillRange (exitSt.1.get rvReg)).1 ≤ ((ir1.vregs rvReg).toNat : Int) ∧
            ((ir1.vregs rvReg).toNat : Int) ≤ (spillRange (exitSt.1.get rvReg)).2 := by
          cases walk? with
          | none => exact spillRange_models (ir1.stackPtr.toNat : Int) cert.frameLo _ _ (hExitMod.2 rvReg)
          | some ws =>
            obtain ⟨_, _, _, k, _, _, hRegs⟩ := hExitMod
            exact spillRange_modelsWalk (ir1.stackPtr.toNat : Int) cert.frameLo _ _ (hRegs rvReg)
        have hZ : ((ir1.vregs rvReg).toNat : Int) = 0 := by simp [hRv0]
        omega
      have hRvNe0C : ir1.vregs rvReg ≠ 0 → exitSt.1.get rvReg ≠ .const 0 := fun hRv1 hC0 => by
        have hM : (SpillVal.const 0).Models (ir1.stackPtr.toNat : Int) cert.frameLo (ir1.vregs rvReg) := by
          cases walk? with
          | none => simpa [hC0] using hExitMod.2 rvReg
          | some ws =>
            obtain ⟨_, _, _, k, _, _, hRegs⟩ := hExitMod
            simpa [hC0, SpillVal.ModelsWalk] using hRegs rvReg
        exact hRv1 hM
      have hPrC := fun e he => (hBWParts hfc.calleeBoxWrites
        (List.mem_append_left _ (List.mem_cons_self ..)) e he).2
      have hPr0 := fun e he => (hBWParts hfc.calleeBoxWritesEq0
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) e he).2
      have hPr1 := fun e he => (hBWParts hfc.calleeBoxWritesNe0
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) e he).2
      refine ⟨hSp1 ▸ writtenLe_sound hTermChk.1.1.1.1.2 hExitW,
        fun hRv0 => hSp1 ▸ writtenLe_sound
          (hTermChk.1.1.1.2.resolve_left (by
            have := hRv0Range hRv0
            simp only [decide_eq_false_iff_not]
            omega)) hExitW,
        fun hRv1 => hSp1 ▸ writtenLe_sound (hTermChk.1.1.2.resolve_left (hRvNe0C hRv1)) hExitW,
        hVregBW _ hPrC (boxWrittenLe_sound hBoxTermChk.1.1 (fun e he => (hPrC e he).imp fun _ h => h.1) hExitBW),
        fun hRv0 => hVregBW _ hPr0 (boxWrittenLe_sound
          (hBoxTermChk.1.2.resolve_left (by
            have := hRv0Range hRv0
            simp only [decide_eq_false_iff_not]
            omega))
          (fun e he => (hPr0 e he).imp fun _ h => h.1) hExitBW),
        fun hRv1 => hVregBW _ hPr1 (boxWrittenLe_sound
          (hBoxTermChk.2.resolve_left (hRvNe0C hRv1))
          (fun e he => (hPr1 e he).imp fun _ h => h.1) hExitBW)⟩
    cases hTerm : evalIRTerm blk.term ir1 with
    | trap => rw [hTerm] at hEval; cases hEval
    | ret v => exact absurd ⟨v, Or.inl hTerm⟩ hX
    | retTagWord v w => exact absurd ⟨v, Or.inr ⟨w, hTerm⟩⟩ hX
    | jump tgt args =>
      rw [hTerm] at hEval
      dsimp only at hEval
      dsimp only [evalIRBlocksDirty]
      simp only [hFind, hStmtsD]
      cases hTgt : findBlock? hf.blocks.toList tgt with
      | none => rw [hTgt] at hEval; cases hEval
      | some tb => ?_
      rw [hTgt] at hEval
      dsimp only at hEval
      by_cases hTgtSz : (args.size == tb.params.size) = true
      case neg => rw [ite_eq_right hTgtSz] at hEval; cases hEval
      rw [ite_eq_left hTgtSz] at hEval
      have hLen : args.size = tb.params.size := by simpa using hTgtSz
      obtain ⟨tgtEnv, hTgtEnv, hTgtMod, hTgtW⟩ := checkSpillTerm_jump (!hfc.summary.fixesWalkIdx) none
        hWalk hTermChk hExitMod hExitW hExitCW hExitCND hExitCWd hTerm hTgt
      have hSpB : (LowerProofs.bindBlockParams tb.params args ir1).stackPtr = ir.stackPtr := by
        simpa [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using hSp1
      have hTgtBWLe : boxWrittenLe
          (boxWrittenAfterStmts hf.params hfc.summary.calleeEntry (funcPreservesVReg hf)
            (blockBoxWritten hfc bid) blk.stmts.toList) (blockBoxWritten hfc tgt) = true := by
        cases ht : blk.term
        all_goals rw [ht] at hTerm hBoxTermChk
        all_goals simp only [evalIRTerm] at hTerm
        all_goals try split at hTerm
        all_goals try contradiction
        all_goals simp only [checkSpillBoxTerm, Bool.and_eq_true] at hBoxTermChk
        all_goals cases hTerm
        · exact hBoxTermChk
        · exact hBoxTermChk.1
        · exact hBoxTermChk.2
        · exact hBoxTermChk.1
        · exact hBoxTermChk.2
        · exact hBoxTermChk.1
        · exact hBoxTermChk.2
      have hBindVreg : ∀ r, funcPreservesVReg hf r = true →
          (LowerProofs.bindBlockParams tb.params args ir1).vregs r = ir.vregs r := fun r hr => by
        have hNotIn : ∀ p ∈ tb.params.toList, p ≠ r := by
          have hr' := hr
          simp only [funcPreservesVReg, List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hr'
          exact (hr' tb (List.mem_of_find?_eq_some hTgt)).1
        have hEq1 : (LowerProofs.bindBlockParams tb.params args ir1).vregs r = ir1.vregs r := by
          unfold LowerProofs.bindBlockParams
          exact bindParallelVals_vregs_ne (fun kv hMem => hNotIn kv.1 (List.of_mem_zip hMem).1)
        exact hEq1.trans (hVreg1 r hr)
      have hTgtBW : SpillBoxWrittenModels hf.params D1
          (LowerProofs.bindBlockParams tb.params args ir1).vregs (blockBoxWritten hfc tgt) := by
        have h1 := boxWrittenLe_sound hTgtBWLe (fun e he => (hBWPresOf tgt e he).imp fun _ h => h.1) hExitBW
        intro e he
        obtain ⟨p, hp, hCl⟩ := h1 e he
        obtain ⟨p', hp', hpr⟩ := hBWPresOf tgt e he
        have hpeq : p' = p := Option.some.inj (hp'.symm.trans hp)
        subst hpeq
        exact ⟨p', hp, by simpa only [hBindVreg p' hpr, hVreg1 p' hpr] using hCl⟩
      have hTgtRes := ih u d hf hfc tgt tgtEnv (LowerProofs.bindBlockParams tb.params args ir1) env1
        rv mem' env' D1 hd hu hFu hHas (hSpB.trans hSpD) hTgtEnv
        (by simpa [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using spillEnvModels_dropK hTgtMod)
        (by simpa [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using hTgtW)
        hTgtBW (fun r cl n ba hr hCB => by
          rw [hSpB, hBindVreg r hr]
          exact hEntMod r cl n ba hr hCB) (by
          have hBind : (LowerProofs.bindBlockParams tb.params args ir1).mem = ir1.mem := by
            simp [LowerProofs.bindBlockParams, bindParallelVals_mem]
          exact hBind.symm ▸ (hRoom.jump hBody hNeed (AllocBound.jump_target hTerm)).1) hEval
      simp only [hTerm, hTgt, hTgtSz]
      have hFixBW : ∀ bw, (∀ e ∈ bw, ∃ p, hf.params[e.1]? = some p ∧ funcPreservesVReg hf p = true) →
          SpillBoxWrittenModels hf.params (evalIRBlocksDirty p hs x hf fuel d tgt
            (LowerProofs.bindBlockParams tb.params args ir1) env1 D1)
            (LowerProofs.bindBlockParams tb.params args ir1).vregs bw →
          SpillBoxWrittenModels hf.params (evalIRBlocksDirty p hs x hf fuel d tgt
            (LowerProofs.bindBlockParams tb.params args ir1) env1 D1) ir.vregs bw := by
        intro bw hPr hM e he
        obtain ⟨p, hp, hCl⟩ := hM e he
        obtain ⟨p', hp', hpr⟩ := hPr e he
        have hpeq : p' = p := Option.some.inj (hp'.symm.trans hp)
        subst hpeq
        exact ⟨p', hp, by simpa only [hBindVreg p' hpr] using hCl⟩
      exact ⟨hSpB ▸ hTgtRes.1, fun h0 => hSpB ▸ hTgtRes.2.1 h0, fun h1 => hSpB ▸ hTgtRes.2.2.1 h1,
        hFixBW _ (fun e he => (hBWParts hfc.calleeBoxWrites
          (List.mem_append_left _ (List.mem_cons_self ..)) e he).2) hTgtRes.2.2.2.1,
        fun h0 => hFixBW _ (fun e he => (hBWParts hfc.calleeBoxWritesEq0
          (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) e he).2)
          (hTgtRes.2.2.2.2.1 h0),
        fun h1 => hFixBW _ (fun e he => (hBWParts hfc.calleeBoxWritesNe0
          (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) e he).2)
          (hTgtRes.2.2.2.2.2 h1)⟩
private theorem nodeCerts_tot {fcert ec hs p u hc} (hCert : checkCertFrames fcert ec hs = true)
    (hMem : hc ∈ nodeCerts ec hs p u) : fcTotal hc ≤ fcert.maxFrameBytes := by
  obtain ⟨hEc, hHs⟩ := checkCertFrames_parts hCert
  cases u with
  | zero =>
    simp only [nodeCerts, List.mem_singleton] at hMem
    exact hMem ▸ hEc
  | succ i =>
    simp only [nodeCerts] at hMem
    split at hMem
    · exact hHs hc (List.mem_filter.mp hMem).1
    · cases hMem
private def SavedAncestors (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input)
    (d u : Nat) (saved : List (UInt64 × Nat × Nat)) : Prop :=
  ∀ fr ∈ saved, ∃ dist anc ancFc, 1 ≤ dist ∧ dist ≤ d ∧ anc ∈ ancestorsAtDist p u dist ∧
    ancFc ∈ nodeCerts ec hs p anc ∧
    fr = (x.initStackSp + 4096 * UInt64.ofNat (d - dist), fcBase ancFc, fcTotal ancFc)
private theorem frameRelInterval_mem {shift : Int} {hc : FuncCert} {spFrame : UInt64} {sp : Int} {a : Ptr}
    (hTot : fcTotal hc ≤ 4096) (hLo : fcTotal hc ≤ spFrame.toNat) (hHi : spFrame.toNat < 2 ^ 64)
    (hEq : (spFrame.toNat : Int) = sp + shift) (hSpill : inFrameSpill spFrame (fcBase hc) (fcTotal hc) a) :
    ∃ iv, frameRelInterval shift hc = some iv ∧ sp + iv.1 ≤ (a.toNat : Int) ∧ (a.toNat : Int) < sp + iv.2 := by
  obtain ⟨hLt, haLo, haHi⟩ := inFrameSpill_bounds_gen hLo hHi hTot hSpill
  exact ⟨(shift - fcTotal hc, shift - fcBase hc), by simp [frameRelInterval, hLt], by omega, by omega⟩
private theorem frameSpillPrivate_mem_allReachSpills {p fcert ec hs} {x : Input} {d u : Nat} {a : Ptr}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hd : d ≤ fcert.maxDepth) (hu : u ∈ reachNodesAtDepth p d)
    (hIn : frameSpillPrivate p fcert ec hs x.initStackSp a) :
    ∃ iv ∈ allReachSpillIntervalsFor p fcert ec hs u,
      (x.initStackSp.toNat : Int) + 4096 * (d : Int) + iv.1 ≤ (a.toNat : Int) ∧
      (a.toNat : Int) < (x.initStackSp.toNat : Int) + 4096 * (d : Int) + iv.2 := by
  obtain ⟨d', hc', v, ⟨hd', hv, hMemV⟩, hSpill⟩ := hIn
  have hFcB := nodeCerts_tot hCert hMemV
  have hTot := Nat.le_trans hFcB hMaxF
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpNat := sp_4096_toNat (sp := x.initStackSp) (d := d') (by omega)
  obtain ⟨iv, hIv, hLo, hHi⟩ := frameRelInterval_mem (shift := 4096 * ((d' : Int) - (d : Int)))
    (sp := (x.initStackSp.toNat : Int) + 4096 * (d : Int)) hTot (by omega) (by omega) (by omega) hSpill
  refine ⟨iv, ?_, hLo, hHi⟩
  simp only [allReachSpillIntervalsFor, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨d, depthsOfNode_mem hd hu, d', Nat.lt_succ_of_le hd', v, hv, hc', hMemV, hIv⟩
private theorem reach_activeAndSaved_mem_ancSpills {fcert p ec hs} {x : Input} {fc : FuncCert}
    {d u : Nat} {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {a : Ptr}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hd : d ≤ fcert.maxDepth) (hSp : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hCU : fc ∈ nodeCerts ec hs p u) (hSav : SavedAncestors p ec hs x d u saved)
    (hAct : ActiveAndSaved fc ir.stackPtr saved a) :
    ∃ iv ∈ ancSpillIntervals p fcert ec hs u,
      (ir.stackPtr.toNat : Int) + iv.1 ≤ (a.toNat : Int) ∧
      (a.toNat : Int) < (ir.stackPtr.toNat : Int) + iv.2 := by
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d :=
    hSp ▸ sp_4096_toNat (by omega)
  rcases hAct with hCur | ⟨fr, hFrMem, hFrSpill⟩
  · have hFcB := nodeCerts_tot hCert hCU
    have hTot := Nat.le_trans hFcB hMaxF
    obtain ⟨iv, hIv, hLo, hHi⟩ := frameRelInterval_mem (shift := -(4096 * ((0 : Nat) : Int)))
      (sp := (ir.stackPtr.toNat : Int)) hTot (by omega) (by omega) (by omega) hCur
    refine ⟨iv, ?_, hLo, hHi⟩
    simp only [ancSpillIntervals, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    exact ⟨0, Nat.succ_pos _, u, by simp [ancestorsAtDist], fc, hCU, hIv⟩
  · obtain ⟨dist, anc, ancFc, h1, hLe, hAnc, hAFc, hEq⟩ := hSav fr hFrMem
    subst hEq
    dsimp only at hFrSpill
    have hFcB := nodeCerts_tot hCert hAFc
    have hTot := Nat.le_trans hFcB hMaxF
    have hFrNat := sp_4096_toNat (sp := x.initStackSp) (d := d - dist) (by omega)
    obtain ⟨iv, hIv, hLo, hHi⟩ := frameRelInterval_mem (shift := -(4096 * (dist : Int)))
      (sp := (ir.stackPtr.toNat : Int)) hTot (by omega) (by omega) (by omega) hFrSpill
    refine ⟨iv, ?_, hLo, hHi⟩
    simp only [ancSpillIntervals, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    exact ⟨dist, Nat.lt_succ_of_le (Nat.le_trans hLe hd), anc, hAnc, ancFc, hAFc, hIv⟩
private abbrev CalAncDisjoint (acc : SpillCheckOps) (fcert : FrameLayoutCert) (ec : FuncCert)
    (hs : List FuncCert) (p : Program) (x : Input) : Prop :=
  ∀ (u d : Nat) (f : Func) (fc : FuncCert) (saved : List (UInt64 × Nat × Nat))
    (spLo spHi : Int) (sa : Nat) (env : SpillEnv) (calW : List (Int × Int))
    (dst : Option VReg) (fnLabel : String) (args : Array VReg) (ir : IRState),
    d ≤ fcert.maxDepth → u ∈ reachNodesAtDepth p d → funcOfNode p u = some f →
    fc ∈ nodeCerts ec hs p u → SavedAncestors p ec hs x d u saved →
    ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d →
    acc.acc u spLo spHi sa env calW (.call dst fnLabel args) = true →
    ∀ iv ∈ calW, ∀ a : Ptr,
    (ir.stackPtr.toNat : Int) + iv.1 ≤ (a.toNat : Int) →
    (a.toNat : Int) < (ir.stackPtr.toNat : Int) + iv.2 →
    ¬ ActiveAndSaved fc ir.stackPtr saved a
private theorem call_resume_spill_sound {acc fcert cert p ec hs} {x : Input}
    {u d fuel : Nat} {spLo spHi : Int} {sa : Nat} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {b : Block}
    {preSt postSt : SpillEnv × List (Int × Int) × Bool} {dst? : Option VReg} {fnLabel : String}
    {args : Array VReg} {D : Ptr → Prop} {ir : IRState} {env : Host} {hf : Func}
    {rv : UInt64} {mem' : Ptr → UInt8} {env' : Host} {k? : Option Nat}
    (walk? : Option SpillWalkSpec := none) (hWalk : walk?.isSome = cert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (hCalAnc : CalAncDisjoint acc fcert ec hs p x)
    (hd : d ≤ fcert.maxDepth) (hu : u ∈ reachNodesAtDepth p d) (hFu : funcOfNode p u = some f)
    (hCU : fc ∈ nodeCerts ec hs p u) (hSav : SavedAncestors p ec hs x d u saved)
    (hb : b ∈ f.blocks.toList) (hStmt : CallsIn b fnLabel)
    (hSp0 : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir walk? preSt.2.2 k?)
    (hW : SpillWrittenModels D ir.stackPtr preSt.2.1)
    (hStep : stepSpillCallWith acc cert u spLo spHi sa preSt dst? fnLabel args = some postSt)
    (hFind : findHelper? p.helpers.toList fnLabel = some hf)
    (hCall : firstResult (evalIRProgBlocks p CompileProofs.solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes)
      env) = some (rv, mem', env'))
    (hRoom : Room fcert.maxDepth cert.allocLo ir.mem ((needOf cert.need 1 hf).getD 0 0)) :
    SpillEnvModels ((retState ir dst? rv mem').stackPtr.toNat : Int) cert.frameLo postSt.1
      (retState ir dst? rv mem') walk? postSt.2.2 k? ∧
    (retState ir dst? rv mem').stackPtr = ir.stackPtr ∧
    SpillWrittenModels (CertifiedAdmissibility.callNextDirty p hs x fc d saved D ir env hf args fuel)
      (retState ir dst? rv mem').stackPtr postSt.2.1 ∧
    CondWrittenModels (CertifiedAdmissibility.callNextDirty p hs x fc d saved D ir env hf args fuel)
      (retState ir dst? rv mem') postSt.2.1
      (lastCallCondWrites cert spLo spHi postSt.1 [.call dst? fnLabel args]) ∧
    CondNonDupModels walk? (retState ir dst? rv mem')
      (lastCallCondNonDup cert [.call dst? fnLabel args]) :=
  call_written_step (P := fun a => D a ∧ ActiveAndSaved fc ir.stackPtr saved a)
    hWalk hLay hCert hSpLo hSpHi hProg
    (evalIRProgBlocks_written_sound hWalk hLay hCert hSpLo hSpHi hProg fuel)
    hd hu hFu hb hStmt hSp0 hLo hHi hPre hW hStep hFind hCall hRoom (fun _ h => h.1)
    fun _ hAcc iv hIv a hALo hAHi ⟨_, hAct⟩ =>
      hCalAnc u d f fc saved spLo spHi sa preSt.1 _ dst? fnLabel args ir
        hd hu hFu hCU hSav hSp0 hAcc iv hIv a hALo hAHi hAct
/-- Operational IR reachability from `(p, x)`, independent of spill certificates. -/
inductive IRReach (p : Program) (x : Input) :
    Func → Location → IRState → Host → Prop where
  | entry : IRReach p x p.entry (.block 0)
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) x.hostState
  | body {f bid ir env b} :
      IRReach p x f (.block bid) ir env →
      findBlock? f.blocks.toList bid = some b →
      IRReach p x f (.stmts b.stmts.toList) ir env
  | plain {f s ss ir env ir'} :
      IRReach p x f (.stmts (s :: ss)) ir env →
      evalIRStmt s ir = some ir' →
      IRReach p x f (.stmts ss) ir' env
  | syscall {f dst sym args ss ir env rv mem' env'} :
      IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env →
      CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
      IRReach p x f (.stmts ss) (retState ir dst rv mem') env'
  | callee {f dst name args ss ir env hf} :
      IRReach p x f (.stmts (.call dst name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      IRReach p x hf (.block 0)
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env
  | resume {f dst name args ss ir env hf fuel rv mem' env'} :
      IRReach p x f (.stmts (.call dst name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      evalIRProgBlocks p CompileProofs.solanaSyscallSem hf fuel 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env = .halted rv mem' env' →
      IRReach p x f (.stmts ss) (retState ir dst rv mem') env'
  | calleeTagWord {f t w name args ss ir env hf} :
      IRReach p x f (.stmts (.callTagWord t w name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      IRReach p x hf (.block 0)
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env
  | resumeTagWord {f t w name args ss ir env hf fuel a b mem' env'} :
      IRReach p x f (.stmts (.callTagWord t w name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      evalIRProgBlocks p CompileProofs.solanaSyscallSem hf fuel 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env = .haltedTagWord a b mem' env' →
      IRReach p x f (.stmts ss) (((ir.setMem mem').setVReg t a).setVReg w b) env'
  | jump {f bid ir env b fuel ir' env' tgt args tb} :
      IRReach p x f (.block bid) ir env →
      findBlock? f.blocks.toList bid = some b →
      evalIRProgBlocks.evalIRProgStmts p CompileProofs.solanaSyscallSem fuel b.stmts.toList ir env =
        some (ir', env') →
      evalIRTerm b.term ir' = .jump tgt args →
      findBlock? f.blocks.toList tgt = some tb → args.size = tb.params.size →
      IRReach p x f (.block tgt) (bindBlockParams tb.params args ir') env'
/-- Every certified `Reach` state is operationally reachable in `IRReach`. -/
theorem reach_to_irReach {p ec hs x f fc d saved loc ir env}
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    IRReach p x f loc ir env := by
  induction hr with
  | entry => exact .entry
  | body _ hb ih => exact .body ih hb
  | plain _ hs ih => exact .plain ih hs
  | syscall _ hs ih => exact .syscall ih hs
  | callee _ hFind hSz _ _ ih => exact .callee ih hFind hSz
  | resume _ hFind hSz hCall ih => exact .resume ih hFind hSz hCall
  | calleeTagWord _ hFind hSz _ _ ih => exact .calleeTagWord ih hFind hSz
  | resumeTagWord _ hFind hSz hCall ih => exact .resumeTagWord ih hFind hSz hCall
  | jump _ hb he ht htb hSz ih => exact .jump ih hb he ht htb hSz
private def LocInProg (p : Program) (f : Func) : Location → Prop
  | .block _ => f ∈ p.entry :: p.helpers.toList
  | .stmts ss => f ∈ p.entry :: p.helpers.toList ∧ ∃ b ∈ f.blocks.toList, ∀ s ∈ ss, s ∈ b.stmts.toList
theorem IRReach.loc_in_prog {p x f loc ir env} (hr : IRReach p x f loc ir env) :
    LocInProg p f loc := by
  induction hr with
  | entry => exact List.mem_cons_self ..
  | body _ hb ih => exact ⟨ih, _, List.mem_of_find?_eq_some hb, fun _ h => h⟩
  | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih | resumeTagWord _ _ _ _ ih =>
    obtain ⟨hf, b, hb, hSub⟩ := ih
    exact ⟨hf, b, hb, fun s h => hSub s (List.mem_cons_of_mem _ h)⟩
  | callee _ hFind _ _ | calleeTagWord _ hFind _ _ =>
    exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hFind)
  | jump _ _ _ _ _ _ ih => exact ih
private theorem valModelsOpt_range {walk? : Option SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {v : SpillVal} {w : UInt64} (hMod : ValModelsOpt walk? k sp frameLo v w) :
    (spillRange v).1 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ (spillRange v).2 := by
  cases walk? with
  | none => exact spillRange_models sp frameLo v w hMod
  | some ws => exact spillRange_modelsWalk sp frameLo v w hMod
private def ValCallerBoxSafe (saved : List (UInt64 × Nat × Nat)) (D : Ptr → Prop)
    (v : SpillVal) (w : UInt64) : Prop :=
  match v with
  | .callerBox clean n _ =>
      (∀ k < n, ∀ fr ∈ saved, ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 (w + UInt64.ofNat k)) ∧
      (clean = true → ∀ k < n, ¬ D (w + UInt64.ofNat k))
  | _ => True
private def EnvCallerBoxSafe (saved : List (UInt64 × Nat × Nat)) (D : Ptr → Prop)
    (env : SpillEnv) (ir : IRState) : Prop :=
  (∀ r : VReg, ValCallerBoxSafe saved D (env.get r) (ir.vregs r)) ∧
  (∀ sl ∈ env.stackSlots, sl.2.isCallerBox = false) ∧
  (∀ bs ∈ env.boxSlots, bs.2.2.isCallerBox = false)
/-- The frame spills are below the stack pointer of the deepest frame. -/
theorem frameSpillPrivate_bounds {p fcert ec hs initStackSp a}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ initStackSp.toNat)
    (hSpHi : initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hIn : frameSpillPrivate p fcert ec hs initStackSp a) :
    STACK_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < initStackSp.toNat + 4096 * fcert.maxDepth := by
  obtain ⟨d, hc, u, ⟨hd, _, hMem⟩, hSpill⟩ := hIn
  have hTot := nodeCerts_tot hCert hMem
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpNat := sp_4096_toNat (sp := initStackSp) (d := d) (by omega)
  have inside := inFrameSpill_bounds (by omega) (by omega) hSpill
  exact ⟨inside.1, by omega⟩
private def BoxOpsValid (acc : SpillCheckOps) (fcert : FrameLayoutCert) (ec : FuncCert)
    (hs : List FuncCert) (p : Program) (x : Input) : Prop :=
  (∀ a, x.privateRegion a → backendPrivate a) ∧
  (∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
    ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a) ∧
  (∀ u ivs, acc.boxSpills u = some ivs →
    ivs = (ancSpillIntervals p fcert ec hs u, allReachSpillIntervalsFor p fcert ec hs u) ∧
    (∀ a, x.privateRegion a → frameSpillPrivate p fcert ec hs x.initStackSp a))
private theorem valCallerBoxSafe_mono {saved : List (UInt64 × Nat × Nat)} {D D' : Ptr → Prop}
    {v : SpillVal} {w : UInt64} (hSub : ∀ a, D' a → D a) (h : ValCallerBoxSafe saved D v w) :
    ValCallerBoxSafe saved D' v w := by
  cases v
  all_goals try exact trivial
  exact ⟨h.1, fun hc k hk hD' => h.2 hc k hk (hSub _ hD')⟩
private theorem valCallerBoxSafe_of_not_box {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {v : SpillVal} {w : UInt64} (h : v.isCallerBox = false) : ValCallerBoxSafe saved D v w := by
  cases v
  all_goals try exact trivial
  exact Bool.noConfusion h
private theorem valCallerBoxSafe_of_above_stack {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {clean : Bool} {ba : BoxZone} {n : Nat} {w : UInt64}
    (hSavBP : ∀ fr ∈ saved, ∀ a, inFrameSpill fr.1 fr.2.1 fr.2.2 a → backendPrivate a)
    (hDBP : ∀ a, D a → backendPrivate a)
    (hAbove : ∀ k < n, STACK_MEM_HI.toNat ≤ (w + UInt64.ofNat k).toNat) :
    ValCallerBoxSafe saved D (.callerBox clean n ba) w := by
  refine ⟨fun k hk fr hFr hIn => ?_, fun _ k hk hD => ?_⟩
  · have hBP := hSavBP fr hFr _ hIn
    have hGe := hAbove k hk
    have := hBP.2
    omega
  · have hBP := hDBP _ hD
    have hGe := hAbove k hk
    have := hBP.2
    omega
private theorem u64_add_ofNat_above_stack {w : UInt64} {n : Nat}
    (hLo : 0x400000000 ≤ w.toNat) (hHi : w.toNat + n < 2 ^ 64) :
    ∀ k < n, STACK_MEM_HI.toNat ≤ (w + UInt64.ofNat k).toNat := by
  intro k hk
  have hAdd : (w + UInt64.ofNat k).toNat = w.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have _ : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  omega
private theorem valCallerBoxSafe_le {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {walk? : Option SpillWalkSpec} {kw : Nat} {sp frameLo : Int} {a b : SpillVal} {w : UInt64}
    (hSavBP : ∀ fr ∈ saved, ∀ a, inFrameSpill fr.1 fr.2.1 fr.2.2 a → backendPrivate a)
    (hDBP : ∀ a, D a → backendPrivate a)
    (hMod : ValModelsOpt walk? kw sp frameLo a w)
    (hSafe : ValCallerBoxSafe saved D a w) (hLe : SpillVal.le a b = true) :
    ValCallerBoxSafe saved D b w := by
  cases b with
  | callerBox clean n ba =>
    unfold SpillVal.le at hLe
    split at hLe
    · rename_i hT
      simp only [Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with (rfl | hUnk) | rfl
      · cases walk?
        all_goals exact False.elim hMod
      · cases hUnk
      · exact hSafe
    · have hFromAddr : ∀ (v : SpillVal) (l h : Int),
          spillAddr v = .inputPtr l h →
          (ba == .any && decide (0 < n ∧ 0 ≤ l ∧ l ≤ h ∧ 0x400000000 + h + (n : Int) < 2 ^ 64)) = true →
          ValModelsOpt walk? kw sp frameLo v w →
          ValCallerBoxSafe saved D (.callerBox clean n ba) w := by
        intro v l h hAddr hV hMV
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV
        have ⟨_, hl, hlh, hHi⟩ := hV.2
        have hAM : v.Models sp frameLo w := by
          cases v
          all_goals try exact SpillVal.noConfusion hAddr
          all_goals cases walk?
          all_goals exact hMV
        unfold SpillVal.Models at hAM
        rw [hAddr] at hAM
        exact valCallerBoxSafe_of_above_stack hSavBP hDBP (u64_add_ofNat_above_stack (by omega) (by omega))
      cases a with
      | callerBox c1 m b1 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hLe
        refine ⟨fun k hk => hSafe.1 k (Nat.lt_of_lt_of_le hk hLe.2), fun hc k hk => ?_⟩
        have hc1 : c1 = true := hLe.1.1.resolve_left (by simp [hc])
        exact hSafe.2 hc1 k (Nat.lt_of_lt_of_le hk hLe.2)
      | accWalk b1 k1 =>
        cases b1 with
        | true =>
          dsimp only at hLe
          cases hAddr : spillAddr (SpillVal.accWalk true k1) with
          | inputPtr l h =>
            rw [hAddr] at hLe
            exact hFromAddr _ l h hAddr hLe hMod
          | _ =>
            rw [hAddr] at hLe
            exact Bool.noConfusion hLe
        | false =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
          have ⟨_, hLe'⟩ := hLe.2
          have hBd : 0x400000000 ≤ w.toNat ∧ w.toNat + n < 2 ^ 64 := by
            cases walk? with
            | none =>
              cases k1 with
              | accRead r1 =>
                simp only [WalkKind.maxOff] at hLe'
                simp only [ValModelsOpt, SpillVal.Models, spillAddr] at hMod
                omega
              | _ => exact False.elim hMod
            | some ws =>
              exact accWalk_accRead_of_kind hMod hLe'
          exact valCallerBoxSafe_of_above_stack hSavBP hDBP (u64_add_ofNat_above_stack hBd.1 hBd.2)
      | accWalkOff k1 o1 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
        have hPos := hLe.1
        have hOB : 0 ≤ o1 ∧ o1 + (n : Int) ≤ k1.maxOff := by
          rcases hLe.2 with ⟨_, hO0, hHi⟩ | ⟨_, hSpan⟩
          · exact ⟨hO0, hHi⟩
          · exact isNonDupBodySpan_bounds hSpan
        have hBd : 0x400000000 ≤ w.toNat ∧ w.toNat + n < 2 ^ 64 := by
          cases walk? with
          | none =>
            cases k1 with
            | accRead r1 =>
              have hLe' := hOB.2
              simp only [WalkKind.maxOff] at hLe'
              simp only [ValModelsOpt, SpillVal.Models, spillAddr] at hMod
              omega
            | _ => exact False.elim hMod
          | some ws =>
            have hB := accWalkOff_bounds hPos hMod hOB
            exact ⟨hB.2, hB.1⟩
        exact valCallerBoxSafe_of_above_stack hSavBP hDBP (u64_add_ofNat_above_stack hBd.1 hBd.2)
      | _ =>
        dsimp only at hLe
        cases hAddr : spillAddr _ with
        | inputPtr l h =>
          rw [hAddr] at hLe
          exact hFromAddr _ l h hAddr hLe hMod
        | _ =>
          rw [hAddr] at hLe
          exact Bool.noConfusion hLe
  | _ => exact trivial
private theorem callerBox_models_of_opt {walk? : Option SpillWalkSpec} {kw : Nat} {sp frameLo : Int}
    {clean : Bool} {n : Nat} {ba : BoxZone} {w : UInt64}
    (hMod : ValModelsOpt walk? kw sp frameLo (.callerBox clean n ba) w) :
    (SpillVal.callerBox clean n ba).Models sp frameLo w := by
  cases walk? with
  | none => exact hMod
  | some ws =>
    cases ba with
    | hdrSafe => exact hMod.1
    | any | belowAcc => exact hMod
private theorem valCallerBoxSafe_add_u64 {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {clean : Bool} {ba : BoxZone} {n d : Nat} {w z : UInt64}
    (hNW : w.toNat + n ≤ 2 ^ 64) (hZ : z.toNat ≤ d) (hd : d ≤ n)
    (hSafe : ValCallerBoxSafe saved D (.callerBox clean n ba) w) :
    ValCallerBoxSafe saved D (.callerBox clean (n - d) ba) (w + z) := by
  have hEq : ∀ k < n - d, (w + z) + UInt64.ofNat k = w + UInt64.ofNat (z.toNat + k) := fun k hk => by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  exact ⟨fun k hk => (hEq k hk) ▸ hSafe.1 (z.toNat + k) (by omega),
    fun hc k hk => (hEq k hk) ▸ hSafe.2 hc (z.toNat + k) (by omega)⟩
private theorem valCallerBoxSafe_shiftCore {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {walk? : Option SpillWalkSpec} {kw : Nat} {sp spLo spHi frameLo : Int} {p : SpillVal} {w : UInt64}
    {off : Int16}
    (hMod : ValModelsOpt walk? kw sp frameLo p w) (hSafe : ValCallerBoxSafe saved D p w) :
    ValCallerBoxSafe saved D (spillShiftAddrRangeCore spLo spHi p off) (w + signExt16 off) := by
  cases p with
  | callerBox clean n ba =>
    dsimp only [spillShiftAddrRangeCore, spillAddr]
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      have hM : (SpillVal.callerBox clean n ba).Models sp frameLo w := callerBox_models_of_opt hMod
      simp only [SpillVal.Models, spillAddr] at hM
      have hSE : signExt16 off = UInt64.ofNat off.toInt.toNat := by
        apply UInt64.toNat_inj.mp
        have hExt : (signExt16 off).toNat = (off.toInt % (2 ^ 64 : Int)).toNat := by
          simp [signExt16, Int64.ofInt, UInt64.toNat]
        rw [hExt, UInt64.toNat_ofNat', Int.emod_eq_of_lt hCond.1 (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hSE]
      have hZ : (UInt64.ofNat off.toInt.toNat).toNat = off.toInt.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact valCallerBoxSafe_add_u64 (by omega) (Nat.le_of_eq hZ) (by omega) hSafe
    · exact trivial
  | _ =>
    apply valCallerBoxSafe_of_not_box
    dsimp only [spillShiftAddrRangeCore, spillAddr]
    try split
    all_goals try split
    all_goals rfl
private theorem valCallerBoxSafe_shift {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {walk? : Option SpillWalkSpec} {kw : Nat} {sp spLo spHi frameLo : Int} {p : SpillVal} {w : UInt64}
    {off : Int16}
    (hMod : ValModelsOpt walk? kw sp frameLo p w) (hSafe : ValCallerBoxSafe saved D p w) :
    ValCallerBoxSafe saved D (spillShiftAddrRange spLo spHi p off) (w + signExt16 off) := by
  have hCore := valCallerBoxSafe_shiftCore (spLo := spLo) (spHi := spHi) (off := off) hMod hSafe
  unfold spillShiftAddrRange
  split
  case h_2 => exact hCore
  split
  case h_2 => exact valCallerBoxSafe_of_not_box rfl
  split
  all_goals exact valCallerBoxSafe_of_not_box rfl
private theorem valCallerBoxSafe_binTransfer {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {walk? : Option SpillWalkSpec} {kw : Nat} {sp frameLo : Int} {op : BinOp} {a b : SpillVal}
    {w z : UInt64}
    (hMA : ValModelsOpt walk? kw sp frameLo a w) (hMB : ValModelsOpt walk? kw sp frameLo b z)
    (hSA : ValCallerBoxSafe saved D a w) (hSB : ValCallerBoxSafe saved D b z) :
    ValCallerBoxSafe saved D (spillBinTransfer op a b) (evalBinOp op w z) := by
  cases hRes : spillBinTransfer op a b with
  | callerBox clean n ba =>
    obtain ⟨rfl, hOr⟩ := spillBinTransfer_callerBox hRes
    have hEval : evalBinOp .add64 w z = w + z := rfl
    rw [hEval]
    rcases hOr with ⟨m, rfl, hLo, hLH, hHi, rfl⟩ | ⟨m, rfl, hLo, hLH, hHi, rfl⟩
    · have hM : (SpillVal.callerBox clean m ba).Models sp frameLo w := callerBox_models_of_opt hMA
      have ⟨_, hZHi⟩ := valModelsOpt_range hMB
      simp only [SpillVal.Models, spillAddr] at hM
      exact valCallerBoxSafe_add_u64 (by omega) (by omega) (by omega) hSA
    · have hM : (SpillVal.callerBox clean m ba).Models sp frameLo z := callerBox_models_of_opt hMB
      have ⟨_, hWHi⟩ := valModelsOpt_range hMA
      simp only [SpillVal.Models, spillAddr] at hM
      rw [UInt64.add_comm]
      exact valCallerBoxSafe_add_u64 (by omega) (by omega) (by omega) hSB
  | _ => exact trivial
private theorem envCallerBoxSafe_plain {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {walk? : Option SpillWalkSpec} {spLo spHi frameLo : Int} {sa : Nat} {useWalk accClean : Bool}
    {env : SpillEnv} {s : Stmt} {ir ir1 : IRState} {allocLo : Option Int}
    (hMod : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo env ir walk? accClean)
    (hSafe : EnvCallerBoxSafe saved D env ir)
    (he : evalIRStmt s ir = some ir1) :
    EnvCallerBoxSafe saved (stmtNextDirty D ir s)
      (spillStmtEnvRange spLo spHi frameLo sa env s useWalk accClean allocLo) ir1 := by
  have hSub : ∀ a, stmtNextDirty D ir s a → D a := fun _ h => stmtNextDirty_sub D ir s h
  have hKeep : ∀ r, ValCallerBoxSafe saved (stmtNextDirty D ir s) (env.get r) (ir.vregs r) :=
    fun r => valCallerBoxSafe_mono hSub (hSafe.1 r)
  have hSet : ∀ d av w', ValCallerBoxSafe saved (stmtNextDirty D ir s) av w' →
      (∀ r, r ≠ d → ir1.vregs r = ir.vregs r) → ir1.vregs d = w' →
      ∀ r, ValCallerBoxSafe saved (stmtNextDirty D ir s) ((env.set d av).get r) (ir1.vregs r) := by
    intro d av w' hAv hNe hEq r
    by_cases hrd : r = d
    · subst hrd
      simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList, hEq] using hAv
    · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
        Bool.false_eq_true, ↓reduceIte, hNe r hrd]
      exact hKeep r
  have hSetSlots : ∀ d av, (∀ sl ∈ (env.set d av).stackSlots, sl.2.isCallerBox = false) ∧
      (∀ bs ∈ (env.set d av).boxSlots, bs.2.2.isCallerBox = false) := fun d _ =>
    ⟨hSafe.2.1, fun bs hBs => hSafe.2.2 bs (List.mem_filter.mp hBs).1⟩
  have hSlotStore : ∀ dst sz, ∀ sl ∈ stackSlotsAfterStore env.stackSlots dst sz, sl.2.isCallerBox = false := by
    intro dst sz sl hSl
    unfold stackSlotsAfterStore at hSl
    split at hSl
    · exact hSafe.2.1 sl hSl
    · cases hSl
  have hBoxStore : ∀ dst sz, ∀ bs ∈ boxSlotsAfterStore env.boxSlots dst sz, bs.2.2.isCallerBox = false := by
    intro dst sz bs hBs
    unfold boxSlotsAfterStore at hBs
    split at hBs
    · exact hSafe.2.2 bs hBs
    · cases hBs
  have hSlotStoreStack : ∀ o sz v, ∀ sl ∈ stackSlotsAfterStoreStack spLo spHi env.stackSlots o sz v,
      sl.2.isCallerBox = false := by
    intro o sz v sl hSl
    unfold stackSlotsAfterStoreStack at hSl
    dsimp only at hSl
    split at hSl
    · split at hSl
      · rename_i hC
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
        rcases List.mem_cons.mp hSl with rfl | hIn
        · exact hC.2
        · exact hSafe.2.1 sl (List.mem_filter.mp hIn).1
      · exact hSafe.2.1 sl (List.mem_filter.mp hSl).1
    · cases hSl
  have hBoxStoreStack : ∀ o sz, ∀ bs ∈ boxSlotsAfterStoreStack spLo spHi env.boxSlots o sz,
      bs.2.2.isCallerBox = false := by
    intro o sz bs hBs
    unfold boxSlotsAfterStoreStack at hBs
    dsimp only at hBs
    split at hBs
    · exact hSafe.2.2 bs hBs
    · cases hBs
  cases s with
  | callTagWord _ _ _ _ => simp [evalIRStmt] at he
  | alloc d n =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    refine ⟨hSet d (spillAllocVal allocLo n) _ ?_ (fun r hr => IRState.setVReg_ne _ d r _ hr) (IRState.setVReg_same ..),
      fun sl hsl => (hSetSlots d (spillAllocVal allocLo n)).1 sl (List.mem_filter.mp hsl).1, fun bs hbs => ?_⟩
    · cases allocLo with
      | none => trivial
      | some l =>
        unfold spillAllocVal
        simp only
        split
        all_goals trivial
    · dsimp only [spillStmtEnvRange] at hbs
      split at hbs
      case isFalse => exact nomatch hbs
      case isTrue => exact (hSetSlots d (spillAllocVal allocLo n)).2 bs hbs
  | constImm d imm =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨hSet d _ _ trivial (fun r hr => IRState.setVReg_ne _ d r _ hr) (IRState.setVReg_same ..), hSetSlots d _⟩
  | constRodata d off =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨hSet d _ _ trivial (fun r hr => IRState.setVReg_ne _ d r _ hr) (IRState.setVReg_same ..), hSetSlots d _⟩
  | mov d src =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    refine ⟨fun r => ?_, hSetSlots d _⟩
    by_cases hrd : r = d
    · subst hrd
      have hG : ((spillStmtEnvRange spLo spHi frameLo sa env (.mov r src) useWalk accClean allocLo).get r) = env.get src := by
        simp [spillStmtEnvRange, SpillEnv.set, SpillEnv.get, SpillEnv.getList]
      rw [hG, IRState.setVReg_same]
      exact hKeep src
    · have hG : ((spillStmtEnvRange spLo spHi frameLo sa env (.mov d src) useWalk accClean allocLo).get r) = env.get r := by
        simp [spillStmtEnvRange, SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd)]
      rw [hG, IRState.setVReg_ne _ d r _ hrd]
      exact hKeep r
  | binOp op d l r =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    · split at he
      · cases he
      · simp only [Option.some.injEq] at he
        subst he
        have hVal : ValCallerBoxSafe saved (stmtNextDirty D ir (.binOp op d l r))
            (spillBinTransfer op (env.get l) (env.get r)) (evalBinOp op (ir.vregs l) (ir.vregs r)) := by
          cases walk? with
          | none =>
            exact valCallerBoxSafe_binTransfer (walk? := none) (kw := 0) (hMod.2 l) (hMod.2 r) (hKeep l) (hKeep r)
          | some ws =>
            obtain ⟨_, _, _, k, _, _, hRegs⟩ := hMod
            exact valCallerBoxSafe_binTransfer (walk? := some ws) (kw := k) (hRegs l) (hRegs r) (hKeep l) (hKeep r)
        refine ⟨fun r' => ?_, by
          dsimp only [spillStmtEnvRange]
          split
          · exact ⟨hSafe.2.1, fun bs hBs => hSafe.2.2 bs (List.mem_filter.mp hBs).1⟩
          · exact hSetSlots d _⟩
        let ptrAdd (p rIdx : VReg) : Option SpillVal :=
          match findPtrUpper env p, env.get rIdx with
          | some hiP, .range loR hiR =>
              if 0 ≤ loR && loR ≤ hiR && 0x400000000 + (hiP : Int) + hiR < 2 ^ 64 then
                some (.inputPtr loR ((hiP : Int) + hiR))
              else none
          | _, _ => none
        have hPtrAddNB : ∀ p rIdx v, ptrAdd p rIdx = some v → v.isCallerBox = false := by
          intro p rIdx v hEq
          dsimp only [ptrAdd] at hEq
          cases hP : findPtrUpper env p with
          | none =>
            rw [hP] at hEq
            cases hEq
          | some hiP =>
            cases hR : env.get rIdx with
            | range loR hiR =>
              rw [hP, hR] at hEq
              dsimp only at hEq
              split at hEq
              · rcases Option.some.inj hEq with rfl
                rfl
              · cases hEq
            | _ =>
              rw [hP, hR] at hEq
              cases hEq
        have hOrElseEq : ∀ {a b : Option SpillVal} {v : SpillVal},
            (a.orElse fun _ => b) = some v → a = some v ∨ b = some v := by
          intro a b v h
          cases a with
          | some _ => exact Or.inl h
          | none => exact Or.inr h
        have hSpanNB : ∀ p o v, accSpanAdd env p o = some v → v.isCallerBox = false := by
          intro p o v hEq
          dsimp only [accSpanAdd] at hEq
          rcases hOrElseEq hEq with h1 | h2
          · obtain ⟨rel, _, hS⟩ := List.exists_of_findSome?_eq_some h1
            cases rel with
            | accSpan _ o? _ _ =>
              cases o? with
              | none => cases hS
              | some _ =>
                dsimp only at hS
                split at hS
                · split at hS
                  · rcases Option.some.inj hS with rfl
                    rfl
                  · cases hS
                · cases hS
            | _ => cases hS
          · split at h2
            · obtain ⟨rel, _, hS⟩ := List.exists_of_findSome?_eq_some h2
              cases rel with
              | accSpan _ o? _ _ =>
                cases o? with
                | none => cases hS
                | some _ =>
                  dsimp only at hS
                  split at hS
                  · split at hS
                    · rcases Option.some.inj hS with rfl
                      rfl
                    · cases hS
                  · cases hS
              | _ => cases hS
            · cases h2
        have hOrElseNB : ∀ (o1 o2 : Option SpillVal),
            (∀ v, o1 = some v → v.isCallerBox = false) →
            (∀ v, o2 = some v → v.isCallerBox = false) →
            ((o1.orElse fun _ => o2).getD .unknown).isCallerBox = false := by
          intro o1 o2 h1 h2
          cases o1 with
          | some v => exact h1 v rfl
          | none =>
            cases o2 with
            | some v => exact h2 v rfl
            | none => rfl
        let vRes : SpillVal :=
          if useWalk && accClean && op == .add64 && (nextAcc env l r).isSome then (nextAcc env l r).getD .unknown
          else if useWalk && op == .add64 && ((ptrAdd l r).isSome || (ptrAdd r l).isSome) then
            ((ptrAdd l r).orElse fun _ => ptrAdd r l).getD .unknown
          else if useWalk && op == .add64 && ((accSpanAdd env l r).isSome || (accSpanAdd env r l).isSome) then
            ((accSpanAdd env l r).orElse fun _ => accSpanAdd env r l).getD .unknown
          else spillBinTransfer op (env.get l) (env.get r)
        have hVVal : ValCallerBoxSafe saved (stmtNextDirty D ir (.binOp op d l r)) vRes
            (evalBinOp op (ir.vregs l) (ir.vregs r)) := by
          dsimp only [vRes]
          by_cases hC1 : (useWalk && accClean && op == .add64 && (nextAcc env l r).isSome) = true
          · simp only [hC1, ↓reduceIte]
            exact valCallerBoxSafe_of_not_box (nextAcc_notBox env l r)
          · simp only [hC1]
            by_cases hC2 : (useWalk && op == .add64 && ((ptrAdd l r).isSome || (ptrAdd r l).isSome)) = true
            · simp only [hC2, ↓reduceIte]
              exact valCallerBoxSafe_of_not_box (hOrElseNB _ _ (hPtrAddNB l r) (hPtrAddNB r l))
            · simp only [hC2]
              by_cases hC3 :
                  (useWalk && op == .add64 && ((accSpanAdd env l r).isSome || (accSpanAdd env r l).isSome)) = true
              · simp only [hC3, ↓reduceIte]
                exact valCallerBoxSafe_of_not_box (hOrElseNB _ _ (hSpanNB l r) (hSpanNB r l))
              · simp only [hC3]
                exact hVal
        by_cases hrd : r' = d
        · subst hrd
          have hG : (spillStmtEnvRange spLo spHi frameLo sa env (.binOp op r' l r) useWalk accClean allocLo).get r' = vRes := by
            dsimp only [spillStmtEnvRange]
            split
            all_goals simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_self_eq_true, ↓reduceIte]
            all_goals rfl
          rw [hG, IRState.setVReg_same]
          exact hVVal
        · have hG : (spillStmtEnvRange spLo spHi frameLo sa env (.binOp op d l r) useWalk accClean allocLo).get r' =
              env.get r' := by
            dsimp only [spillStmtEnvRange]
            split
            all_goals simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd)]
          rw [hG, IRState.setVReg_ne _ d r' _ hrd]
          exact hKeep r'
  | binImm op d l imm =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    · split at he
      · cases he
      · simp only [Option.some.injEq] at he
        subst he
        let imm64 := if op.is32 then zeroExt32 imm else signExt32 imm
        have hEvalImm : evalBinImm op (ir.vregs l) imm = evalBinOp op (ir.vregs l) imm64 := by
          simp only [evalBinImm, imm64]
          cases op
          all_goals rfl
        have hVal : ValCallerBoxSafe saved (stmtNextDirty D ir (.binImm op d l imm))
            (spillBinTransfer op (env.get l) (.const imm64))
            (evalBinImm op (ir.vregs l) imm) := by
          rw [hEvalImm]
          cases walk? with
          | none =>
            exact valCallerBoxSafe_binTransfer (walk? := none) (kw := 0) (hMod.2 l) rfl (hKeep l) trivial
          | some ws =>
            obtain ⟨_, _, _, k, _, _, hRegs⟩ := hMod
            exact valCallerBoxSafe_binTransfer (walk? := some ws) (kw := k) (hRegs l) rfl (hKeep l) trivial
        refine ⟨fun r' => ?_, by
          dsimp only [spillStmtEnvRange]
          split
          · exact ⟨hSafe.2.1, fun bs hBs => hSafe.2.2 bs (List.mem_filter.mp hBs).1⟩
          · exact hSetSlots d _⟩
        by_cases hrd : r' = d
        · subst hrd
          have hG : ((spillStmtEnvRange spLo spHi frameLo sa env (.binImm op r' l imm) useWalk accClean allocLo).get r') =
              (if useWalk && accClean && op == .add64 && (nextAccDup env l imm64).isSome then
                (nextAccDup env l imm64).getD .unknown
              else spillBinTransfer op (env.get l) (.const imm64)) := by
            dsimp only [spillStmtEnvRange]
            split
            all_goals simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, imm64]
          rw [hG, IRState.setVReg_same]
          split
          · exact valCallerBoxSafe_of_not_box (nextAccDup_notBox env l imm64)
          · exact hVal
        · have hG : ((spillStmtEnvRange spLo spHi frameLo sa env (.binImm op d l imm) useWalk accClean allocLo).get r') =
              env.get r' := by
            dsimp only [spillStmtEnvRange]
            split
            all_goals simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd)]
          rw [hG, IRState.setVReg_ne _ d r' _ hrd]
          exact hKeep r'
  | neg64 d src =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨hSet d _ _ trivial (fun r hr => IRState.setVReg_ne _ d r _ hr) (IRState.setVReg_same ..), hSetSlots d _⟩
  | cmp op d l r =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨hSet d _ _ (by
      cases spillCmp op (env.get l) (env.get r)
      all_goals exact trivial) (fun r hr => IRState.setVReg_ne _ d r _ hr) (IRState.setVReg_same ..), hSetSlots d _⟩
  | stackAddr d off =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨hSet d _ _ (by
      apply valCallerBoxSafe_of_not_box
      dsimp only [spillFrameSlotRange]
      split
      all_goals rfl) (fun r hr => IRState.setVReg_ne _ d r _ hr) (IRState.setVReg_same ..), hSetSlots d _⟩
  | load sz d base off =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    have hSlotNB : ∀ dst,
        (((lookupStackSlot env.stackSlots dst).orElse (fun _ => lookupBoxSlot env.boxSlots base off)).getD
          .unknown).isCallerBox = false := by
      intro dst
      cases hS : lookupStackSlot env.stackSlots dst with
      | some v =>
        unfold lookupStackSlot at hS
        split at hS
        · split at hS
          · obtain ⟨sl, hF, hEq⟩ := Option.map_eq_some_iff.mp hS
            rw [← hEq]
            exact hSafe.2.1 sl (List.mem_of_find?_eq_some hF)
          · cases hS
        · cases hS
      | none =>
        simp only [Option.orElse_none]
        unfold lookupBoxSlot
        dsimp only
        split
        · cases hF : List.find? (fun bs => bs.1 == base && bs.2.1 == off.toInt) env.boxSlots with
          | none => rfl
          | some bs => exact hSafe.2.2 bs (List.mem_of_find?_eq_some hF)
        · rfl
    have hIte : ∀ (c : Bool) (a b : SpillVal), a.isCallerBox = false → b.isCallerBox = false →
        (if c then a else b).isCallerBox = false := fun c _ _ ha hb => by
      cases c
      · exact hb
      · exact ha
    exact ⟨hSet d _ _ (valCallerBoxSafe_of_not_box (by
      apply hIte _ _ _ rfl
      apply hIte _ _ _ rfl
      apply hIte _ _ _ rfl
      apply hIte _ _ _ rfl
      apply hIte _ _ _ rfl
      apply hIte _ _ _ rfl
      apply hIte _ _ _ (by
        split
        all_goals rfl)
      apply hIte _ _ _ (by
        split
        all_goals rfl)
      apply hIte _ _ _ (hSlotNB _)
      apply hIte _ _ _ rfl
      apply hIte _ _ _ rfl
      exact hIte _ _ _ rfl rfl))
      (fun r hr => IRState.setVReg_ne _ d r _ hr) (IRState.setVReg_same ..), hSetSlots d _⟩
  | loadStack sz d off =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨hSet d _ _ trivial (fun r hr => IRState.setVReg_ne _ d r _ hr) (IRState.setVReg_same ..), hSetSlots d _⟩
  | store sz b o _ | storeImm sz b o _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨fun r => by
      dsimp only [spillStmtEnvRange]
      split
      all_goals exact hKeep r, by
      dsimp only [spillStmtEnvRange]
      split
      · exact ⟨hSlotStore _ _, hBoxStore _ _⟩
      · exact hSafe.2⟩
  | storeStack sz o _ | storeStackImm sz o _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨fun r => by
      dsimp only [spillStmtEnvRange]
      split
      all_goals exact hKeep r, by
      dsimp only [spillStmtEnvRange]
      split
      · exact ⟨hSlotStoreStack _ _ _, hBoxStoreStack _ _⟩
      · exact hSafe.2⟩
  | rodataLoad sz d idx roOff n =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨hSet d _ _ trivial (fun r hr => IRState.setVReg_ne _ d r _ hr) (IRState.setVReg_same ..), hSetSlots d _⟩
  | syscall _ _ _ | call _ _ _ => cases he
private theorem envCallerBoxSafe_syscall {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {useWalk : Bool} {env : SpillEnv} {dst : Option VReg} {sym : String} {args : Array VReg}
    {ir : IRState} {rv : UInt64} {mem' : Ptr → UInt8}
    (hSafe : EnvCallerBoxSafe saved D env ir) :
    EnvCallerBoxSafe saved (stmtNextDirty D ir (.syscall dst sym args))
      (syscallPostEnv useWalk env dst) (retState ir dst rv mem') := by
  have hSub : ∀ a, stmtNextDirty D ir (.syscall dst sym args) a → D a :=
    fun _ h => stmtNextDirty_sub D ir (.syscall dst sym args) h
  refine ⟨fun r => ?_, ?_⟩
  · cases dst with
    | none =>
      have hG : (syscallPostEnv useWalk env none).get r = env.get r := by
        dsimp only [syscallPostEnv]
        split
        all_goals rfl
      rw [hG]
      exact valCallerBoxSafe_mono hSub (hSafe.1 r)
    | some d =>
      by_cases hrd : r = d
      · subst hrd
        have hG : (syscallPostEnv useWalk env (some r)).get r = .unknown := by
          dsimp only [syscallPostEnv]
          split
          all_goals simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList]
        rw [hG]
        exact trivial
      · have hG : (syscallPostEnv useWalk env (some d)).get r = env.get r := by
          dsimp only [syscallPostEnv]
          split
          all_goals simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd)]
        rw [hG]
        simpa [retState, IRState.setVReg_ne _ d r _ hrd] using valCallerBoxSafe_mono hSub (hSafe.1 r)
  · refine ⟨fun sl hSl => ?_, fun bs hBs => ?_⟩
    · dsimp only [syscallPostEnv] at hSl
      split at hSl
      · cases hSl
      · cases dst with
        | none => exact hSafe.2.1 sl hSl
        | some d => exact hSafe.2.1 sl hSl
    · dsimp only [syscallPostEnv] at hBs
      split at hBs
      · cases hBs
      · cases dst with
        | none => exact hSafe.2.2 bs hBs
        | some d => exact hSafe.2.2 bs (List.mem_filter.mp hBs).1
private theorem callSiteRetVal_not_box (useWalk : Bool) (env : SpillEnv) (summary : SpillCallSummary)
    (args : Array VReg) (retDelta : Int) (valLe : SpillVal → SpillVal → Bool) :
    (callSiteRetVal useWalk env summary args retDelta valLe).isCallerBox = false := by
  have hReb : ∀ v, (rebaseReturnVal retDelta v).isCallerBox = false := fun v => by
    cases v
    all_goals dsimp only [rebaseReturnVal]
    all_goals try split
    all_goals rfl
  have hRet : ∀ pw, (callRetVal pw retDelta summary.calleeRetVal).isCallerBox = false := fun pw => by
    cases hW : summary.calleeRetVal
    all_goals dsimp only [callRetVal]
    all_goals try split
    all_goals try exact hReb _
    all_goals try rfl
    all_goals simp [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.isCallerBox] at *
  dsimp only [callSiteRetVal]
  split
  · split
    · split
      · split
        all_goals rfl
      · exact hRet true
    · exact hRet true
  · exact hRet false
private theorem callSiteWordVal_not_box (useWalk : Bool) (v : SpillVal) (retDelta : Int) :
    (callSiteWordVal useWalk v retDelta).isCallerBox = false := by
  have any : ∀ v : SpillVal, (if v.isWalkIdxFree then callRetVal useWalk retDelta v else .unknown).isCallerBox
      = false := by
    intro v
    split
    · cases v
      all_goals dsimp only [callRetVal, rebaseReturnVal]
      all_goals try split
      all_goals try rfl
      all_goals try split
      all_goals try rfl
      all_goals simp [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.isCallerBox] at *
    · rfl
  exact any _
private theorem envCallerBoxSafe_setWord {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop} {env : SpillEnv}
    {ir : IRState} {w : VReg} {v : SpillVal} {b : UInt64} (h : EnvCallerBoxSafe saved D env ir)
    (hv : v.isCallerBox = false) : EnvCallerBoxSafe saved D (env.set w v) (ir.setVReg w b) := by
  refine ⟨fun r => ?_, h.2.1, fun bs hbs => h.2.2 bs (List.mem_filter.mp hbs).1⟩
  by_cases hr : r = w
  · subst hr
    have hG : (env.set r v).get r = v := by simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList]
    rw [hG]
    cases v
    all_goals first
      | trivial
      | cases hv
  · have hG : (env.set w v).get r = env.get r := by
      simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hr)]
    rw [hG, IRState.setVReg_ne _ w r b hr]
    exact h.1 r
private theorem envCallerBoxSafe_resume {fcert ec hs p} {x : Input} {fc : FuncCert} {d : Nat}
    {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop} {walk? : Option SpillWalkSpec}
    {useWalk accClean : Bool} {frameLo : Int} {env : SpillEnv} {dst : Option VReg}
    {summary : SpillCallSummary} {args : Array VReg} {valLe : SpillVal → SpillVal → Bool}
    {ir : IRState} {envH : Host} {hf : Func} {fuel : Nat} {rv : UInt64} {mem' : Ptr → UInt8}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hPrivBP : ∀ a, x.privateRegion a → backendPrivate a)
    (hPrivRegion : ∀ a : Ptr, x.privateRegion a → (a.toNat : Int) < frameLo ∨ a.toNat < framesEnd)
    (hd : d ≤ fcert.maxDepth) (hSp0 : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hMod : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo env ir walk? accClean)
    (hSafe : EnvCallerBoxSafe saved D env ir) :
    EnvCallerBoxSafe saved (CertifiedAdmissibility.callNextDirty p hs x fc d saved D ir envH hf args fuel)
      (callPostEnv useWalk env dst summary args valLe) (retState ir dst rv mem') := by
  have ⟨hMaxD, hMaxF⟩ := checkFrameLayout_max hLay
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hNW : x.initStackSp.toNat + 4096 * maxCallDepth < 2 ^ 64 := by
    have : maxCallDepth = 64 := rfl
    have : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
    omega
  have hLat := laterSpills_ge_caller hMaxF hCert hNW hSp0 (Nat.lt_of_le_of_lt hd hMaxD)
  have hKeepReg : ∀ r, ValCallerBoxSafe saved
      (CertifiedAdmissibility.callNextDirty p hs x fc d saved D ir envH hf args fuel)
      (env.get r) (ir.vregs r) := fun r => by
    cases hV : env.get r with
    | callerBox clean n ba =>
      have hS := hSafe.1 r
      rw [hV] at hS
      have hM : (SpillVal.callerBox clean n ba).Models (ir.stackPtr.toNat : Int) frameLo (ir.vregs r) := by
        cases walk? with
        | none => simpa [hV] using hMod.2 r
        | some ws =>
          obtain ⟨_, _, _, k, _, _, hRegs⟩ := hMod
          have hR := hRegs r
          rw [hV] at hR
          exact callerBox_models_of_opt (walk? := some ws) (kw := k) hR
      simp only [SpillVal.Models, spillAddr] at hM
      refine ⟨hS.1, fun hc k hk hCND => ?_⟩
      have hCND' : D (ir.vregs r + UInt64.ofNat k) ∨ LaterSpills x hs d (ir.vregs r + UInt64.ofNat k) := by
        rcases hCND with hB | ⟨hD, _⟩ | hL
        · rcases evalIRBlocksDirty_sub hB with h0 | hL'
          · exact h0
          · exact Or.inr (LaterSpills_mono (Nat.le_succ d) hL')
        · exact Or.inl hD
        · exact Or.inr hL
      rcases hCND' with hD | hL
      · exact hS.2 hc k hk hD
      · have hAdd : (ir.vregs r + UInt64.ofNat k).toNat = (ir.vregs r).toNat + k := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rcases hM.2.2.1 with hBelow | hAbove | hRegion
        · exact hLat _ (by omega) hL
        · have hBP := hPrivBP _ hL.1
          have _ : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
          have := hBP.2
          omega
        · rcases hPrivRegion _ hL.1 with h | h <;> omega
    | _ => exact trivial
  refine ⟨fun r => ?_, ?_⟩
  · cases dst with
    | none =>
      have hG : (callPostEnv useWalk env none summary args valLe).get r = env.get r := by
        dsimp only [callPostEnv]
        split
        all_goals rfl
      rw [hG]
      exact hKeepReg r
    | some d =>
      by_cases hrd : r = d
      · subst hrd
        have hG : (callPostEnv useWalk env (some r) summary args valLe).get r =
            callSiteRetVal useWalk env summary args 4096 valLe := by
          dsimp only [callPostEnv]
          split
          all_goals simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList]
        rw [hG]
        exact valCallerBoxSafe_of_not_box (callSiteRetVal_not_box ..)
      · have hG : (callPostEnv useWalk env (some d) summary args valLe).get r = env.get r := by
          dsimp only [callPostEnv]
          split
          all_goals simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd)]
        rw [hG]
        simpa [retState, IRState.setVReg_ne _ d r _ hrd] using hKeepReg r
  · refine ⟨fun sl hSl => ?_, fun bs hBs => ?_⟩
    · dsimp only [callPostEnv] at hSl
      split at hSl
      · cases hSl
      · cases dst with
        | none => exact hSafe.2.1 sl hSl
        | some d => exact hSafe.2.1 sl hSl
    · dsimp only [callPostEnv] at hBs
      split at hBs
      · cases hBs
      · cases dst with
        | none => exact hSafe.2.2 bs hBs
        | some d => exact hSafe.2.2 bs (List.mem_filter.mp hBs).1
private theorem bindParallelVals_regInv {P : SpillVal → UInt64 → Prop}
    {valOf : VReg → SpillVal} {wOf : VReg → UInt64}
    (hSrc : ∀ a, P (valOf a) (wOf a)) :
    ∀ (ps as : List VReg) (eAcc : SpillEnv) (stAcc : IRState),
      (∀ r, P (eAcc.get r) (stAcc.vregs r)) →
      ∀ r, P (((ps.zip (as.map valOf)).foldl (fun acc kv => acc.set kv.1 kv.2) eAcc).get r)
        ((bindParallelVals stAcc (ps.zip (as.map wOf))).vregs r)
  | [], _, _, _, hAcc => hAcc
  | p0 :: ps', as, eAcc, stAcc, hAcc =>
    match as with
    | [] => hAcc
    | a0 :: as' => by
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, bindParallelVals]
      apply bindParallelVals_regInv hSrc ps' as' _ _ (fun r => ?_)
      by_cases hrp : r = p0
      · subst hrp
        simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList, IRState.setVReg_same] using hSrc a0
      · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList,
          beq_false_of_ne (Ne.symm hrp), Bool.false_eq_true, ↓reduceIte,
          IRState.setVReg_ne _ p0 r _ hrp]
        exact hAcc r
private theorem envCallerBoxSafe_le {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {walk? : Option SpillWalkSpec} {sp frameLo : Int} {a b : SpillEnv} {ir : IRState}
    {accClean : Bool}
    (hSavBP : ∀ fr ∈ saved, ∀ a, inFrameSpill fr.1 fr.2.1 fr.2.2 a → backendPrivate a)
    (hDBP : ∀ a, D a → backendPrivate a)
    (hMod : SpillEnvModels sp frameLo a ir walk? accClean)
    (hSafe : EnvCallerBoxSafe saved D a ir) (hLe : a.le b = true) :
    EnvCallerBoxSafe saved D b ir := by
  simp only [SpillEnv.le, SpillEnv.leWith_eq, stackSlotsLe, boxSlotsLe,
    Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hLe
  refine ⟨fun r => ?_, fun sl hSl => (hLe.1.2 sl hSl).1, fun bs hBs => (hLe.2 bs hBs).1⟩
  by_cases hMem : ∃ v, (r, v) ∈ b.entries
  · rcases hMem with ⟨v, hv⟩
    have hVLe := hLe.1.1.1 (r, v) hv
    cases walk? with
    | none => exact valCallerBoxSafe_le hSavBP hDBP (walk? := none) (kw := 0) (hMod.2 r) (hSafe.1 r) hVLe
    | some ws =>
      obtain ⟨_, _, _, k, _, _, hRegs⟩ := hMod
      exact valCallerBoxSafe_le hSavBP hDBP (walk? := some ws) (kw := k) (hRegs r) (hSafe.1 r) hVLe
  · simp [SpillEnv.get, getList_none r b.entries (fun v hv => hMem ⟨v, hv⟩), ValCallerBoxSafe]
private theorem spillRefineBranch_callerBox {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {env : SpillEnv} {t : Term} {taken useWalk : Bool} {ir : IRState}
    (hSafe : EnvCallerBoxSafe saved D env ir) :
    EnvCallerBoxSafe saved D (spillRefineBranch env t taken useWalk) ir := by
  have ⟨hGet, hSlots, hBoxes⟩ := spillRefineBranch_callerBox_pres env t taken useWalk
  refine ⟨fun r => ?_, fun sl hSl => hSafe.2.1 sl (hSlots ▸ hSl), fun bs hBs => hSafe.2.2 bs (hBoxes ▸ hBs)⟩
  rcases hGet r with hEq | hNB
  · exact hEq ▸ hSafe.1 r
  · exact valCallerBoxSafe_of_not_box hNB
private theorem checkSpillEdge_callerBox {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {walk? : Option SpillWalkSpec} {sp frameLo : Int} {srcEnv dstEnv : SpillEnv}
    {params args : Array VReg} {ir : IRState} {useWalk allowWalkStep accClean : Bool}
    (hSavBP : ∀ fr ∈ saved, ∀ a, inFrameSpill fr.1 fr.2.1 fr.2.2 a → backendPrivate a)
    (hDBP : ∀ a, D a → backendPrivate a)
    (hMod : SpillEnvModels sp frameLo srcEnv ir walk? accClean)
    (hSafe : EnvCallerBoxSafe saved D srcEnv ir)
    (hEdge : checkSpillEdge srcEnv dstEnv params args useWalk allowWalkStep = true) :
    EnvCallerBoxSafe saved D dstEnv (LowerProofs.bindBlockParams params args ir) := by
  have hBoundSafe : EnvCallerBoxSafe saved D (bindSpillParams srcEnv params args)
      (LowerProofs.bindBlockParams params args ir) :=
    ⟨bindParallelVals_regInv hSafe.1 params.toList args.toList srcEnv ir hSafe.1,
      hSafe.2.1, fun bs hBs => hSafe.2.2 bs (List.mem_filter.mp hBs).1⟩
  have hBoundMod : ∀ r, ∃ kw,
      ValModelsOpt walk? kw sp frameLo ((bindSpillParams srcEnv params args).get r)
        ((LowerProofs.bindBlockParams params args ir).vregs r) := by
    intro r
    cases walk? with
    | none => exact ⟨0, bindParallelVals_regInv (P := ValModelsOpt none 0 sp frameLo)
        hMod.2 params.toList args.toList srcEnv ir hMod.2 r⟩
    | some ws =>
      obtain ⟨_, _, _, kw, _, _, hRegs⟩ := hMod
      exact ⟨kw, bindParallelVals_regInv (P := ValModelsOpt (some ws) kw sp frameLo)
        hRegs params.toList args.toList srcEnv ir hRegs r⟩
  simp only [checkSpillEdge, Bool.and_eq_true, Bool.or_eq_true] at hEdge
  rcases hEdge.2 with hLe | ⟨_, hW⟩
  · simp only [SpillEnv.le, SpillEnv.leWith_eq, stackSlotsLe, boxSlotsLe,
      Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hLe
    refine ⟨fun r => ?_, fun sl hSl => (hLe.1.2 sl hSl).1, fun bs hBs => (hLe.2 bs hBs).1⟩
    by_cases hMem : ∃ v, (r, v) ∈ dstEnv.entries
    · rcases hMem with ⟨v, hv⟩
      obtain ⟨kw, hBM⟩ := hBoundMod r
      exact valCallerBoxSafe_le hSavBP hDBP hBM (hBoundSafe.1 r) (hLe.1.1.1 (r, v) hv)
    · simp [SpillEnv.get, getList_none r dstEnv.entries (fun v hv => hMem ⟨v, hv⟩), ValCallerBoxSafe]
  · have hCheckWalk : ∀ (hE : dstEnv.stackSlots = []) (hEB : dstEnv.boxSlots = [])
        (hAll : ∀ p ∈ dstEnv.entries, ∀ clean n ba, dstEnv.get p.1 = .callerBox clean n ba →
          SpillVal.le ((bindSpillParams srcEnv params args).get p.1) (.callerBox clean n ba) = true),
        EnvCallerBoxSafe saved D dstEnv (LowerProofs.bindBlockParams params args ir) := by
      intro hE hEB hAll
      refine ⟨fun r => ?_, fun sl hSl => ?_, fun bs hBs => ?_⟩
      · cases hG : dstEnv.get r with
        | callerBox clean n ba =>
          by_cases hMem : ∃ v, (r, v) ∈ dstEnv.entries
          · rcases hMem with ⟨v, hv⟩
            obtain ⟨kw, hBM⟩ := hBoundMod r
            exact valCallerBoxSafe_le hSavBP hDBP hBM (hBoundSafe.1 r) (hAll (r, v) hv clean n ba hG)
          · have hU : dstEnv.get r = .unknown := getList_none r dstEnv.entries (fun v hv => hMem ⟨v, hv⟩)
            rw [hU] at hG
            exact SpillVal.noConfusion hG
        | _ => exact trivial
      · rw [hE] at hSl
        cases hSl
      · rw [hEB] at hBs
        cases hBs
    rcases hW with (hW0 | hWS) | hWR
    · simp only [checkWalkEdge0, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hW0
      apply hCheckWalk hW0.1.1.1.2 hW0.1.1.2
      intro p hp clean n ba hG
      have hP := hW0.2 p hp
      rw [hG] at hP
      exact (Bool.and_eq_true _ _ |>.mp hP).2
    · simp only [checkWalkEdgeSucc, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hWS
      apply hCheckWalk hWS.1.1.1.2 hWS.1.1.2
      intro p hp clean n ba hG
      have hP := hWS.2 p hp
      rw [hG] at hP
      exact (Bool.and_eq_true _ _ |>.mp hP).2
    · simp only [checkWalkEdgeRem, List.any_eq_true] at hWR
      obtain ⟨q, _, hq⟩ := hWR
      obtain ⟨idx, hWR⟩ : ∃ idx, checkWalkEdgeAt idx (bindSpillParams srcEnv params args) dstEnv = true := by
        cases hQ : (bindSpillParams srcEnv params args).get q.1
        all_goals rw [hQ] at hq
        all_goals try exact Bool.noConfusion hq
        exact ⟨_, hq⟩
      simp only [checkWalkEdgeAt, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hWR
      apply hCheckWalk hWR.1.1.1.2 hWR.1.1.2
      intro p hp clean n ba hG
      have hP := hWR.2 p hp
      rw [hG] at hP
      exact (Bool.and_eq_true _ _ |>.mp hP).2
private theorem upgradeFixedNonDup_callerBox {saved D idx v w}
    (hS : ValCallerBoxSafe saved D v w) : ValCallerBoxSafe saved D (v.upgradeFixedNonDup idx) w := by
  cases v with
  | accWalk step kind =>
    cases step with
    | true => exact hS
    | false =>
      cases kind with
      | fixed i m nd =>
        cases nd with
        | true => exact hS
        | false =>
          dsimp only [SpillVal.upgradeFixedNonDup]
          split
          all_goals exact trivial
      | _ => exact hS
  | accWalkOff kind off =>
    cases kind with
    | fixed i m nd =>
      cases nd with
      | true => exact hS
      | false =>
        dsimp only [SpillVal.upgradeFixedNonDup]
        split
        all_goals exact trivial
    | _ => exact hS
  | _ => exact hS
private theorem upgradeFixedNonDup_isCallerBox (idx : Nat) (v : SpillVal) :
    (v.upgradeFixedNonDup idx).isCallerBox = v.isCallerBox := by
  cases v with
  | accWalk step kind =>
    cases step with
    | true => rfl
    | false =>
      cases kind with
      | fixed i m nd =>
        cases nd with
        | true => rfl
        | false =>
          dsimp only [SpillVal.upgradeFixedNonDup]
          split
          all_goals rfl
      | _ => rfl
  | accWalkOff kind off =>
    cases kind with
    | fixed i m nd =>
      cases nd with
      | true => rfl
      | false =>
        dsimp only [SpillVal.upgradeFixedNonDup]
        split
        all_goals rfl
    | _ => rfl
  | _ => rfl
private theorem upgradeWalkNonDup_callerBox {saved D v w}
    (hS : ValCallerBoxSafe saved D v w) : ValCallerBoxSafe saved D v.upgradeWalkNonDup w := by
  cases v with
  | accWalk step kind =>
    cases step with
    | true => exact hS
    | false =>
      cases kind with
      | any | inBounds => exact trivial
      | _ => exact hS
  | accWalkOff kind off =>
    cases kind with
    | any | inBounds => exact trivial
    | _ => exact hS
  | _ => exact hS
private theorem upgradeFixedNonDupEnv_callerBox {saved D env ir idx}
    (hSafe : EnvCallerBoxSafe saved D env ir) :
    EnvCallerBoxSafe saved D (env.upgradeFixedNonDupEnv idx) ir := by
  refine ⟨fun r' => ?_, fun sl hSl => ?_, fun bs hBs => ?_⟩
  · change ValCallerBoxSafe saved D
      (SpillEnv.getList (env.entries.map fun p => (p.1, p.2.upgradeFixedNonDup idx)) r') (ir.vregs r')
    rw [getList_mapVals _ rfl]
    exact upgradeFixedNonDup_callerBox (hSafe.1 r')
  · obtain ⟨sl0, hSl0, rfl⟩ := List.mem_map.mp hSl
    rw [upgradeFixedNonDup_isCallerBox]
    exact hSafe.2.1 sl0 hSl0
  · obtain ⟨bs0, hBs0, rfl⟩ := List.mem_map.mp hBs
    rw [upgradeFixedNonDup_isCallerBox]
    exact hSafe.2.2 bs0 hBs0
private theorem refineAcc0NonDup_callerBox {saved D env ir d}
    (hSafe : EnvCallerBoxSafe saved D env ir) :
    EnvCallerBoxSafe saved D (env.refineAcc0NonDup d) ir := by
  have h1 := upgradeFixedNonDupEnv_callerBox (idx := 0) hSafe
  refine ⟨fun r' => ?_, h1.2⟩
  dsimp only [SpillEnv.refineAcc0NonDup, SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList]
  split
  · exact trivial
  · exact h1.1 r'
private theorem refineNonDupOne_callerBox {saved D env ir r}
    (hSafe : EnvCallerBoxSafe saved D env ir) :
    EnvCallerBoxSafe saved D (env.refineNonDupOne r) ir := by
  dsimp only [SpillEnv.refineNonDupOne]
  cases env.get r with
  | accWalk step kind =>
    cases step with
    | true => exact hSafe
    | false =>
      cases kind with
      | fixed idx m nd =>
        cases nd with
        | true => exact hSafe
        | false => exact upgradeFixedNonDupEnv_callerBox hSafe
      | any | inBounds =>
        refine ⟨fun r' => ?_, hSafe.2⟩
        change ValCallerBoxSafe saved D
          (SpillEnv.getList (env.entries.map fun p => (p.1, p.2.upgradeWalkNonDup)) r') (ir.vregs r')
        rw [getList_mapVals _ rfl]
        exact upgradeWalkNonDup_callerBox (hSafe.1 r')
      | someAcc nd =>
        cases nd with
        | true => exact hSafe
        | false =>
          refine ⟨fun r' => ?_, hSafe.2⟩
          dsimp only [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList]
          split
          · exact trivial
          · exact hSafe.1 r'
      | _ => exact hSafe
  | inputPtr lo hi =>
    dsimp only
    split
    · have h1 := upgradeFixedNonDupEnv_callerBox (idx := 0) hSafe
      refine ⟨fun r' => ?_, h1.2⟩
      dsimp only [SpillEnv.setValOnly, SpillEnv.get, SpillEnv.getList]
      split
      · exact trivial
      · exact h1.1 r'
    · exact hSafe
  | _ => exact hSafe
private theorem applyCondNonDup_callerBox {saved D env ir condND t taken useWalk}
    (hSafe : EnvCallerBoxSafe saved D env ir) :
    EnvCallerBoxSafe saved D (applyCondNonDup env condND t taken useWalk) ir := by
  have hFold : ∀ (rs : List VReg) (e : SpillEnv), EnvCallerBoxSafe saved D e ir →
      EnvCallerBoxSafe saved D (e.refineNonDup rs) ir := by
    intro rs
    induction rs with
    | nil => exact fun _ h => h
    | cons r rest ih => exact fun e h => ih _ (refineNonDupOne_callerBox h)
  dsimp only [applyCondNonDup, refineCondNonDup]
  split
  · exact hSafe
  · cases condND with
    | none => exact hSafe
    | some c =>
      rcases c with ⟨d, rs, acc0Nd⟩
      have hStep : EnvCallerBoxSafe saved D
          (if acc0Nd then (env.refineNonDup rs).refineAcc0NonDup d else env.refineNonDup rs) ir := by
        cases acc0Nd with
        | false => exact hFold rs env hSafe
        | true => exact refineAcc0NonDup_callerBox (hFold rs env hSafe)
      cases t with
      | brCmpImm _ _ _ _ _ _ _ =>
        dsimp only
        split
        · exact hStep
        · exact hSafe
      | br _ _ _ _ _ =>
        dsimp only
        split
        · exact hStep
        · exact hSafe
      | jmp _ _ | brCmp _ _ _ _ _ _ _ | ret _ | retTagWord _ _ | unreach => exact hSafe
private theorem lastCallCondWord_not_box (cert : SpillProgCert) (ss : List Stmt) :
    ∀ c, lastCallCondWord cert ss = some c → c.2.2.isCallerBox = false := by
  intro c h
  unfold lastCallCondWord at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · cases h
      · cases h
        exact callSiteWordVal_not_box _ _ _
    · cases h
  · cases h
private theorem applyCondWord_callerBox {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop} {env : SpillEnv}
    {ir : IRState} {condWord : CondWord} {t : Term} {taken : Bool}
    (hNotBox : ∀ c, condWord = some c → c.2.2.isCallerBox = false) (h : EnvCallerBoxSafe saved D env ir) :
    EnvCallerBoxSafe saved D (applyCondWord env condWord t taken) ir := by
  cases condWord with
  | none => exact h
  | some c =>
    rcases c with ⟨tag, w, v⟩
    have hSet := envCallerBoxSafe_setWord (w := w) (b := ir.vregs w) h (hNotBox _ rfl)
    rw [setVReg_self] at hSet
    cases t
    all_goals dsimp only [applyCondWord]
    all_goals try split
    all_goals first
      | exact h
      | exact hSet
private theorem checkSpillTerm_jump_callerBox {sp frameLo : Int} {cleanSet : List BlockId}
    {fc : SpillFuncCert} {blocks : Array Block} {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop}
    {exitSt : SpillEnv × List (Int × Int) × Bool} {t : Term} {ir : IRState}
    {tgt : BlockId} {args : Array VReg} {tb : Block} {tgtEnv : SpillEnv}
    {walk? : Option SpillWalkSpec} {useWalk allowWalkStep : Bool}
    {condW : CondWrites} {condND : CondNonDup} {condWord : CondWord}
    (hWalk : walk?.isSome = useWalk)
    (hSavBP : ∀ fr ∈ saved, ∀ a, inFrameSpill fr.1 fr.2.1 fr.2.2 a → backendPrivate a)
    (hDBP : ∀ a, D a → backendPrivate a)
    (hTerm : checkSpillTerm cleanSet fc blocks exitSt t useWalk allowWalkStep condW condND condWord = true)
    (hMod : SpillEnvModels sp frameLo exitSt.1 ir walk? exitSt.2.2)
    (hCND : CondNonDupModels walk? ir condND)
    (hCWd : CondWordModels walk? sp frameLo ir condWord)
    (hNotBox : ∀ c, condWord = some c → c.2.2.isCallerBox = false)
    (hSafe : EnvCallerBoxSafe saved D exitSt.1 ir)
    (hEval : evalIRTerm t ir = .jump tgt args) (hFind : findBlock? blocks.toList tgt = some tb)
    (hTgt : lookupKey fc.blocks tgt = some tgtEnv) :
    EnvCallerBoxSafe saved D tgtEnv (LowerProofs.bindBlockParams tb.params args ir) := by
  have hEdgeOf : ∀ srcEnv, SpillEnvModels sp frameLo srcEnv ir walk? exitSt.2.2 →
      EnvCallerBoxSafe saved D srcEnv ir →
      checkEdgeTo cleanSet fc blocks srcEnv (applyCondWrites exitSt.2.1 condW t true) exitSt.2.2
        tgt args useWalk allowWalkStep = true ∨
      checkEdgeTo cleanSet fc blocks srcEnv (applyCondWrites exitSt.2.1 condW t false) exitSt.2.2
        tgt args useWalk allowWalkStep = true ∨
      checkEdgeTo cleanSet fc blocks srcEnv exitSt.2.1 exitSt.2.2 tgt args useWalk allowWalkStep = true →
      EnvCallerBoxSafe saved D tgtEnv (LowerProofs.bindBlockParams tb.params args ir) := by
    intro srcEnv hM hS hOr
    have hE : checkSpillEdge srcEnv tgtEnv tb.params args useWalk allowWalkStep = true := by
      rcases hOr with h | h | h
      all_goals simp only [checkEdgeTo, hFind, hTgt, Bool.and_eq_true] at h
      all_goals exact h.1.2
    exact checkSpillEdge_callerBox hSavBP hDBP hM hS hE
  cases t
  all_goals simp only [evalIRTerm] at hEval
  all_goals try contradiction
  · obtain ⟨rfl, rfl⟩ := IRTermResult.jump.inj hEval
    exact hEdgeOf exitSt.1 hMod hSafe (Or.inr (Or.inr hTerm))
  all_goals simp only [checkSpillTerm, checkBranchTerm, Bool.and_eq_true] at hTerm
  all_goals split at hEval
  all_goals obtain ⟨rfl, rfl⟩ := IRTermResult.jump.inj hEval
  all_goals rename_i hCond
  · exact hEdgeOf _ (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo
      exitSt.1 _ ir true walk?
      useWalk exitSt.2.2 none hWalk hMod hCond)
      hCND hCond) hCWd hCond)
      (applyCondWord_callerBox hNotBox (applyCondNonDup_callerBox (spillRefineBranch_callerBox hSafe))) (Or.inl hTerm.1)
  · exact hEdgeOf _ (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo
      exitSt.1 _ ir false walk?
      useWalk exitSt.2.2 none hWalk hMod (Bool.eq_false_iff.mpr hCond))
      hCND (Bool.eq_false_iff.mpr hCond)) hCWd (Bool.eq_false_iff.mpr hCond))
      (applyCondWord_callerBox hNotBox (applyCondNonDup_callerBox (spillRefineBranch_callerBox hSafe))) (Or.inr
          (Or.inl hTerm.2))
  · exact hEdgeOf _ (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo
      exitSt.1 _ ir true walk?
      useWalk exitSt.2.2 none hWalk hMod hCond)
      hCND trivial) hCWd trivial)
      (applyCondWord_callerBox hNotBox (applyCondNonDup_callerBox (spillRefineBranch_callerBox hSafe))) (Or.inl hTerm.1)
  · exact hEdgeOf _ (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo
      exitSt.1 _ ir false walk?
      useWalk exitSt.2.2 none hWalk hMod (Bool.eq_false_iff.mpr hCond))
      hCND trivial) hCWd trivial)
      (applyCondWord_callerBox hNotBox (applyCondNonDup_callerBox (spillRefineBranch_callerBox hSafe))) (Or.inr
          (Or.inl hTerm.2))
  · exact hEdgeOf _ (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo
      exitSt.1 _ ir true walk?
      useWalk exitSt.2.2 none hWalk hMod hCond)
      hCND hCond) hCWd hCond)
      (applyCondWord_callerBox hNotBox (applyCondNonDup_callerBox (spillRefineBranch_callerBox hSafe))) (Or.inl hTerm.1)
  · exact hEdgeOf _ (applyCondWord_sound (applyCondNonDup_sound hWalk (spillRefineBranch_sound_walk sp frameLo
      exitSt.1 _ ir false walk?
      useWalk exitSt.2.2 none hWalk hMod (Bool.eq_false_iff.mpr hCond))
      hCND (Bool.eq_false_iff.mpr hCond)) hCWd (Bool.eq_false_iff.mpr hCond))
      (applyCondWord_callerBox hNotBox (applyCondNonDup_callerBox (spillRefineBranch_callerBox hSafe))) (Or.inr
          (Or.inl hTerm.2))
private theorem envCallerBoxSafe_callee {fcert ec hs p} {x : Input} {acc : SpillCheckOps}
    {u d : Nat} {spLo spHi frameLo : Int} {fc hc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {D : Ptr → Prop} {preEnv e0 : SpillEnv} {w : List (Int × Int)} {useWalk accClean : Bool}
    {walk? : Option SpillWalkSpec} {dst? : Option VReg} {args : Array VReg}
    {summary : SpillCallSummary} {ir : IRState} {hf : Func}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hBoxV : BoxOpsValid acc fcert ec hs p x)
    (hDeep : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ framesEnd)
    (hd1 : d + 1 ≤ fcert.maxDepth) (hu : u ∈ reachNodesAtDepth p d)
    (hCU : fc ∈ nodeCerts ec hs p u) (hSav : SavedAncestors p ec hs x d u saved)
    (hMemHc : hc ∈ hs)
    (hSp : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hWalk : walk?.isSome = useWalk)
    (hDSub : ∀ a, D a → backendPrivate a)
    (hDPriv : ∀ a, D a → x.privateRegion a)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo preEnv ir walk? accClean)
    (hW : SpillWrittenModels D ir.stackPtr w)
    (hSafe : EnvCallerBoxSafe saved D preEnv ir)
    (hEC : (!useWalk || !summary.entryClean || accClean) = true)
    (hSum : checkSpillCallSummary 0 4096 preEnv
      (callPostEnv useWalk preEnv dst? summary args
        (spillValLeCall (acc.boxCtx u spLo spHi) w (if useWalk then preEnv.maxAccCountGe else 0)
          (useWalk && preEnv.hasAcc0NonDup)))
      dst? args summary w useWalk (acc.boxCtx u spLo spHi) = true)
    (hLe0 : summary.calleeEntry.le e0 = true)
    (hParamsEq : summary.calleeParams = hf.params) :
    EnvCallerBoxSafe ((ir.stackPtr, fcBase fc, fcTotal fc) :: saved)
      (fun a => D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a)
      e0 (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) := by
  have hMaxF := (checkFrameLayout_max hLay).2
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := hSp ▸ sp_4096_toNat (by omega)
  have hCalSpNat : (ir.stackPtr + 4096).toNat = ir.stackPtr.toNat + 4096 := by
    rw [UInt64.toNat_add, show (4096 : UInt64).toNat = 4096 from rfl, hSpNat, Nat.mod_eq_of_lt (by omega)]
  have hFcB := nodeCerts_tot hCert hCU
  have hFcTot : fcTotal fc ≤ 4096 := Nat.le_trans hFcB hMaxF
  have hHcB := (checkCertFrames_parts hCert).2 hc hMemHc
  have hHcTot : fcTotal hc ≤ 4096 := Nat.le_trans hHcB hMaxF
  have hSavBP : ∀ fr ∈ ((ir.stackPtr, fcBase fc, fcTotal fc) :: saved),
      ∀ a, inFrameSpill fr.1 fr.2.1 fr.2.2 a → backendPrivate a := by
    intro fr hFr a hIn
    cases hFr with
    | head =>
      dsimp only at hIn ⊢
      exact inFrameSpill_subset_backendPrivate (by omega) (by omega) hFcTot hIn
    | tail _ hT =>
      obtain ⟨dist, _, ancFc, _, hLe, _, hAFc, hEq⟩ := hSav fr hT
      subst hEq
      dsimp only at hIn ⊢
      have hAFcB := nodeCerts_tot hCert hAFc
      have hATot : fcTotal ancFc ≤ 4096 := Nat.le_trans hAFcB hMaxF
      have hFrN := sp_4096_toNat (sp := x.initStackSp) (d := d - dist) (by omega)
      exact inFrameSpill_subset_backendPrivate (by omega) (by omega) hATot hIn
  have hDBP' : ∀ a, (D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a) →
      backendPrivate a := by
    intro a hOr
    rcases hOr with hD | hCal
    · exact hDSub a hD
    · exact inFrameSpill_subset_backendPrivate (by omega) (by omega) hHcTot hCal
  let calSaved := (ir.stackPtr, fcBase fc, fcTotal fc) :: saved
  let calD : Ptr → Prop := fun a => D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a
  let calIr := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
    ir.rodataBase ir.rodataBytes
  let bCtx? := acc.boxCtx u spLo spHi
  let valLe := spillValLeCall bCtx? w (if useWalk then preEnv.maxAccCountGe else 0)
    (useWalk && preEnv.hasAcc0NonDup)
  let ce := callEntryEnv preEnv summary.calleeParams args (-4096) useWalk
  have hRegCe : ∀ r, ValCallerBoxSafe calSaved calD (ce.get r) (calIr.vregs r) := by
    have hArgSafe : ∀ r, ValCallerBoxSafe calSaved calD
        (rebaseCallArg (-4096) useWalk (preEnv.get r)) (ir.vregs r) := fun r => by
      cases hV : preEnv.get r with
      | callerBox clean n z =>
        have hS := hSafe.1 r
        rw [hV] at hS
        have hM : (SpillVal.callerBox clean n z).Models (ir.stackPtr.toNat : Int) frameLo (ir.vregs r) := by
          cases walk? with
          | none => simpa [hV] using hPre.2 r
          | some ws =>
            obtain ⟨_, _, _, k, _, _, hRegs⟩ := hPre
            have hR := hRegs r
            rw [hV] at hR
            exact callerBox_models_of_opt (walk? := some ws) (kw := k) hR
        simp only [SpillVal.Models, spillAddr] at hM
        have hCore : ∀ z', ValCallerBoxSafe calSaved calD (.callerBox clean n z') (ir.vregs r) := fun _ => by
          refine ⟨fun k hk fr hFr hIn => ?_, fun hc1 k hk hOr => ?_⟩
          · dsimp only [calSaved] at hFr
            cases hFr with
            | head =>
              dsimp only at hIn ⊢
              have hAdd : (ir.vregs r + UInt64.ofNat k).toNat = (ir.vregs r).toNat + k := by
                rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              obtain ⟨_, hFLo, hFHi⟩ := inFrameSpill_bounds_gen (by omega) (by omega) hFcTot hIn
              have _ : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
              omega
            | tail _ hT => exact hS.1 k hk fr hT hIn
          · rcases hOr with hD | hCalIn
            · exact hS.2 hc1 k hk hD
            · have hAdd : (ir.vregs r + UInt64.ofNat k).toNat = (ir.vregs r).toNat + k := by
                rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              obtain ⟨_, hCLo, hCHi⟩ := inFrameSpill_bounds_gen (by omega) (by omega) hHcTot hCalIn
              have _ : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
              omega
        cases useWalk
        all_goals cases z
        all_goals exact hCore _
      | _ =>
        apply valCallerBoxSafe_of_not_box
        cases useWalk
        all_goals dsimp only [rebaseCallArg, rebaseSpillVal]
        all_goals try split
        all_goals rfl
    simpa [ce, callEntryEnv, SpillEnv.get, calIr, initFuncIRState, hParamsEq] using
      bindParallelVals_regInv hArgSafe hf.params.toList args.toList
        ({ entries := [] } : SpillEnv)
        { vregs := fun _ => 0, mem := ir.mem, stackPtr := ir.stackPtr + 4096,
          rodataBase := ir.rodataBase, rodataBytes := ir.rodataBytes } (fun _ => trivial)
  have hFitNotBox : ∀ {a b : SpillVal},
      fitSomeAcc (if useWalk then preEnv.maxAccCountGe else 0) a b = true → b.isCallerBox = false := by
    intro a b hF
    unfold fitSomeAcc at hF
    split at hF
    · rfl
    · rfl
    · exact Bool.noConfusion hF
  have hFitHdrSafe : ∀ {kw : Nat} {a b : SpillVal} {wv : UInt64},
      ValModelsOpt walk? kw ((ir.stackPtr + 4096).toNat : Int) frameLo a wv →
      fitHdrSafeBox (useWalk && preEnv.hasAcc0NonDup) a b = true →
      ValCallerBoxSafe calSaved calD b wv := by
    intro kw a b wv hMA hH
    unfold fitHdrSafeBox at hH
    cases hAddr : spillAddr a
    all_goals rw [hAddr] at hH
    all_goals try exact Bool.noConfusion hH
    cases b
    all_goals try exact Bool.noConfusion hH
    rename_i l h cl n z
    cases z
    all_goals try exact Bool.noConfusion hH
    simp only [Bool.and_eq_true, decide_eq_true_eq, isAcc0BodySpan] at hH
    have hAM : a.Models ((ir.stackPtr + 4096).toNat : Int) frameLo wv := by
      cases a
      all_goals try exact SpillVal.noConfusion hAddr
      all_goals cases walk?
      all_goals exact hMA
    unfold SpillVal.Models at hAM
    rw [hAddr] at hAM
    rcases hH.2.2 with ⟨_, _⟩ | ⟨_, _⟩
    all_goals exact valCallerBoxSafe_of_above_stack hSavBP hDBP' (u64_add_ofNat_above_stack (by omega) (by omega))
  have hValLeSafe : ∀ {kw : Nat} {a b : SpillVal} {wv : UInt64},
      ValModelsOpt walk? kw ((ir.stackPtr + 4096).toNat : Int) frameLo a wv →
      ValCallerBoxSafe calSaved calD a wv → valLe a b = true →
      ValCallerBoxSafe calSaved calD b wv := by
    intro kw a b wv hMA hSA hVL
    cases hBS : acc.boxSpills u with
    | none =>
      simp only [valLe, bCtx?, SpillCheckOps.boxCtx, hBS, Option.map_none, spillValLeCall, Bool.or_eq_true] at hVL
      rcases hVL with (hS | hF) | hH
      · exact valCallerBoxSafe_le hSavBP hDBP' hMA hSA hS
      · exact valCallerBoxSafe_of_not_box (hFitNotBox hF)
      · exact hFitHdrSafe hMA hH
    | some ivs =>
      simp only [valLe, bCtx?, SpillCheckOps.boxCtx, hBS, Option.map_some, spillValLeCall, Bool.or_eq_true] at hVL
      rcases hVL with (((hS | hF) | hH) | hB) | hR
      rotate_right
      · unfold regionPtrFitsBox at hR
        split at hR
        rotate_left
        · exact Bool.noConfusion hR
        rename_i bl bh l h clean n z
        have ⟨hN, hFloor, hbl, hlh, hFit, hTop⟩ := of_decide_eq_true hR
        simp only [regionTop] at hTop
        have hAM : (SpillVal.regionPtr bl bh l h).Models ((ir.stackPtr + 4096).toNat : Int) frameLo wv := by
          cases walk?
          all_goals exact hMA
        simp only [SpillVal.Models, spillAddr] at hAM
        obtain ⟨-, -, -, hw1, hw2⟩ := hAM
        have above : ∀ k < n, framesEnd ≤ (wv + UInt64.ofNat k).toNat := by
          intro k hk
          have hAdd : (wv + UInt64.ofNat k).toNat = wv.toNat + k := by
            rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          omega
        have below : ∀ a : Ptr, a.toNat < framesEnd → ∀ k < n, wv + UInt64.ofNat k ≠ a := by
          intro a ha k hk e
          have := above k hk
          rw [e] at this
          omega
        have _ : STACK_MEM_LO.toNat = 0x200000000 := rfl
        have _ : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
        refine ⟨fun k hk fr hFr hIn => ?_, fun _ k hk hD => ?_⟩
        · have low : ∀ a, inFrameSpill fr.1 fr.2.1 fr.2.2 a → a.toNat < framesEnd := by
            intro a hIn
            dsimp only [calSaved] at hFr
            cases hFr with
            | head =>
              dsimp only at hIn ⊢
              have := inFrameSpill_bounds_gen (by omega) (by omega) hFcTot hIn
              omega
            | tail _ hT =>
              obtain ⟨dist, _, ancFc, _, hLe, _, hAFc, hEq⟩ := hSav fr hT
              subst hEq
              dsimp only at hIn ⊢
              have hATot : fcTotal ancFc ≤ 4096 := Nat.le_trans (nodeCerts_tot hCert hAFc) hMaxF
              have hFrN := sp_4096_toNat (sp := x.initStackSp) (d := d - dist) (by omega)
              have := inFrameSpill_bounds_gen (by omega) (by omega) hATot hIn
              omega
          exact below _ (low _ hIn) k hk rfl
        · have low : (wv + UInt64.ofNat k).toNat < framesEnd := by
            rcases hD with hD | hCal
            · have inside := frameSpillPrivate_bounds hMaxF hCert hSpLo hSpHi ((hBoxV.2.2 u ivs hBS).2 _ (hDPriv _ hD))
              omega
            · have := inFrameSpill_bounds_gen (by omega) (by omega) hHcTot hCal
              omega
          exact below _ low k hk rfl
      · exact valCallerBoxSafe_le hSavBP hDBP' hMA hSA hS
      · exact valCallerBoxSafe_of_not_box (hFitNotBox hF)
      · exact hFitHdrSafe hMA hH
      · have ⟨hIvsEq, hPrivF⟩ := hBoxV.2.2 u ivs hBS
        subst hIvsEq
        unfold stackPtrFitsCallerBox at hB
        cases hAddr : spillAddr a
        all_goals rw [hAddr] at hB
        all_goals try exact Bool.noConfusion hB
        cases b
        all_goals try exact Bool.noConfusion hB
        rename_i bl bh l h clean n ba
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hB
        have hAM : a.Models ((ir.stackPtr + 4096).toNat : Int) frameLo wv := by
          cases a
          all_goals try exact SpillVal.noConfusion hAddr
          cases walk?
          all_goals exact hMA
        unfold SpillVal.Models at hAM
        rw [hAddr] at hAM
        refine ⟨fun k hk fr hFr hIn => ?_, fun hc1 k hk hOr => ?_⟩
        · have hAdd : (wv + UInt64.ofNat k).toNat = wv.toNat + k := by
            rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hAct : ActiveAndSaved fc ir.stackPtr saved (wv + UInt64.ofNat k) := by
            dsimp only [calSaved] at hFr
            cases hFr with
            | head => exact Or.inl hIn
            | tail _ hT => exact Or.inr ⟨fr, hT, hIn⟩
          obtain ⟨iv, hIvMem, hIvLo, hIvHi⟩ :=
            reach_activeAndSaved_mem_ancSpills hMaxF hCert hSpLo hSpHi (Nat.le_of_succ_le hd1) hSp hCU hSav hAct
          have hDisj := hB.1.2 iv hIvMem
          omega
        · have hAdd : (wv + UInt64.ofNat k).toNat = wv.toNat + k := by
            rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rcases hOr with hD | hCalIn
          · rcases hB.2 with hNotC | hAll
            · rcases hNotC with hF | hCov
              · simp [hc1] at hF
              · exact ivCoveredBy_sound hW hCov _ (by omega) (by omega) hD
            · have hPriv := hPrivF _ (hDPriv _ hD)
              obtain ⟨iv, hIvMem, hIvLo, hIvHi⟩ :=
                frameSpillPrivate_mem_allReachSpills hMaxF hCert hSpLo hSpHi (Nat.le_of_succ_le hd1) hu hPriv
              have hDisj := hAll iv hIvMem
              omega
          · obtain ⟨_, hCLo, _⟩ := inFrameSpill_bounds_gen (by omega) (by omega) hHcTot hCalIn
            omega
  have hShift : checkSpillCallSummary (ir.stackPtr.toNat : Int) ((ir.stackPtr.toNat : Int) + 4096)
      preEnv (callPostEnv useWalk preEnv dst? summary args valLe)
      dst? args summary w useWalk bCtx? = true := by
    rw [checkSpillCallSummary_shift _ _ _ _ _ _ _ useWalk bCtx?]
    exact hSum
  have hBoxSp : ∀ ctx, bCtx? = some ctx →
      ctx.1 + 4096 ≤ (ir.stackPtr.toNat : Int) + 4096 ∧ (ir.stackPtr.toNat : Int) + 4096 ≤ ctx.2.1 + 4096 := by
    intro ctx hEq
    simp only [bCtx?, SpillCheckOps.boxCtx, Option.map_eq_some_iff] at hEq
    rcases hEq with ⟨_, _, rfl⟩
    dsimp only
    exact ⟨by omega, by omega⟩
  have hCalMod : SpillEnvModels ((ir.stackPtr + 4096).toNat : Int) frameLo summary.calleeEntry calIr walk?
      (if useWalk then summary.entryClean else true) := by
    have h1 := spillCall_sound_walk (ir.stackPtr.toNat : Int) ((ir.stackPtr.toNat : Int) + 4096)
      frameLo preEnv (callPostEnv useWalk preEnv dst? summary args valLe) dst? args summary ir
      (ir.stackPtr + 4096) w walk? useWalk accClean none hWalk
      (fun hUW hS => by
        simp [hUW, hS] at hEC
        exact hEC)
      hPre (by omega) hShift hBoxSp
    have hCalSpInt : ((ir.stackPtr + 4096).toNat : Int) = (ir.stackPtr.toNat : Int) + 4096 := by omega
    simpa only [calIr, initFuncIRState, enterCallState, hParamsEq, hCalSpInt] using
      spillEnvModels_dropK h1
  have hSumSafe : EnvCallerBoxSafe calSaved calD summary.calleeEntry calIr := by
    have ⟨hSlotsNB, hBoxesNB, hRegBox⟩ := spillCall_entry_callerBox_le (ir.stackPtr.toNat : Int)
      ((ir.stackPtr.toNat : Int) + 4096) frameLo preEnv
      (callPostEnv useWalk preEnv dst? summary args valLe) dst? args summary ir (ir.stackPtr + 4096)
      w walk? useWalk accClean hWalk hPre (by omega) hShift
    refine ⟨fun r => ?_, hSlotsNB, hBoxesNB⟩
    cases hG : summary.calleeEntry.get r with
    | callerBox clean n ba =>
      obtain ⟨hVL, hCM⟩ := hRegBox r clean n ba hG
      have hCeEq : callEntryEnv preEnv summary.calleeParams args
          ((ir.stackPtr.toNat : Int) - ((ir.stackPtr.toNat : Int) + 4096)) useWalk = ce := by
        have hD : (ir.stackPtr.toNat : Int) - ((ir.stackPtr.toNat : Int) + 4096) = -4096 := by omega
        rw [hD]
      have hCalEq : enterCallState ir summary.calleeParams args (ir.stackPtr + 4096) = calIr := by
        simp only [enterCallState, calIr, initFuncIRState, hParamsEq]
      rw [hCeEq] at hVL hCM
      rw [hCalEq] at hCM
      cases walk? with
      | none =>
        exact hValLeSafe (kw := 0) (by simpa [ValModelsOpt, hCalSpNat] using hCM) (hRegCe r) hVL
      | some ws =>
        obtain ⟨kw, _, hCM'⟩ := hCM
        exact hValLeSafe (kw := kw) (by simpa [ValModelsOpt, hCalSpNat] using hCM') (hRegCe r) hVL
    | _ => exact trivial
  exact envCallerBoxSafe_le hSavBP hDBP' hCalMod hSumSafe hLe0
private theorem runSpillStmtsWith_snoc {acc cert u spLo spHi sa s mid post} :
    ∀ {pre st}, runSpillStmtsWith acc cert u spLo spHi sa st pre = some mid →
      stepSpillStmtWith acc cert u spLo spHi sa mid s = some post →
      runSpillStmtsWith acc cert u spLo spHi sa st (pre ++ [s]) = some post
  | [], _, h, step => by
      obtain rfl := Option.some.inj h
      simp only [List.nil_append, runSpillStmtsWith, step, Option.bind_some]
  | head :: _, st, h, step => by
      obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp h
      simp only [List.cons_append, runSpillStmtsWith, first, Option.bind_some]
      exact runSpillStmtsWith_snoc rest step
private def LocModelsWith (acc : SpillCheckOps) (cert : SpillProgCert) (maxDepth : Nat) (initStackSp : Int)
    (p : Program) (u : Nat) (f : Func) (fcert : SpillFuncCert) (saved : List (UInt64 × Nat × Nat))
    (D : Ptr → Prop) (loc : Location) (ir : IRState) (walk? : Option SpillWalkSpec := none) : Prop :=
  let (spLo, spHi) := nodeSpBounds initStackSp (depthsOfNode p maxDepth u)
  let cleanSet := computeWalkCleanBlocks acc cert u spLo spHi fcert f
  spLo ≤ (ir.stackPtr.toNat : Int) ∧ (ir.stackPtr.toNat : Int) ≤ spHi ∧
  match loc with
  | .block bid => ∃ env, lookupKey fcert.blocks bid = some env ∧
      SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo env ir walk?
        (!cert.useAccWalk || bid ∈ cleanSet) ∧
      SpillWrittenModels D ir.stackPtr (blockWritten fcert bid) ∧
      EnvCallerBoxSafe saved D env ir
  | .stmts ss => ∃ env w accClean exitSt,
      SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo env ir walk? accClean ∧
      SpillWrittenModels D ir.stackPtr w ∧
      EnvCallerBoxSafe saved D env ir ∧
      runSpillStmtsWith acc cert u spLo spHi f.stackAllocBytes (env, w, accClean) ss = some exitSt ∧
      -- The state is the block's, run over the statements before this one.
      ∃ b ∈ f.blocks.toList, ∃ pre start, b.stmts.toList = pre ++ ss ∧ lookupKey fcert.blocks b.id = some start ∧
        runSpillStmtsWith acc cert u spLo spHi f.stackAllocBytes
          (start, blockWritten fcert b.id, !cert.useAccWalk || b.id ∈ cleanSet) pre = some (env, w, accClean)
private theorem frame_depth {acc maxDepth cert p} {sp : UInt64}
    (h : checkSpillProgWith acc maxDepth sp.toNat cert p = true) : sp.toNat + 4096 * maxDepth ≤ framesEnd := by
  have := checkSpillProgWith_depth h
  omega
private theorem stmtStepsD_spill_step_with {acc fcert cert p ec hs x}
    (walk? : Option SpillWalkSpec := none) (hWalk : walk?.isSome = cert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (hCalAnc : CalAncDisjoint acc fcert ec hs p x)
    (hBoxV : BoxOpsValid acc fcert ec hs p x)
    (hPrivRegion : ∀ a : Ptr, x.privateRegion a → (a.toNat : Int) < cert.frameLo ∨ a.toNat < framesEnd)
    {u d : Nat} {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)} {b : Block}
    (hd : d ≤ fcert.maxDepth) (hu : u ∈ reachNodesAtDepth p d) (hFu : funcOfNode p u = some f)
    (hCU : fc ∈ nodeCerts ec hs p u) (hSav : SavedAncestors p ec hs x d u saved)
    (hb : b ∈ f.blocks.toList) {spLo spHi : Int} {ss : List Stmt} (hSub : ∀ s ∈ ss, s ∈ b.stmts.toList)
    (hSpD : ∀ {ir0 : IRState}, ir0.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d →
      spLo ≤ (ir0.stackPtr.toNat : Int) ∧ (ir0.stackPtr.toNat : Int) ≤ spHi)
    {D : Ptr → Prop} {preSt postSt : SpillEnv × List (Int × Int) × Bool} {ir ir' : IRState} {env env' : Host}
    {D' : Ptr → Prop}
    (hSp0 : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hRun : runSpillStmtsWith acc cert u spLo spHi f.stackAllocBytes preSt ss = some postSt)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) cert.frameLo preSt.1 ir walk? preSt.2.2)
    (hW : SpillWrittenModels D ir.stackPtr preSt.2.1)
    (hSafe : EnvCallerBoxSafe saved D preSt.1 ir)
    (hSteps : StmtStepsD p hs x fc d saved D ss ir env D' ir' env')
    (hFits : Fits p cert.need fcert.maxDepth cert.allocLo ir.mem ss) :
    SpillEnvModels (ir'.stackPtr.toNat : Int) cert.frameLo postSt.1 ir' walk? postSt.2.2 ∧
      SpillWrittenModels D' ir'.stackPtr postSt.2.1 ∧
      CondWrittenModels D' ir' postSt.2.1 (lastCallCondWrites cert spLo spHi postSt.1 ss) ∧
      CondNonDupModels walk? ir' (lastCallCondNonDup cert ss) ∧
      EnvCallerBoxSafe saved D' postSt.1 ir' ∧
      CondWordModels walk? (ir'.stackPtr.toNat : Int) cert.frameLo ir' (lastCallCondWord cert ss) := by
  have facts := checkSpillProgWith_allocFacts hProg
  induction hSteps generalizing preSt with
  | nil =>
    cases hRun
    refine ⟨hPre, hW, trivial, ?_, hSafe, trivial⟩
    cases walk?
    all_goals trivial
  | @plain D s rest ir ir1 env D'' ir'' env'' he _ ih =>
    obtain ⟨midSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have ⟨hLo, hHi⟩ := hSpD hSp0
    obtain ⟨hSp1, hM1, hW1⟩ := stepSpillStmtWith_plain_sound walk? hWalk (fun _ _ _ h => by cases h ▸ he)
      (fun _ _ _ h => by cases h ▸ he) (fun _ _ _ _ h => by cases h ▸ he) (hFits.room facts) hLo hHi hStep hPre hW he
    have hPostEq := stepSpillStmtWith_plain_env (fun _ _ _ h => by cases h ▸ he)
      (fun _ _ _ h => by cases h ▸ he) (fun _ _ _ _ h => by cases h ▸ he) hStep
    have hS1 : EnvCallerBoxSafe saved (stmtNextDirty D ir s) midSt.1 ir1 := by
      rw [hPostEq]
      exact envCallerBoxSafe_plain hPre hSafe he
    obtain ⟨hFits', _⟩ := hFits.plain (plain_keeps hLo hHi hStep hPre he) he
    have hRes := ih (fun t ht => hSub t (List.mem_cons_of_mem _ ht)) (hSp1.trans hSp0) hRest hM1 hW1 hS1 hFits'
    cases rest with
    | nil =>
      refine ⟨hRes.1, hRes.2.1, ?_, ?_, hRes.2.2.2.2.1, ?_⟩
      · cases s
        all_goals try exact absurd rfl (by cases he)
        all_goals trivial
      · cases s
        all_goals try exact absurd rfl (by cases he)
        all_goals cases walk?
        all_goals trivial
      · cases s
        all_goals try exact absurd rfl (by cases he)
        all_goals trivial
    | cons _ _ => exact hRes
  | @syscall D dst sym args rest ir env rv mem' env' D'' ir'' env'' hc _ ih =>
    obtain ⟨midSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have ⟨hLo, hHi⟩ := hSpD hSp0
    have hRest' := stepSpillStmtWith_syscall hStep hRest
    have hSpRet := (retState_fields ir dst rv mem').1
    have hW1 := writtenAfterSyscall_sound_walk D (ir.stackPtr.toNat : Int) spLo spHi cert.frameLo
      f.stackAllocBytes preSt.1 preSt.2.1 dst sym args ir rv mem' env env' walk? preSt.2.2
      hLo hHi (spillEnvModels_dropK hPre) hW hc
    have hS1 := envCallerBoxSafe_syscall (useWalk := cert.useAccWalk) (dst := dst) (sym := sym)
      (args := args) (rv := rv) (mem' := mem') hSafe
    have hRes := ih (fun t ht => hSub t (List.mem_cons_of_mem _ ht)) (hSpRet.trans hSp0) hRest'
      (hSpRet ▸ spillEnvModels_syscall_walk hWalk hHi hPre hc) hW1 hS1
      (((retState_fields ir dst rv mem').2.2.2).symm ▸ (hFits.host (mem' := mem') fun some =>
        syscall_keeps_of_env hHi hPre hStep some hc).1)
    cases rest with
    | nil =>
      refine ⟨hRes.1, hRes.2.1, trivial, ?_, hRes.2.2.2.2.1, trivial⟩
      cases walk?
      all_goals trivial
    | cons _ _ => exact hRes
  | @resume D dst fnLabel args rest ir env hf fuel rv mem' env' D'' ir'' env'' hFind hArgs hCall hRestSteps ih =>
    obtain ⟨midSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have ⟨hLo, hHi⟩ := hSpD hSp0
    obtain ⟨hRetM, hSpRet, hW1, hCW1, hCND1⟩ := call_resume_spill_sound walk? hWalk hLay hCert hSpLo hSpHi hProg
      hCalAnc hd hu hFu hCU hSav hb (callsIn_call (hSub _ (List.mem_cons_self ..))) hSp0 hLo hHi hPre hW
      (by simpa only [stepSpillStmtWith] using hStep) hFind (by rw [hCall]; rfl)
      (hFits.enter (i := 0) rfl hFind)
    obtain ⟨_, _, _, _, hCalG⟩ := call_ret_env_sound hWalk hLay hSpHi hProg
      (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg fuel) hu hFu hb
      (callsIn_call (hSub _ (List.mem_cons_self ..))) hSp0 hLo hHi hPre
      (by simpa only [stepSpillStmtWith] using hStep) hFind (by rw [hCall]; rfl)
      (hFits.enter (i := 0) rfl hFind)
    have hFits' : Fits p cert.need fcert.maxDepth cert.allocLo (retState ir dst rv mem').mem rest :=
      ((retState_fields ir dst rv mem').2.2.2).symm ▸ (hFits.back (i := 0) rfl hFind hCalG).1
    have hS1 : EnvCallerBoxSafe saved
        (CertifiedAdmissibility.callNextDirty p hs x fc d saved D ir env hf args fuel)
        midSt.1 (retState ir dst rv mem') := by
      dsimp only [stepSpillStmtWith, stepSpillCallWith] at hStep
      cases hLk : lookupKey cert.helpers fnLabel with
      | none => simp [hLk] at hStep
      | some hfc =>
        simp only [hLk] at hStep
        split at hStep
        · cases hStep
          exact envCallerBoxSafe_resume hLay hCert hSpHi hBoxV.1 hPrivRegion hd hSp0 hPre hSafe
        · cases hStep
    cases rest with
    | nil =>
      cases hRestSteps
      cases hRest
      exact ⟨hRetM, hW1, hCW1, hCND1, hS1, trivial⟩
    | cons _ _ =>
      exact ih (fun t ht => hSub t (List.mem_cons_of_mem _ ht)) (hSpRet.trans hSp0) hRest hRetM hW1 hS1 hFits'
  | @resumeTagWord D t w fnLabel args rest ir env hf fuel a b mem' env' D'' ir'' env'' hFind hArgs hCall hRestSteps
      ih =>
    obtain ⟨midSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have ⟨hLo, hHi⟩ := hSpD hSp0
    obtain ⟨mid0, hfcW, hCallStep, hLookW, rfl⟩ := stepSpillStmtWith_callTagWord_inv hStep
    obtain ⟨hRetM, hSpRet, hW1, hCW1, hCND1⟩ := call_resume_spill_sound walk? hWalk hLay hCert hSpLo hSpHi hProg
      hCalAnc hd hu hFu hCU hSav hb (callsIn_callTagWord (hSub _ (List.mem_cons_self ..))) hSp0 hLo hHi hPre hW
      (by simpa only [stepSpillStmtWith] using hCallStep) hFind (by rw [hCall]; rfl)
      (hFits.enter (i := 0) rfl hFind)
    obtain ⟨_, _, _, hWd, hCalG⟩ := call_ret_env_sound hWalk hLay hSpHi hProg
      (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg fuel) hu hFu hb
      (callsIn_callTagWord (hSub _ (List.mem_cons_self ..))) hSp0 hLo hHi hPre
      (by simpa only [stepSpillStmtWith] using hCallStep) hFind (by rw [hCall]; rfl)
      (hFits.enter (i := 0) rfl hFind)
    have hFits' := (hFits.back (i := 0) rfl hFind hCalG).1
    have hWM := hWd hfcW hLookW
    rw [hCall] at hWM
    obtain ⟨hAfter, hCW⟩ := tagWord_after (args := args) (t := t) (w := w) hWalk hLookW hRetM hWM
    have hS0 : EnvCallerBoxSafe saved
        (CertifiedAdmissibility.callNextDirty p hs x fc d saved D ir env hf args fuel)
        mid0.1 (retState ir (some t) a mem') := by
      dsimp only [stepSpillStmtWith, stepSpillCallWith] at hCallStep
      cases hLk : lookupKey cert.helpers fnLabel with
      | none => simp [hLk] at hCallStep
      | some hfc =>
        simp only [hLk] at hCallStep
        split at hCallStep
        · cases hCallStep
          exact envCallerBoxSafe_resume hLay hCert hSpHi hBoxV.1 hPrivRegion hd hSp0 hPre hSafe
        · cases hCallStep
    have hS1 := envCallerBoxSafe_setWord (w := w) (b := b) hS0
      (callSiteWordVal_not_box cert.useAccWalk hfcW.summary.calleeRetWord 4096)
    cases rest with
    | nil =>
      cases hRestSteps
      cases hRest
      refine ⟨hAfter, hW1, trivial, ?_, hS1, hCW⟩
      cases walk?
      all_goals trivial
    | cons _ _ =>
      exact ih (fun t ht => hSub t (List.mem_cons_of_mem _ ht)) (preSt := (mid0.1.set w (callSiteWordVal
          cert.useAccWalk hfcW.summary.calleeRetWord 4096),
        mid0.2.1, mid0.2.2)) (hSpRet.trans hSp0) hRest hAfter hW1 hS1 hFits'
/-- What the count must leave room for at a location of a run. -/
private def LocFits (p : Program) (c : AllocBound.AllocCert) (maxDepth : Nat) (lo : Option Int) (u : Nat) (f : Func)
    (mem : UInt64 → UInt8) : Location → Prop
  | .block bid => Room maxDepth lo mem ((needOf c u f).getD bid 0)
  | .stmts ss => Fits p c maxDepth lo mem ss
private theorem reach_spill_models_with {acc fcert cert p ec hs x f fc d saved D loc ir env}
    (walk? : Option SpillWalkSpec := none) (hWalk : walk?.isSome = cert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgWith acc fcert.maxDepth x.initStackSp.toNat cert p = true)
    (hCalAnc : CalAncDisjoint acc fcert ec hs p x)
    (hBoxV : BoxOpsValid acc fcert ec hs p x)
    (hPrivRegion : ∀ a : Ptr, x.privateRegion a → (a.toNat : Int) < cert.frameLo ∨ a.toNat < framesEnd)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) cert.frameLo cert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : cert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (hr : ReachD p ec hs x f fc d saved D loc ir env) :
    ∃ u fcert', LocFits p cert.need fcert.maxDepth cert.allocLo u f ir.mem loc ∧ d ≤ fcert.maxDepth ∧ u ∈ reachNodesAtDepth p d ∧ funcOfNode p u = some f ∧
      fc ∈ nodeCerts ec hs p u ∧ SavedAncestors p ec hs x d u saved ∧
      (u = 0 ∧ fcert' = cert.entry ∨ ∃ i, u = i + 1 ∧ p.helpers[i]? = some f ∧
        lookupKey cert.helpers f.labelPrefix = some fcert') ∧
      LocModelsWith acc cert fcert.maxDepth x.initStackSp.toNat p u f fcert' saved D loc ir walk? := by
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMaxF : fcert.maxFrameBytes ≤ 4096 := (checkFrameLayout_max hLay).2
  have facts := checkSpillProgWith_allocFacts hProg
  induction hr with
  | entry =>
    obtain ⟨_, hInitEmp, hEntNB, hSlNB, hEntryChk, _⟩ := checkSpillProgWith_parts hProg
    obtain ⟨_, hInitLe, ⟨e0, hBlk0, hLe0⟩, _, _, hClean0, _, _, _⟩ := checkSpillFuncWith_parts hEntryChk
    let st0 := initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata
    have hSp0 : st0.stackPtr = x.initStackSp := initFuncIRState_stackPtr ..
    have hBd0 := nodeSpBounds_mem (initStackSp := x.initStackSp.toNat)
      (depthsOfNode_mem (p := p) (maxDepth := fcert.maxDepth) (Nat.zero_le _) (List.mem_cons_self ..))
    have hZ0 : (↑(0 : Nat) : Int) = 0 := rfl
    have hLo0 : (nodeSpBounds (x.initStackSp.toNat : Int) (depthsOfNode p fcert.maxDepth 0)).1 ≤
        (st0.stackPtr.toNat : Int) := by
      rw [hSp0]
      simpa only [hZ0, Int.mul_zero, Int.add_zero] using hBd0.1
    have hHi0 : (st0.stackPtr.toNat : Int) ≤
        (nodeSpBounds (x.initStackSp.toNat : Int) (depthsOfNode p fcert.maxDepth 0)).2 := by
      rw [hSp0]
      simpa only [hZ0, Int.mul_zero, Int.add_zero] using hBd0.2
    have hCleanInit : (!cert.useAccWalk || 0 ∈ computeWalkCleanBlocks acc cert 0
        (nodeSpBounds (x.initStackSp.toNat : Int) (depthsOfNode p fcert.maxDepth 0)).1
        (nodeSpBounds (x.initStackSp.toNat : Int) (depthsOfNode p fcert.maxDepth 0)).2
        cert.entry p.entry) = true := by
      cases hUW : cert.useAccWalk
      · rfl
      · simp [hUW] at hClean0
        simpa [hUW] using hClean0
    have hM0 : SpillEnvModels (st0.stackPtr.toNat : Int) cert.frameLo e0 st0 walk?
        (!cert.useAccWalk || 0 ∈ computeWalkCleanBlocks acc cert 0
          (nodeSpBounds (x.initStackSp.toNat : Int) (depthsOfNode p fcert.maxDepth 0)).1
          (nodeSpBounds (x.initStackSp.toNat : Int) (depthsOfNode p fcert.maxDepth 0)).2
          cert.entry p.entry) := by
      rw [hSp0, hCleanInit]
      exact spillEnv_le_sound_walk _ _ _ e0 st0 walk? true none hLe0 hInit
    have hW0 : SpillWrittenModels (ActiveAndSaved ec x.initStackSp []) st0.stackPtr (blockWritten cert.entry 0) := by
      rw [hInitEmp] at hInitLe
      exact writtenLe_sound hInitLe (fun _ h => nomatch h)
    have hInitSafe : EnvCallerBoxSafe [] (ActiveAndSaved ec x.initStackSp [])
        cert.entry.summary.calleeEntry st0 := by
      refine ⟨fun r => ?_, hSlNB⟩
      apply valCallerBoxSafe_of_not_box
      by_cases hMem : ∃ v, (r, v) ∈ cert.entry.summary.calleeEntry.entries
      · rcases hMem with ⟨v, hv⟩
        have go : ∀ xs : List (VReg × SpillVal), (∀ kv ∈ xs, kv.2.isCallerBox = false) →
            (SpillEnv.getList xs r).isCallerBox = false := by
          intro xs
          induction xs with
          | nil => exact fun _ => rfl
          | cons kv rest ih =>
            intro hAll
            simp only [SpillEnv.getList]
            split
            · exact hAll kv (List.mem_cons_self ..)
            · exact ih fun kv' h => hAll kv' (List.mem_cons_of_mem _ h)
        exact go _ hEntNB
      · simp [SpillEnv.get, getList_none r cert.entry.summary.calleeEntry.entries (fun v hv => hMem ⟨v, hv⟩),
          SpillVal.isCallerBox]
    have hD0BP : ∀ a, ActiveAndSaved ec x.initStackSp [] a → backendPrivate a := fun a ha => by
      rcases ha with hCur | ⟨_, hNil, _⟩
      · have hEcTot := (checkCertFrames_parts hCert).1
        exact inFrameSpill_subset_backendPrivate (by omega) (by omega)
          (Nat.le_trans hEcTot hMaxF) hCur
      · cases hNil
    have hS0 : EnvCallerBoxSafe [] (ActiveAndSaved ec x.initStackSp []) e0 st0 :=
      envCallerBoxSafe_le (fun _ h => nomatch h) hD0BP hInit hInitSafe hLe0
    have hRoom0 : Room fcert.maxDepth cert.allocLo st0.mem ((needOf cert.need 0 p.entry).getD 0 0) := by
      intro some
      obtain ⟨l, eq⟩ := Option.isSome_iff_exists.mp some
      have taken0 : AllocBound.taken st0.mem = 0 := by
        rw [show st0.mem = x.initMem from bindParallelVals_mem _ _, AllocBound.taken, hZero some]
        rfl
      have := (AllocBound.verify_parts (facts l eq).1).2.2.1
      rw [taken0, Nat.zero_add]
      exact this
    exact ⟨0, cert.entry, hRoom0, Nat.zero_le _, List.mem_cons_self .., rfl, List.mem_cons_self ..,
      fun _ h => False.elim (List.not_mem_nil h), Or.inl ⟨rfl, rfl⟩,
      hLo0, hHi0, e0, hBlk0, hM0, hW0, hS0⟩
  | body hrPre hb ih =>
    obtain ⟨u, fcert', hRoom, hd, hu, hFu, hCU, hSav, hHas, hLo, hHi, bEnv, hBlkEnv, hMod, hW, hSafe⟩ := ih
    have hFuncChk := checkSpillProgWith_at hProg hd hu hFu hHas
    obtain ⟨_, exitSt, hRun, _, _⟩ := checkSpillBlockWith_at hFuncChk hb hBlkEnv
    refine ⟨u, fcert', (hRoom.block facts (node_of_has hFu hHas) hb).1, hd, hu, hFu, hCU, hSav, hHas, hLo, hHi, bEnv,
      blockWritten fcert' _,
      _, exitSt, hMod, hW, hSafe, hRun, _, List.mem_of_find?_eq_some (by unfold findBlock? at hb; exact hb), [], bEnv, rfl, ?_, ?_⟩
    all_goals
      have found := hb
      unfold findBlock? at found
      have hid := List.find?_some found
      simp only [beq_iff_eq] at hid
    · exact hid ▸ hBlkEnv
    · subst hid; rfl
  | @plain fCur _ _ _ _ _ _ _ _ _ _ he ih =>
    obtain ⟨u, fcert', hFits, hd, hu, hFu, hCU, hSav, hHas, hLo, hHi, preEnv, w, ac, exitSt, hMod, hW, hSafe, hRun, b', hb', pre, start, hAt, hStart, hPre⟩ := ih
    obtain ⟨midSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨hSp1, hM1, hW1⟩ := stepSpillStmtWith_plain_sound walk? hWalk (fun _ _ _ h => by cases h ▸ he)
      (fun _ _ _ h => by cases h ▸ he) (fun _ _ _ _ h => by cases h ▸ he) (hFits.room facts) hLo hHi hStep hMod hW he
    have hPostEq := stepSpillStmtWith_plain_env (fun _ _ _ h => by cases h ▸ he)
      (fun _ _ _ h => by cases h ▸ he) (fun _ _ _ _ h => by cases h ▸ he) hStep
    have hS1 := hPostEq ▸ envCallerBoxSafe_plain (allocLo := cert.allocLo) hMod hSafe he
    have hFits' := (hFits.plain (plain_keeps hLo hHi hStep hMod he) he).1
    exact ⟨u, fcert', hFits', hd, hu, hFu, hCU, hSav, hHas, hSp1 ▸ hLo, hSp1 ▸ hHi, midSt.1, midSt.2.1,
      midSt.2.2, exitSt, hM1, hW1, hS1, hRest, b', hb', pre ++ [_], start, by simpa using hAt, hStart,
      runSpillStmtsWith_snoc hPre hStep⟩
  | @syscall fCur _ _ _ _ dst sym args _ ir env rv mem' env' _ hSys ih =>
    obtain ⟨u, fcert', hFits, hd, hu, hFu, hCU, hSav, hHas, hLo, hHi, preEnv, w, ac, exitSt, hMod, hW, hSafe, hRun, b', hb', pre, start, hAt, hStart, hPre⟩ := ih
    obtain ⟨midSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have hRest' := stepSpillStmtWith_syscall hStep hRest
    have hMid : midSt = (syscallPostEnv cert.useAccWalk preEnv dst,
        writtenAfterStmt (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
          (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2 cert.frameLo fCur.stackAllocBytes
          preEnv w (.syscall dst sym args),
        if cert.useAccWalk then spillStmtClean (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
          (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2 preEnv (.syscall dst sym args) ac
          else ac) := by
      have h := hStep
      simp only [stepSpillStmtWith] at h
      split at h
      · exact (Option.some.inj h).symm
      · cases h
    have hSpRet := (retState_fields ir dst rv mem').1
    have hFits' := (hFits.host (mem' := mem') fun some =>
      syscall_keeps_of_env hHi hMod hStep some hSys).1
    exact ⟨u, fcert', ((retState_fields ir dst rv mem').2.2.2).symm ▸ hFits', hd, hu, hFu, hCU, hSav, hHas,
      hSpRet ▸ hLo, hSpRet ▸ hHi, _, _, _, exitSt,
      hSpRet ▸ spillEnvModels_syscall_walk hWalk hHi hMod hSys,
      writtenAfterSyscall_sound_walk _ (ir.stackPtr.toNat : Int) _ _ cert.frameLo
        fCur.stackAllocBytes preEnv w dst sym args ir rv mem' env env' walk? ac hLo hHi hMod hW hSys,
      envCallerBoxSafe_syscall hSafe, hRest', b', hb', pre ++ [_], start, by simpa using hAt, hStart,
      hMid ▸ runSpillStmtsWith_snoc hPre hStep⟩
  | @callee _ fcCur dCur savedCur _ _ _ args _ ir _ hf hcCur hrPre hFind _ hMemHc hNameHc ih =>
    obtain ⟨u, fcert', hFits, hd, hu, hFu, hCU, hSav, _, hLo, hHi, preEnv, w, ac, exitSt, hMod, hW, hSafe, hRun, _⟩ := ih
    obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨_, b, hb, hsSub⟩ := (reach_to_irReach hrPre.toReach).loc_in_prog
    have hSpPre := reach_stackPtr hrPre.toReach
    obtain ⟨idx, hfc, e0, _, hGet, hEdge, hRV, hd1, hLook, hBlk0, hLoV, hHiV,
        hSpCalInc, hSpCal, _, _, hCont, hSum, hInitLe, _, _, hLe0, hParamsEq, _, _, _, _⟩ :=
      stepSpillStmtWith_call_sound walk? hWalk hLay hProg hSpHi hu hFu hb (callsIn_call (hsSub _
          (List.mem_cons_self ..)))
        hSpPre hLo hHi hMod hStep hFind
    have hEC : (!cert.useAccWalk || !hfc.summary.entryClean || ac) = true := by
      by_cases hC : (!cert.useAccWalk || !hfc.summary.entryClean || ac) = true
      · exact hC
      · have hLblEq : hf.labelPrefix = _ := findHelper?_lbl hFind
        have hF : (!cert.useAccWalk || !hfc.summary.entryClean || ac) = false := Bool.eq_false_iff.mpr hC
        simp [stepSpillStmtWith, stepSpillCallWith, ← hLblEq, hLook, hF] at hStep
    have hDPriv : ∀ a, _ → x.privateRegion a := ReachD.dirty_subset_private hBoxV.2.1 hrPre
    have hDSub : ∀ a, _ → backendPrivate a := fun a h => hBoxV.1 a (hDPriv a h)
    have hCalSafe := envCallerBoxSafe_callee hLay hCert hSpLo hSpHi hBoxV (frame_depth hProg) hd1 hu hCU hSav hMemHc
      hSpPre hLo hHi hWalk hDSub hDPriv hMod hW hSafe hEC hSum hLe0 hParamsEq
    refine hCont _ fun _ _ hCM _ => ?_
    simp only [checkSpillCallSummary, Bool.and_eq_true, List.all_eq_true] at hSum
    have hMinCal : 4096 ≤ (ir.stackPtr + (4096 : UInt64)).toNat := by
      have : 4096 ≤ STACK_MEM_LO.toNat := by decide
      omega
    have hTot : fcTotal hcCur ≤ 4096 := Nat.le_trans ((checkCertFrames_parts hCert).2 _ hMemHc) hMaxF
    have hWInit := calleeInit_written_sound hTot hMinCal (by omega) hSpCalInc hW hSum.1.2
    have hW0 := writtenLe_sound hInitLe hWInit
    have hCaller : u ∈ callersOfNode p (idx + 1) := mem_callersOfNode hFu hEdge
    have hCertCal : hcCur ∈ nodeCerts ec hs p (idx + 1) := by
      simp only [nodeCerts, hGet, List.mem_filter, beq_iff_eq]
      exact ⟨hMemHc, hNameHc⟩
    have hSavCal : SavedAncestors p ec hs x (dCur + 1) (idx + 1)
        ((ir.stackPtr, fcBase fcCur, fcTotal fcCur) :: savedCur) := by
      intro fr hFr
      cases hFr with
      | head =>
        exact ⟨1, u, fcCur, Nat.le_refl 1, Nat.le_add_left 1 dCur,
          ancestorsAtDist_succ_left hCaller 0 (List.mem_cons_self ..), hCU,
          by rw [Nat.add_sub_cancel, hSpPre]⟩
      | tail _ hTail =>
        obtain ⟨dist, anc, ancFc, h1, hLe, hAnc, hAFc, hEq⟩ := hSav fr hTail
        exact ⟨dist + 1, anc, ancFc, Nat.le_add_left 1 dist, Nat.add_le_add_right hLe 1,
          ancestorsAtDist_succ_left hCaller dist hAnc, hAFc,
          by simpa [Nat.succ_sub_succ_eq_sub] using hEq⟩
    have hCalSp0 := initFuncIRState_stackPtr hf (args.toList.map ir.vregs) ir.mem
      (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes
    exact ⟨idx + 1, hfc, by
        show Room _ _ (initFuncIRState _ _ _ _ _ _).mem _
        rw [show (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096) ir.rodataBase
          ir.rodataBytes).mem = ir.mem from bindParallelVals_mem _ _]
        exact hFits.enter (i := idx) rfl hFind, hd1, hRV, hGet, hCertCal, hSavCal, Or.inr ⟨idx, rfl, hGet, hLook⟩,
      by rw [hCalSp0]
         exact hLoV,
      by rw [hCalSp0]
         exact hHiV,
      e0, hBlk0,
      by rw [hCalSp0]
         exact spillEnvModels_dropK hCM,
      fun iv hMem a hALo hAHi => by
        rw [hCalSp0] at hALo hAHi
        exact hW0 iv hMem a hALo hAHi,
      hCalSafe⟩
  | @calleeTagWord _ fcCur dCur savedCur _ tW wW _ args _ ir _ hf hcCur hrPre hFind _ hMemHc hNameHc ih =>
    obtain ⟨u, fcert', hFits, hd, hu, hFu, hCU, hSav, _, hLo, hHi, preEnv, w, ac, exitSt, hMod, hW, hSafe, hRun, _⟩ := ih
    obtain ⟨_, hStepT, _⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨_, _, hStep, _, _⟩ := stepSpillStmtWith_callTagWord_inv hStepT
    obtain ⟨_, b, hb, hsSub⟩ := (reach_to_irReach hrPre.toReach).loc_in_prog
    have hSpPre := reach_stackPtr hrPre.toReach
    obtain ⟨idx, hfc, e0, _, hGet, hEdge, hRV, hd1, hLook, hBlk0, hLoV, hHiV,
        hSpCalInc, hSpCal, _, _, hCont, hSum, hInitLe, _, _, hLe0, hParamsEq, _, _, _, _⟩ :=
      stepSpillStmtWith_call_sound walk? hWalk hLay hProg hSpHi hu hFu hb (callsIn_callTagWord (hsSub _
          (List.mem_cons_self ..)))
        hSpPre hLo hHi hMod hStep hFind
    have hEC : (!cert.useAccWalk || !hfc.summary.entryClean || ac) = true := by
      by_cases hC : (!cert.useAccWalk || !hfc.summary.entryClean || ac) = true
      · exact hC
      · have hLblEq : hf.labelPrefix = _ := findHelper?_lbl hFind
        have hF : (!cert.useAccWalk || !hfc.summary.entryClean || ac) = false := Bool.eq_false_iff.mpr hC
        simp [stepSpillStmtWith, stepSpillCallWith, ← hLblEq, hLook, hF] at hStep
    have hDPriv : ∀ a, _ → x.privateRegion a := ReachD.dirty_subset_private hBoxV.2.1 hrPre
    have hDSub : ∀ a, _ → backendPrivate a := fun a h => hBoxV.1 a (hDPriv a h)
    have hCalSafe := envCallerBoxSafe_callee hLay hCert hSpLo hSpHi hBoxV (frame_depth hProg) hd1 hu hCU hSav hMemHc
      hSpPre hLo hHi hWalk hDSub hDPriv hMod hW hSafe hEC hSum hLe0 hParamsEq
    refine hCont _ fun _ _ hCM _ => ?_
    simp only [checkSpillCallSummary, Bool.and_eq_true, List.all_eq_true] at hSum
    have hMinCal : 4096 ≤ (ir.stackPtr + (4096 : UInt64)).toNat := by
      have : 4096 ≤ STACK_MEM_LO.toNat := by decide
      omega
    have hTot : fcTotal hcCur ≤ 4096 := Nat.le_trans ((checkCertFrames_parts hCert).2 _ hMemHc) hMaxF
    have hWInit := calleeInit_written_sound hTot hMinCal (by omega) hSpCalInc hW hSum.1.2
    have hW0 := writtenLe_sound hInitLe hWInit
    have hCaller : u ∈ callersOfNode p (idx + 1) := mem_callersOfNode hFu hEdge
    have hCertCal : hcCur ∈ nodeCerts ec hs p (idx + 1) := by
      simp only [nodeCerts, hGet, List.mem_filter, beq_iff_eq]
      exact ⟨hMemHc, hNameHc⟩
    have hSavCal : SavedAncestors p ec hs x (dCur + 1) (idx + 1)
        ((ir.stackPtr, fcBase fcCur, fcTotal fcCur) :: savedCur) := by
      intro fr hFr
      cases hFr with
      | head =>
        exact ⟨1, u, fcCur, Nat.le_refl 1, Nat.le_add_left 1 dCur,
          ancestorsAtDist_succ_left hCaller 0 (List.mem_cons_self ..), hCU,
          by rw [Nat.add_sub_cancel, hSpPre]⟩
      | tail _ hTail =>
        obtain ⟨dist, anc, ancFc, h1, hLe, hAnc, hAFc, hEq⟩ := hSav fr hTail
        exact ⟨dist + 1, anc, ancFc, Nat.le_add_left 1 dist, Nat.add_le_add_right hLe 1,
          ancestorsAtDist_succ_left hCaller dist hAnc, hAFc,
          by simpa [Nat.succ_sub_succ_eq_sub] using hEq⟩
    have hCalSp0 := initFuncIRState_stackPtr hf (args.toList.map ir.vregs) ir.mem
      (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes
    exact ⟨idx + 1, hfc, by
        show Room _ _ (initFuncIRState _ _ _ _ _ _).mem _
        rw [show (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096) ir.rodataBase
          ir.rodataBytes).mem = ir.mem from bindParallelVals_mem _ _]
        exact hFits.enter (i := idx) rfl hFind, hd1, hRV, hGet, hCertCal, hSavCal, Or.inr ⟨idx, rfl, hGet, hLook⟩,
      by rw [hCalSp0]
         exact hLoV,
      by rw [hCalSp0]
         exact hHiV,
      e0, hBlk0,
      by rw [hCalSp0]
         exact spillEnvModels_dropK hCM,
      fun iv hMem a hALo hAHi => by
        rw [hCalSp0] at hALo hAHi
        exact hW0 iv hMem a hALo hAHi,
      hCalSafe⟩
  | @resume _ fcCur dCur savedCur DCur dst fnName args _ ir envH hf fuelCur rv mem' _ hrPre hFind _ hCall ih =>
    obtain ⟨u, fcert', hFits, hd, hu, hFu, hCU, hSav, hHas, hLo, hHi, preEnv, w, ac, exitSt, hMod, hW, hSafe, hRun, b', hb', pre, start, hAt, hStart, hPre⟩ := ih
    obtain ⟨postSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨_, b, hb, hsSub⟩ := (reach_to_irReach hrPre.toReach).loc_in_prog
    have hSpPre := reach_stackPtr hrPre.toReach
    obtain ⟨hRetM, hSpRet, hW1, _, _⟩ := call_resume_spill_sound walk? hWalk hLay hCert hSpLo hSpHi hProg hCalAnc
      hd hu hFu hCU hSav hb (callsIn_call (hsSub _ (List.mem_cons_self ..))) hSpPre hLo hHi hMod hW
      (by simpa only [stepSpillStmtWith] using hStep) hFind (by rw [hCall]; rfl)
      (hFits.enter (i := 0) rfl hFind)
    obtain ⟨_, _, _, _, hCalG⟩ := call_ret_env_sound hWalk hLay hSpHi hProg
      (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg fuelCur) hu hFu hb
      (callsIn_call (hsSub _ (List.mem_cons_self ..))) hSpPre hLo hHi (spillEnvModels_dropK hMod)
      (by simpa only [stepSpillStmtWith] using hStep) hFind (by rw [hCall]; rfl)
      (hFits.enter (i := 0) rfl hFind)
    have hFits' := (hFits.back (i := 0) rfl hFind hCalG).1
    obtain ⟨hfc, _, hPostEq⟩ := stepSpillStmtWith_call_env hStep
    have hS1 : EnvCallerBoxSafe savedCur
        (CertifiedAdmissibility.callNextDirty p hs x fcCur dCur savedCur DCur ir envH hf args fuelCur)
        postSt.1 (retState ir dst rv mem') :=
      hPostEq ▸ envCallerBoxSafe_resume hLay hCert hSpHi hBoxV.1 hPrivRegion hd hSpPre hMod hSafe
    exact ⟨u, fcert', ((retState_fields ir dst rv mem').2.2.2).symm ▸ hFits', hd, hu, hFu, hCU, hSav, hHas,
      hSpRet ▸ hLo, hSpRet ▸ hHi, postSt.1, postSt.2.1,
      postSt.2.2, exitSt, hRetM, hW1, hS1, hRest, b', hb', pre ++ [_], start, by simpa using hAt, hStart,
      runSpillStmtsWith_snoc hPre hStep⟩
  | @resumeTagWord _ fcCur dCur savedCur DCur tW wW fnName args _ ir envH hf fuelCur aR bR mem' _ hrPre hFind _
      hCall ih =>
    obtain ⟨u, fcert', hFits, hd, hu, hFu, hCU, hSav, hHas, hLo, hHi, preEnv, w, ac, exitSt, hMod, hW, hSafe, hRun, b', hb', pre, start, hAt, hStart, hPre⟩ := ih
    obtain ⟨postSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨mid0, hfcW, hCallStep, hLookW, rfl⟩ := stepSpillStmtWith_callTagWord_inv hStep
    obtain ⟨_, b, hb, hsSub⟩ := (reach_to_irReach hrPre.toReach).loc_in_prog
    have hSpPre := reach_stackPtr hrPre.toReach
    obtain ⟨hRetM, hSpRet, hW1, _, _⟩ := call_resume_spill_sound walk? hWalk hLay hCert hSpLo hSpHi hProg hCalAnc
      hd hu hFu hCU hSav hb (callsIn_callTagWord (hsSub _ (List.mem_cons_self ..))) hSpPre hLo hHi hMod hW
      (by simpa only [stepSpillStmtWith] using hCallStep) hFind (by rw [hCall]; rfl)
      (hFits.enter (i := 0) rfl hFind)
    obtain ⟨_, _, _, hWd, hCalG⟩ := call_ret_env_sound hWalk hLay hSpHi hProg
      (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg fuelCur) hu hFu hb
      (callsIn_callTagWord (hsSub _ (List.mem_cons_self ..))) hSpPre hLo hHi (spillEnvModels_dropK hMod)
      (by simpa only [stepSpillStmtWith] using hCallStep) hFind (by rw [hCall]; rfl)
      (hFits.enter (i := 0) rfl hFind)
    have hFits' := (hFits.back (i := 0) rfl hFind hCalG).1
    have hWM := hWd hfcW hLookW
    rw [hCall] at hWM
    have hAfter := (tagWord_after (args := args) (t := tW) (w := wW) hWalk hLookW hRetM hWM).1
    obtain ⟨hfc, _, hPostEq⟩ := stepSpillStmtWith_call_env
      (show stepSpillStmtWith acc cert u _ _ _ _ (.call (some tW) fnName args) = some mid0 from hCallStep)
    have hS0 : EnvCallerBoxSafe savedCur
        (CertifiedAdmissibility.callNextDirty p hs x fcCur dCur savedCur DCur ir envH hf args fuelCur)
        mid0.1 (retState ir (some tW) aR mem') :=
      hPostEq ▸ envCallerBoxSafe_resume hLay hCert hSpHi hBoxV.1 hPrivRegion hd hSpPre hMod hSafe
    have hS1 := envCallerBoxSafe_setWord (w := wW) (b := bR) hS0
      (callSiteWordVal_not_box cert.useAccWalk hfcW.summary.calleeRetWord 4096)
    exact ⟨u, fcert', hFits', hd, hu, hFu, hCU, hSav, hHas, hSpRet ▸ hLo, hSpRet ▸ hHi, _, mid0.2.1,
      mid0.2.2, exitSt, hAfter, hW1, hS1, hRest, b', hb', pre ++ [_], start, by simpa using hAt, hStart,
      runSpillStmtsWith_snoc hPre hStep⟩
  | @jump _ _ dCur savedCur DCur _ irPre _ b D1 ir1 _ _ args tb hrPre hb hSteps ht hTgt hSz ih =>
    obtain ⟨u, fcert', hRoom, hd, hu, hFu, hCU, hSav, hHas, hLo, hHi, bEnv, hBlkEnv, hMod, hW, hSafe⟩ := ih
    obtain ⟨hFits, hNeed⟩ := hRoom.block facts (node_of_has hFu hHas) hb
    have hFuncChk := checkSpillProgWith_at hProg hd hu hFu hHas
    obtain ⟨_, exitSt, hRun, hTermChk, _⟩ := checkSpillBlockWith_at hFuncChk hb hBlkEnv
    have hSpPre := reach_stackPtr hrPre.toReach
    have ⟨hExitM, hExitW, hExitCW, hExitCND, hExitSafe,
      hExitCWd⟩ := stmtStepsD_spill_step_with walk? hWalk hLay hCert hSpLo
      hSpHi hProg hCalAnc hBoxV hPrivRegion hd hu hFu hCU hSav (List.mem_of_find?_eq_some hb) (fun _ h => h)
      (fun hSp => by rw [hSp, mul_4096_u64, UInt64.toNat_add, UInt64.toNat_ofNat',
                       Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                     have hB := nodeSpBounds_mem (initStackSp := x.initStackSp.toNat) (depthsOfNode_mem hd hu)
                     omega)
      hSpPre hRun hMod hW hSafe hSteps hFits
    obtain ⟨fuelB, hEvalB⟩ := hSteps.toEval
    have hBody := (evalIRProgStmts_spill_step_with hWalk hLay hSpHi hProg
      (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg fuelB) hu hFu
      (List.mem_of_find?_eq_some hb) (fun _ h => h)
      (show _ ≤ (irPre.stackPtr.toNat : Int) by
        rw [hSpPre, mul_4096_u64, UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hB := nodeSpBounds_mem (initStackSp := x.initStackSp.toNat) (depthsOfNode_mem hd hu)
        omega)
      (show (irPre.stackPtr.toNat : Int) ≤ _ by
        rw [hSpPre, mul_4096_u64, UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hB := nodeSpBounds_mem (initStackSp := x.initStackSp.toNat) (depthsOfNode_mem hd hu)
        omega)
      hSpPre hRun (spillEnvModels_dropK hMod) hEvalB hFits).2.2.2.2
    obtain ⟨tgtEnv, hTgtEnv, hTgtM, hTgtW⟩ := checkSpillTerm_jump (!fcert'.summary.fixesWalkIdx) none
      hWalk hTermChk hExitM hExitW hExitCW hExitCND hExitCWd ht hTgt
    have hSavBP : ∀ fr ∈ savedCur, ∀ a, inFrameSpill fr.1 fr.2.1 fr.2.2 a → backendPrivate a := by
      intro fr hFr a hIn
      obtain ⟨dist, _, ancFc, _, hLe, _, hAFc, hEq⟩ := hSav fr hFr
      subst hEq
      dsimp only at hIn ⊢
      have hAFcB := nodeCerts_tot hCert hAFc
      have hATot : fcTotal ancFc ≤ 4096 := Nat.le_trans hAFcB hMaxF
      have hFrN := sp_4096_toNat (sp := x.initStackSp) (d := dCur - dist) (by omega)
      exact inFrameSpill_subset_backendPrivate (by omega) (by omega) hATot hIn
    have hD1BP : ∀ a, D1 a → backendPrivate a := fun a h =>
      hBoxV.1 a (ReachD.dirty_subset_private hBoxV.2.1 (.jump hrPre hb hSteps ht hTgt hSz) a h)
    have hTgtSafe := checkSpillTerm_jump_callerBox hWalk hSavBP hD1BP hTermChk hExitM hExitCND hExitCWd
      (lastCallCondWord_not_box _ _) hExitSafe ht hTgt
      hTgtEnv
    have hSpB : (LowerProofs.bindBlockParams tb.params args ir1).stackPtr = ir1.stackPtr :=
      bindParallelVals_stackPtr ..
    have hSpJ : (LowerProofs.bindBlockParams tb.params args ir1).stackPtr = irPre.stackPtr :=
      hSpB.trans hSteps.stackPtr_eq
    exact ⟨u, fcert', (by
        show Room _ _ (LowerProofs.bindBlockParams tb.params args ir1).mem _
        simp only [LowerProofs.bindBlockParams, bindParallelVals_mem]
        exact (hRoom.jump hBody hNeed (AllocBound.jump_target ht)).1), hd, hu, hFu, hCU, hSav, hHas, hSpJ ▸ hLo, hSpJ ▸ hHi, tgtEnv, hTgtEnv,
      hSpB ▸ spillEnvModels_dropK hTgtM, hTgtW, hTgtSafe⟩
private theorem spillAccessOk_disjoint {sp spHi frameLo : Int} {p : SpillVal} {w : UInt64} {n : Nat}
    {S : Ptr → Prop} (hHi : sp ≤ spHi) (hFrame : frameLo ≤ 0x300000000)
    (hS : ∀ a, S a → STACK_MEM_LO.toNat ≤ a.toNat ∧ (a.toNat : Int) < frameLo)
    (hMod : p.Models sp frameLo w) (hOk : spillAccessOk spHi p n = true) : ∀ k < n, ¬ S (w + UInt64.ofNat k) := by
  obtain ⟨hWr, hNW⟩ := Bool.and_eq_true _ _ |>.mp hOk
  have hDisj := spillWritable_disjoint_spills sp frameLo p w n hFrame hMod hWr
  by_cases hNF : ∃ f r, p = .noFrame f r
  · obtain ⟨f, r, rfl⟩ := hNF
    intro k hk hIn
    simp only [spillWritable, spillAddr, inputFloor, Bool.and_eq_true, decide_eq_true_eq] at hWr
    have hf : (8589930496 : Int) ≤ f := of_decide_eq_true hWr.1
    have hA : (w + UInt64.ofNat k).toNat = (w.toNat + k) % 2 ^ 64 := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod]
    have hM := hMod k (show k < r by omega)
    rw [← hA] at hM
    have ⟨hLo, hUp⟩ := hS _ hIn
    change 0x200000000 ≤ (w + UInt64.ofNat k).toNat at hLo
    omega
  have hNoWrap : w.toNat + n ≤ 2 ^ 64 := by
    simp only [SpillVal.Models, spillWritable] at hMod hWr
    cases hv : spillAddr p
    case noFrame f r =>
      refine absurd ⟨f, r, ?_⟩ hNF
      cases p <;> simp_all [spillAddr]
    all_goals rw [hv] at hMod hWr hNW
    all_goals simp only [spillInput, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hWr hNW
    all_goals have _ := w.toNat_lt
    all_goals omega
  intro k hk hIn
  have hAdd : (w + UInt64.ofNat k).toNat = w.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have ⟨hLo, _⟩ := hS _ hIn
  have _ := hDisj k hk
  change 0x200000000 ≤ (w + UInt64.ofNat k).toNat at hLo
  omega
/-- The `RuntimeAdmissibility.access` obligation over `ReachD`. -/
abbrev AccessSafe (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  ∀ f fc d saved D s ss ir env, ReachD p ec hs x f fc d saved D (.stmts (s :: ss)) ir env →
    stmtAccessSafe (cellOf p) (ActiveAndSaved fc ir.stackPtr saved) D ir s
private theorem reach_activeAndSaved_private {p ec hs x f fc d saved loc ir env}
    (hFSub : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
      ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a)
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    ∀ a, ActiveAndSaved fc ir.stackPtr saved a → x.privateRegion a := by
  intro a ha
  refine ha.elim (hFSub _ _ _ _ _ _ _ hr a) fun ⟨fr, hm, hs'⟩ => ?_
  suffices ∀ {f' fc' d' saved' loc' ir' env'}, Reach p ec hs x f' fc' d' saved' loc' ir' env' →
      ∀ fr' ∈ saved', ∀ a', inFrameSpill fr'.1 fr'.2.1 fr'.2.2 a' → x.privateRegion a' from
    this hr fr hm a hs'
  intro f' fc' d' saved' loc' ir' env' hR
  induction hR with
  | entry => intro _ hMem
             cases hMem
  | callee hr' _ _ _ _ ihR | calleeTagWord hr' _ _ _ _ ihR =>
    intro fr' hMem' a' hS'
    rcases List.mem_cons.mp hMem' with rfl | hT'
    · exact hFSub _ _ _ _ _ _ _ hr' a' hS'
    · exact ihR fr' hT' a' hS'
  | body _ _ ihR | plain _ _ ihR | syscall _ _ ihR | resume _ _ _ _ ihR | resumeTagWord _ _ _ _ ihR
  | jump _ _ _ _ _ _ ihR => exact ihR
/-- Universal static discharge of `RuntimeAdmissibility.access` from `checkSpillProg`. -/
theorem reach_stmtMemDisjointFromSpills {fcert scert p ec hs x}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProg scert p x.initStackSp.toNat fcert.maxDepth = true)
    (hPriv : ∀ a, x.privateRegion a → backendPrivate a ∧ (a.toNat : Int) < scert.frameLo)
    (hFSub : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
      ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata))
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (hNoWalk : scert.useAccWalk = false := by decide) : AccessSafe p ec hs x := by
  intro f fc d saved D s ss ir env hr
  have hFrame : scert.frameLo ≤ 0x300000000 := (checkSpillProgWith_parts hProg).1
  have hBoxV : BoxOpsValid { acc := fun _ lo hi sa e w s =>
      match s with
      | .call _ _ _ | .callTagWord _ _ _ _ => w.isEmpty
      | _ => checkSpillAccess lo hi scert.frameLo sa e s 0 }
      fcert ec hs p x :=
    ⟨fun a ha => (hPriv a ha).1, hFSub, fun _ _ h => nomatch h⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hLo, hHi, preEnv, _, _, _, hMod, _, _, hRun, _⟩ :=
    reach_spill_models_with none hNoWalk.symm hLay hCert hSpLo hSpHi hProg
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hAcc iv hIv => by
        dsimp only at hAcc
        simp only [List.isEmpty_iff] at hAcc
        rw [hAcc] at hIv
        cases hIv) hBoxV (fun a ha => .inl (hPriv a ha).2) hInit hZero hr
  obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
  have hDPriv : ∀ a, D a → x.privateRegion a := ReachD.dirty_subset_private hFSub hr
  have hActPriv := reach_activeAndSaved_private hFSub hr.toReach
  have hSz : ∀ sz : MemSize, rodataStride sz = memSizeNat sz := fun | .b1 | .b2 | .b4 | .b8 => rfl
  have handleAccess : ∀ (P : Ptr → Prop), (∀ a, P a → x.privateRegion a) →
      ∀ (pVal : SpillVal) (w : UInt64) (sz : MemSize),
        pVal.Models (ir.stackPtr.toNat : Int) scert.frameLo w →
        spillAccessOk _ pVal (rodataStride sz) = true →
        ∀ k < memSizeNat sz, ¬ P (w + UInt64.ofNat k) :=
    fun P hP pVal w sz hPMod hOk k hk =>
      spillAccessOk_disjoint hHi hFrame (fun a ha => ⟨(hPriv a (hP a ha)).1.1,
        (hPriv a (hP a ha)).2⟩) hPMod hOk k (hSz sz ▸ hk)
  refine stmtAccessSafe_of_keeps hLo hHi hMod (fun al => stepSpillStmtWith_keeps hStep
    ((checkSpillProgWith_floor hProg).trans al)) ?spills ?rodata
  case rodata =>
    intro sz d idx o n e
    subst e
    have hRo := (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1
    simp only [checkSpillAccess, decide_eq_true_eq] at hRo
    have hStr : 0 < rodataStride sz := by cases sz <;> decide
    have := Nat.le_mul_of_pos_left (rodataStride sz) hRo.1
    omega
  cases s with
  | alloc _ _ =>
    refine alloc_apart hProg hStep fun lo eq a hD => ?_
    have := (checkSpillProgWith_floorAt hProg eq).2.1
    have := (hPriv a (hDPriv a hD)).2
    omega
  | load sz _ b o =>
    exact handleAccess D hDPriv _ _ sz (spillShiftAddrRange_sound _ _ _ _ _ _ o hLo hHi (hMod.2 b))
      (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1
  | store sz b o _ | storeImm sz b o _ =>
    exact handleAccess _ hActPriv _ _ sz (spillShiftAddrRange_sound _ _ _ _ _ _ o hLo hHi (hMod.2 b))
      (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1
  | loadStack sz _ o =>
    exact handleAccess D hDPriv _ _ sz (spillFrameSlotRange_sound _ _ _ _ f.stackAllocBytes o ir hLo hHi hMod.1)
      (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1
  | storeStack sz o _ | storeStackImm sz o _ =>
    exact handleAccess _ hActPriv _ _ sz (spillFrameSlotRange_sound _ _ _ _ f.stackAllocBytes o ir hLo hHi hMod.1)
      (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1
  | rodataLoad sz _ _ roOff n =>
    have hRo := (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1
    simp only [checkSpillAccess, decide_eq_true_eq] at hRo
    have hSt : 0 < rodataStride sz := by
      cases sz
      all_goals decide
    have hMul : 0 < n * rodataStride sz := Nat.mul_pos hRo.1 hSt
    omega
  | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _
  | neg64 _ _ | cmp _ _ _ _ | stackAddr _ _ | syscall _ _ _ | call _ _ _
  | callTagWord _ _ _ _ => trivial
/-- Multi-frame discharge combining `RuntimeFrameSafety` + `SpillReachability`: excludes all active
    caller and callee `inFrameSpill` slots simultaneously under `frameLo = STACK_MEM_HI` (`0x300000000`). -/
theorem reach_access_disjoint_all_frames {fcert scert p ec hs} {x : Input}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProg scert p x.initStackSp.toNat fcert.maxDepth = true)
    (hFrameHi : scert.frameLo = 0x300000000) (hPrivEq : x.privateRegion = backendPrivate)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata))
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (hNoWalk : scert.useAccWalk = false := by decide) :
    AccessSafe p ec hs x ∧ FrameSafe p ec hs x :=
  ⟨reach_stmtMemDisjointFromSpills hLay hCert hSpLo hSpHi hProg
    (fun _ h => by rw [hPrivEq] at h
                   exact ⟨h, hFrameHi ▸ Int.ofNat_lt.mpr (Nat.lt_trans h.2 (by decide))⟩)
    (fun _ _ _ _ _ _ _ hr =>
      let ⟨_, _, _, hB, _⟩ := reach_frame_disjoint hLay hCert hSpLo hSpHi hr
      fun a ha => hPrivEq.symm ▸ hB a ha) hInit hZero hNoWalk,
   fun _ _ _ _ _ _ _ hr =>
     let hMaxD := (checkFrameLayout_max hLay).1
     let hd := reach_depth_bound hLay hr
     let ⟨hNW, hLo, hHi, hBP, hD⟩ := reach_frame_disjoint hLay hCert hSpLo hSpHi hr
     ⟨reach_stackPtr hr, Nat.lt_of_le_of_lt hd hMaxD, hNW, hLo, hHi,
      fun a ha => hPrivEq.symm ▸ hBP a ha, hD⟩⟩
/-! ### 3b. Per-Frame `frameSpillPrivate` & `.rodataLoad` Preservation -/
/-- Syscall rodata-preservation contract scoped to reachable syscall invocations in `(p, x)`. -/
def SyscallPreservesRodata (p : Program) (x : Input) : Prop :=
  ∀ f dst sym args ss ir env rv mem' env',
    IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env →
    CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
    RodataMirror ir.mem x.rodataBase p.rodata → RodataMirror mem' x.rodataBase p.rodata
/-- Computable check that `p` contains no `.syscall` statements. -/
def hasNoSyscalls (p : Program) : Bool :=
  (p.entry :: p.helpers.toList).all fun f =>
    f.blocks.toList.all fun b =>
      b.stmts.toList.all fun s => match s with | .syscall .. => false | _ => true
/-- One syntactic exclusion discharges both host and rodata obligations. -/
theorem noSyscalls_unreachable {p : Program} {x : Input} {f dst sym args ss ir env}
    (h : hasNoSyscalls p = true) (hr : IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env) : False := by
  obtain ⟨hfMem, b, hbMem, hSub⟩ := hr.loc_in_prog
  simp only [hasNoSyscalls, List.all_eq_true] at h
  exact Bool.noConfusion (h f hfMem b hbMem (.syscall dst sym args) (hSub _ (List.mem_cons_self ..)))
theorem noSyscalls_preservesRodata {p : Program} {x : Input} (h : hasNoSyscalls p = true) :
    SyscallPreservesRodata p x :=
  fun _ _ _ _ _ _ _ _ _ _ hr => (noSyscalls_unreachable h hr).elim
/-- Writing a byte list disjointly above `STACK_MEM_LO` preserves `RodataMirror` below `STACK_MEM_LO`. -/
theorem rodataMirror_writeBytes_above_stack (s : SvmState) (ptr base : UInt64) (bs : List UInt8)
    (ro : ByteArray) (hMir : RodataMirror s.mem base ro)
    (hRo : base.toNat + ro.size ≤ STACK_MEM_LO.toNat) (hp : STACK_MEM_LO.toNat ≤ ptr.toNat)
    (hpW : ptr.toNat + bs.length ≤ 2 ^ 64) :
    RodataMirror (s.writeBytes ptr bs).mem base ro := by
  intro k hk
  have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
  have hAddK : (base + UInt64.ofNat k).toNat = base.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (show base.toNat + k < 2 ^ 64 by omega)
  rw [SvmState.writeBytes_mem_outside s ptr bs (base + UInt64.ofNat k) hpW (Or.inl (by omega))]
  exact hMir k hk
private theorem rodataMirror_writeU64_above_stack (s : SvmState) (ptr base v : UInt64)
    (ro : ByteArray) (hMir : RodataMirror s.mem base ro)
    (hRo : base.toNat + ro.size ≤ STACK_MEM_LO.toNat) (hp : STACK_MEM_LO.toNat ≤ ptr.toNat)
    (hpW : ptr.toNat + 8 < 2 ^ 64) :
    RodataMirror (s.writeU64 ptr v).mem base ro := by
  intro k hk
  have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
  have hAddK : (base + UInt64.ofNat k).toNat = base.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (show base.toNat + k < 2 ^ 64 by omega)
  have hP8 : ptr ≤ 0xFFFFFFFFFFFFFFF7 := UInt64.le_iff_toNat_le.mpr (by
    have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
    omega)
  rw [SvmState.mem_writeU64_outside s ptr (base + UInt64.ofNat k) v hP8
    (Or.inl (UInt64.lt_iff_toNat_lt.mpr (by omega)))]
  exact hMir k hk
/-- `sol_get_clock_sysvar` with either null or stack output pointer preserves `RodataMirror`
    below `STACK_MEM_LO`. -/
theorem rodataMirror_clock_above_stack {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {mem mem' : UInt64 → UInt8} {env env' : Host} {rv base : UInt64} {ro : ByteArray}
    (hCall : CompileProofs.solanaSyscallSem.call "sol_get_clock_sysvar" a mem env = some (rv, mem', env'))
    (hRo : base.toNat + ro.size ≤ STACK_MEM_LO.toNat)
    (hPtr : a.1 = 0 ∨ STACK_MEM_LO.toNat ≤ a.1.toNat)
    (hMir : RodataMirror mem base ro) : RodataMirror mem' base ro := by
  by_cases h0 : a.1 = 0
  · simp only [CompileProofs.solanaSyscallSem, sysGetClock, h0, beq_self_eq_true, ↓reduceIte] at hCall
    cases hCall
    exact hMir
  · have hLo : STACK_MEM_LO.toNat ≤ a.1.toNat := hPtr.elim (fun h => absurd h h0) id
    by_cases hBad : a.1.toNat ≥ ACC_MEM_LO.toNat ∨ a.1.toNat % 8 ≠ 0
    · simp only [CompileProofs.solanaSyscallSem, sysGetClock_abort a.1 _ hBad] at hCall
      cases hCall
    · have hLt : a.1.toNat < ACC_MEM_LO.toNat := Nat.lt_of_not_ge fun h => hBad (Or.inl h)
      have hMod : a.1.toNat % 8 = 0 := Classical.byContradiction fun h => hBad (Or.inr h)
      simp only [CompileProofs.solanaSyscallSem, sysGetClock, beq_false_of_ne h0,
        decide_eq_false (Nat.not_le.mpr hLt), hMod, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hCall
      cases hCall
      have hAccEq : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
      have hAdd : ∀ off : Nat, off + 8 ≤ 40 →
          STACK_MEM_LO.toNat ≤ (a.1 + UInt64.ofNat off).toNat ∧
          (a.1 + UInt64.ofNat off).toNat + 8 < 2 ^ 64 := fun off hOff => by
        have hEq : (a.1 + UInt64.ofNat off).toNat = a.1.toNat + off := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)]
          exact Nat.mod_eq_of_lt (show a.1.toNat + off < 2 ^ 64 by omega)
        omega
      have h0W := rodataMirror_writeU64_above_stack (SvmState.ofMemMeta mem env) a.1 base env.slot ro hMir
        hRo hLo (by omega)
      have h8W := rodataMirror_writeU64_above_stack _ (a.1 + 8) base env.epochStartTimestamp ro h0W
        hRo (hAdd 8 (by decide)).1 (hAdd 8 (by decide)).2
      have h16W := rodataMirror_writeU64_above_stack _ (a.1 + 16) base env.epoch ro h8W
        hRo (hAdd 16 (by decide)).1 (hAdd 16 (by decide)).2
      have h24W := rodataMirror_writeU64_above_stack _ (a.1 + 24) base env.leaderScheduleEpoch ro h16W
        hRo (hAdd 24 (by decide)).1 (hAdd 24 (by decide)).2
      exact rodataMirror_writeU64_above_stack _ (a.1 + 32) base env.unixTimestamp ro h24W
        hRo (hAdd 32 (by decide)).1 (hAdd 32 (by decide)).2
/-- Every byte in `frameSpillPrivate` lies inside `backendPrivate` (`[STACK_MEM_LO, STACK_MEM_HI)`). -/
theorem frameSpillPrivate_subset_backendPrivate {p fcert ec hs initStackSp a}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ initStackSp.toNat)
    (hSpHi : initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hIn : frameSpillPrivate p fcert ec hs initStackSp a) : backendPrivate a := by
  obtain ⟨d, hc, u, ⟨hd, _, hMem⟩, hSpill⟩ := hIn
  have hTot := nodeCerts_tot hCert hMem
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpNat := sp_4096_toNat (sp := initStackSp) (d := d) (by omega)
  exact inFrameSpill_subset_backendPrivate (by omega) (by omega) (by omega) hSpill
/-- Account-memory addresses (`≥ ACC_MEM_LO`) are always outside `frameSpillPrivate`. -/
theorem frameSpillPrivate_account_visible {p fcert ec hs initStackSp a}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ initStackSp.toNat)
    (hSpHi : initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hAcc : ACC_MEM_LO.toNat ≤ a.toNat) : ¬ frameSpillPrivate p fcert ec hs initStackSp a :=
  fun h => backendPrivate_account_visible a hAcc
    (frameSpillPrivate_subset_backendPrivate hMaxF hCert hSpLo hSpHi h)
private theorem reach_reachableFrame {fcert p ec hs x f fc d saved loc ir env}
    (hLay : checkFrameLayout fcert p = true) (hr : Reach p ec hs x f fc d saved loc ir env) :
    ∃ u, reachableFrame p fcert ec hs d fc u ∧ funcOfNode p u = some f := by
  induction hr with
  | entry => exact ⟨0, ⟨Nat.zero_le _, List.mem_cons_self .., List.mem_cons_self ..⟩, rfl⟩
  | body _ _ ih | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih | resumeTagWord _ _ _ _ ih
  | jump _ _ _ _ _ _ ih => exact ih
  | @callee _ _ _ _ _ _ _ _ _ _ hf hc hrPre hFind _ hMemHc hNameHc ih =>
    obtain ⟨u, ⟨_, hu, _⟩, hFu⟩ := ih
    obtain ⟨_, b, hb, hsSub⟩ := (reach_to_irReach hrPre).loc_in_prog
    obtain ⟨hd1, idx, hIdx, hGet, hLblEq, hEdge, hRV⟩ :=
      call_edge_depth_le hLay hu hFu hb (callsIn_call (hsSub _ (List.mem_cons_self ..))) hFind
    have hMemNode : hc ∈ nodeCerts ec hs p (idx + 1) := by
      simp only [nodeCerts, hGet, List.mem_filter, beq_iff_eq]
      exact ⟨hMemHc, hNameHc⟩
    exact ⟨idx + 1, ⟨hd1, hRV, hMemNode⟩, hGet⟩
  | @calleeTagWord _ _ _ _ _ _ _ _ _ _ _ hf hc hrPre hFind _ hMemHc hNameHc ih =>
    obtain ⟨u, ⟨_, hu, _⟩, hFu⟩ := ih
    obtain ⟨_, b, hb, hsSub⟩ := (reach_to_irReach hrPre).loc_in_prog
    obtain ⟨hd1, idx, hIdx, hGet, hLblEq, hEdge, hRV⟩ :=
      call_edge_depth_le hLay hu hFu hb (callsIn_callTagWord (hsSub _ (List.mem_cons_self ..))) hFind
    have hMemNode : hc ∈ nodeCerts ec hs p (idx + 1) := by
      simp only [nodeCerts, hGet, List.mem_filter, beq_iff_eq]
      exact ⟨hMemHc, hNameHc⟩
    exact ⟨idx + 1, ⟨hd1, hRV, hMemNode⟩, hGet⟩
private theorem reach_inFrameSpill_mem_private {fcert p ec hs x f fc d saved loc ir env}
    (hLay : checkFrameLayout fcert p = true) (hr : Reach p ec hs x f fc d saved loc ir env) :
    ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      frameSpillPrivate p fcert ec hs x.initStackSp a := fun a ha => by
  obtain ⟨u, hRF, _⟩ := reach_reachableFrame hLay hr
  exact ⟨d, fc, u, hRF, reach_stackPtr hr ▸ ha⟩
private theorem valModelsOpt_nonWalkOff_to_models {walk? : Option SpillWalkSpec} {k : Nat}
    {sp frameLo : Int} {p : SpillVal} {w : UInt64} {n : Nat}
    (hn : 0 < n) (hNot : ∀ kind off, spillAddr p ≠ .accWalkOff kind off)
    (hWr : spillWritable p n = true) (hMod : ValModelsOpt walk? k sp frameLo p w) :
    p.Models sp frameLo w := by
  cases walk? with
  | none => exact hMod
  | some ws =>
    cases p
    all_goals simp_all [ValModelsOpt, SpillVal.ModelsWalk, spillWritable, spillAddr]
private theorem with_envModels_reg_val {sp frameLo : Int} {env : SpillEnv} {ir : IRState}
    {walk? : Option SpillWalkSpec} {accClean : Bool} {k? : Option Nat}
    (hMod : SpillEnvModels sp frameLo env ir walk? accClean k?) (r : VReg)
    {P : Prop} (hK : ∀ k, ValModelsOpt walk? k sp frameLo (env.get r) (ir.vregs r) → P) : P := by
  cases walk? with
  | none => exact hK 0 (hMod.2 r)
  | some ws =>
    obtain ⟨_, _, k, _, _, hRegs⟩ := hMod.2
    exact hK k (hRegs r)
private theorem shiftAddrRange_sound_opt {sp spLo spHi frameLo : Int} {p : SpillVal} {w : UInt64}
    {off : Int16} {walk? : Option SpillWalkSpec} {k : Nat}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hMod : ValModelsOpt walk? k sp frameLo p w) :
    ValModelsOpt walk? k sp frameLo (spillShiftAddrRange spLo spHi p off) (w + signExt16 off) := by
  cases walk? with
  | none => exact spillShiftAddrRange_sound sp spLo spHi frameLo p w off hLo hHi hMod
  | some ws => exact spillShiftAddrRange_sound_walk ws k sp spLo spHi frameLo p w off hLo hHi hMod
private theorem frameSlotRange_sound_opt {sp spLo spHi frameLo : Int} {sa : Nat} {off : Int16}
    {ir : IRState} {walk? : Option SpillWalkSpec} {k : Nat}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp) :
    ValModelsOpt walk? k sp frameLo (spillFrameSlotRange spLo spHi frameLo sa off)
      (ir.stackPtr + signExt16 off) := by
  have hM := spillFrameSlotRange_sound sp spLo spHi frameLo sa off ir hLo hHi hSp
  cases walk? with
  | none => exact hM
  | some ws =>
    apply modelsWalk_of_models _ hM
    dsimp only [spillFrameSlotRange]
    split
    all_goals rfl
private theorem spillAccessOkFrameRel_nonWalkOff {spLo spHi : Int}
    {ancSpills allSpills written : List (Int × Int)} {isWrite : Bool} {p : SpillVal} {n : Nat}
    (hNotW : ∀ kind off, spillAddr p ≠ .accWalkOff kind off)
    (hNotB : ∀ clean bytes ba, spillAddr p ≠ .callerBox clean bytes ba) :
    spillAccessOkFrameRel spLo spHi ancSpills allSpills written isWrite p n =
      spillAccessOkNonWalk spLo spHi ancSpills allSpills written isWrite p n := by
  unfold spillAccessOkFrameRel
  cases hv : spillAddr p
  all_goals first | exact absurd hv (hNotW _ _) | exact absurd hv (hNotB _ _ _) | rfl
private theorem spillAccessOkFrameRel_bounds {spLo spHi sp frameLo : Int}
    {ancSpills allSpills written : List (Int × Int)} {isWrite : Bool} {p : SpillVal} {w : UInt64} {n : Nat}
    {walk? : Option SpillWalkSpec} {k : Nat}
    (hn : 0 < n) (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hMod : ValModelsOpt walk? k sp frameLo p w)
    (hOk : spillAccessOkFrameRel spLo spHi ancSpills allSpills written isWrite p n = true) :
    ∀ j < n, (isWrite = true → STACK_MEM_LO.toNat ≤ (w + UInt64.ofNat j).toNat) ∧
      (¬ (STACK_MEM_LO.toNat ≤ (w + UInt64.ofNat j).toNat ∧ (w + UInt64.ofNat j).toNat < STACK_MEM_HI.toNat) ∨
        (∃ clean bytes ba, p = .callerBox clean bytes ba ∧ n ≤ bytes ∧ (isWrite = true ∨ clean = true) ∧
          (((w + UInt64.ofNat j).toNat : Int) < sp - 4096 ∨ framesEnd ≤ ((w + UInt64.ofNat j).toNat : Int))) ∨
        ∃ bl bh l h : Int, spillAddr p = .stackPtr bl bh l h ∧
          sp + l ≤ ((w + UInt64.ofNat j).toNat : Int) ∧
          ((w + UInt64.ofNat j).toNat : Int) < sp + (h + (n : Int)) ∧
          (∀ iv ∈ ancSpills, h + (n : Int) ≤ iv.1 ∨ iv.2 ≤ l) ∧
          (isWrite = true ∨ ivCoveredBy (l, h + (n : Int)) written = true ∨
            ∀ iv ∈ allSpills, h + (n : Int) ≤ iv.1 ∨ iv.2 ≤ l)) := by
  by_cases hNF : ∃ f r, p = .noFrame f r
  · obtain ⟨f, r, rfl⟩ := hNF
    have hNotW : ∀ kind off, spillAddr (.noFrame f r) ≠ .accWalkOff kind off := fun _ _ h => SpillVal.noConfusion h
    have hNotB : ∀ clean bytes ba, spillAddr (.noFrame f r) ≠ .callerBox clean bytes ba :=
      fun _ _ _ h => SpillVal.noConfusion h
    rw [spillAccessOkFrameRel_nonWalkOff hNotW hNotB] at hOk
    have hWr : spillWritable (.noFrame f r) n = true := (Bool.and_eq_true _ _ |>.mp hOk).1
    have hRead : isWrite = false := by
      have := (Bool.and_eq_true _ _ |>.mp hOk).2
      simpa [spillAddr] using this
    have hM := valModelsOpt_nonWalkOff_to_models hn hNotW hWr hMod
    simp only [spillWritable, spillAddr, inputFloor, Bool.and_eq_true, decide_eq_true_eq] at hWr
    have hf : (8589930496 : Int) ≤ f := of_decide_eq_true hWr.1
    intro j hj
    refine ⟨fun h => Bool.noConfusion (hRead.symm.trans h), Or.inl ?_⟩
    have hA : (w + UInt64.ofNat j).toNat = (w.toNat + j) % 2 ^ 64 := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod]
    have hB := hM j (show j < r by omega)
    rw [← hA] at hB
    have _ : STACK_MEM_LO.toNat = 0x200000000 := rfl
    have _ : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
    omega
  by_cases hWO : ∃ kind off, spillAddr p = .accWalkOff kind off
  · obtain ⟨kind, off, hv⟩ := hWO
    have hP : p = .accWalkOff kind off := by
      cases p
      all_goals simp_all [spillAddr]
    subst hP
    simp only [spillAccessOkFrameRel, spillAddr, decide_eq_true_eq] at hOk
    have hBd : w.toNat + n < 2 ^ 64 ∧ 0x400000000 ≤ w.toNat := by
      cases walk? with
      | none =>
        cases kind with
        | accRead rem =>
          simp only [ValModelsOpt, SpillVal.Models, spillAddr] at hMod
          simp only [WalkKind.maxOff] at hOk
          omega
        | _ => simp only [ValModelsOpt, SpillVal.Models, spillAddr] at hMod
      | some ws =>
        dsimp only [ValModelsOpt] at hMod
        exact accWalkOff_bounds hn hMod hOk.2
    intro j hj
    have hAdd : (w + UInt64.ofNat j).toNat = w.toNat + j := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have _ : STACK_MEM_LO.toNat = 0x200000000 := rfl
    have _ : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
    exact ⟨fun _ => by omega, Or.inl (by omega)⟩
  · by_cases hCB : ∃ clean bytes ba, spillAddr p = .callerBox clean bytes ba
    · obtain ⟨clean, bytes, ba, hv⟩ := hCB
      have hP : p = .callerBox clean bytes ba := by
        cases p
        all_goals simp_all [spillAddr]
      subst hP
      simp only [spillAccessOkFrameRel, spillAddr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hOk
      have hM : (SpillVal.callerBox clean bytes ba).Models sp frameLo w := callerBox_models_of_opt hMod
      simp only [SpillVal.Models, spillAddr] at hM
      intro j hj
      have hAdd : (w + UInt64.ofNat j).toNat = w.toNat + j := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      have _ : STACK_MEM_LO.toNat = 0x200000000 := rfl
      have _ : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
      refine ⟨by omega, ?_⟩
      rcases hM.2.2.1 with hBelow | hAbove | hRegion
      · exact Or.inr (Or.inl ⟨clean, bytes, ba, rfl, hOk.1.2, hOk.2, Or.inl (by omega)⟩)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨clean, bytes, ba, rfl, hOk.1.2, hOk.2, Or.inr (by omega)⟩)
    · have hNotW : ∀ kind off, spillAddr p ≠ .accWalkOff kind off := fun kind off hEq => hWO ⟨kind, off, hEq⟩
      have hNotB : ∀ clean bytes ba, spillAddr p ≠ .callerBox clean bytes ba :=
        fun clean bytes ba hEq => hCB ⟨clean, bytes, ba, hEq⟩
      rw [spillAccessOkFrameRel_nonWalkOff hNotW hNotB] at hOk
      dsimp only [spillAccessOkNonWalk] at hOk
      have hWr : spillWritable p n = true := (Bool.and_eq_true _ _ |>.mp hOk).1
      have hM := valModelsOpt_nonWalkOff_to_models hn hNotW hWr hMod
      simp only [spillWritable, Bool.and_eq_true] at hOk
      simp only [SpillVal.Models] at hM
      cases hv : spillAddr p
      case noFrame f r =>
        refine absurd ⟨f, r, ?_⟩ hNF
        cases p <;> simp_all [spillAddr]
      all_goals rw [hv] at hM hOk
      all_goals simp only [spillInput, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hOk
      all_goals try exact absurd hv (hNotW _ _)
      all_goals try exact absurd hv (hNotB _ _)
      all_goals try exact False.elim (Bool.false_ne_true hOk.2)
      all_goals try omega
      all_goals intro j hj
      · have hAdd : (w + UInt64.ofNat j).toNat = w.toNat + j := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        have _ : STACK_MEM_LO.toNat = 0x200000000 := rfl
        have _ : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
        exact ⟨fun _ => by omega, Or.inl (by omega)⟩
      · have hAdd : (w + UInt64.ofNat j).toNat = w.toNat + j := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        have _ : STACK_MEM_LO.toNat = 0x200000000 := rfl
        refine ⟨fun _ => by omega, Or.inr (Or.inr ⟨_, _, _, _, rfl, by omega, by omega, hOk.2.1.2, ?_⟩)⟩
        rcases hOk.2.2 with h1 | hAll
        · rcases h1 with hW | hCov
          · exact Or.inl hW
          · exact Or.inr (Or.inl hCov)
        · exact Or.inr (Or.inr hAll)
private theorem spillAccessOkFrameRel_ge_stackLo {spLo spHi sp frameLo : Int}
    {ancSpills allSpills written : List (Int × Int)} {isWrite : Bool} {p : SpillVal} {w : UInt64} {n : Nat}
    {walk? : Option SpillWalkSpec} {k : Nat}
    (hn : 0 < n) (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hMod : ValModelsOpt walk? k sp frameLo p w)
    (hOk : spillAccessOkFrameRel spLo spHi ancSpills allSpills written isWrite p n = true)
    (hW : isWrite = true) :
    ∀ j < n, STACK_MEM_LO.toNat ≤ (w + UInt64.ofNat j).toNat := fun j hj =>
  (spillAccessOkFrameRel_bounds hn hLo hHi hMod hOk j hj).1 hW
private theorem spillAccessOkFrameRel_disjoint_anc {fcert ec hs p} {x : Input}
    {u d : Nat} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)} {D : Ptr → Prop} {ir : IRState}
    {spLo spHi frameLo : Int} {allSpills written : List (Int × Int)} {isWrite : Bool}
    {pv : SpillVal} {w : UInt64} {n : Nat} {walk? : Option SpillWalkSpec} {kw : Nat}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hDeep : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ framesEnd)
    (hd : d ≤ fcert.maxDepth) (hSp : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hCU : fc ∈ nodeCerts ec hs p u) (hSav : SavedAncestors p ec hs x d u saved)
    (hn : 0 < n) (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hMod : ValModelsOpt walk? kw (ir.stackPtr.toNat : Int) frameLo pv w)
    (hBox : ValCallerBoxSafe saved D pv w)
    (hOk : spillAccessOkFrameRel spLo spHi (ancSpillIntervals p fcert ec hs u)
      allSpills written isWrite pv n = true) :
    ∀ k < n, ¬ ActiveAndSaved fc ir.stackPtr saved (w + UInt64.ofNat k) := by
  intro k hk hAct
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := hSp ▸ sp_4096_toNat (by omega)
  have hBP : backendPrivate (w + UInt64.ofNat k) := by
    rcases hAct with hCur | ⟨fr, hFrMem, hFrSpill⟩
    · have hFcB := nodeCerts_tot hCert hCU
      have hTot := Nat.le_trans hFcB hMaxF
      exact inFrameSpill_subset_backendPrivate (by omega) (by omega) (by omega) hCur
    · obtain ⟨dist, _, ancFc, _, hLe, _, hAFc, hEq⟩ := hSav fr hFrMem
      subst hEq
      dsimp only at hFrSpill
      have hFcB := nodeCerts_tot hCert hAFc
      have hTot := Nat.le_trans hFcB hMaxF
      have hFrNat := sp_4096_toNat (sp := x.initStackSp) (d := d - dist) (by omega)
      exact inFrameSpill_subset_backendPrivate (by omega) (by omega) (by omega) hFrSpill
  rcases (spillAccessOkFrameRel_bounds hn hLo hHi hMod hOk k hk).2 with
      hGeHi | ⟨clean, bytes, _, rfl, hNLe, _, hBelow⟩ | ⟨_, _, l, h, _, haL, haH, hAnc, _⟩
  · have := hBP.1
    have := hBP.2
    have : STACK_MEM_LO.toNat = 0x200000000 := rfl
    omega
  · rcases hAct with hCur | ⟨fr, hFrMem, hFrSpill⟩
    · have hTot : fcTotal fc ≤ 4096 := Nat.le_trans (nodeCerts_tot hCert hCU) hMaxF
      have _ : STACK_MEM_LO.toNat = 0x200000000 := rfl
      obtain ⟨_, hFLo, hFHi⟩ := inFrameSpill_bounds_gen (by omega) (by omega) hTot hCur
      omega
    · exact hBox.1 k (Nat.lt_of_lt_of_le hk hNLe) fr hFrMem hFrSpill
  · obtain ⟨iv, hIvMem, hIvLo, hIvHi⟩ :=
      reach_activeAndSaved_mem_ancSpills hMaxF hCert hSpLo hSpHi hd hSp hCU hSav hAct
    have hDisj := hAnc iv hIvMem
    omega
private theorem spillAccessOkFrameRel_disjoint_dirty {fcert ec hs p} {x : Input}
    {u d : Nat} {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {spLo spHi frameLo : Int} {ancSpills written : List (Int × Int)} {D : Ptr → Prop}
    {pv : SpillVal} {w : UInt64} {n : Nat} {walk? : Option SpillWalkSpec} {kw : Nat}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hd : d ≤ fcert.maxDepth) (hu : u ∈ reachNodesAtDepth p d)
    (hSp : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hDSub : ∀ a, D a → frameSpillPrivate p fcert ec hs x.initStackSp a)
    (hW : SpillWrittenModels D ir.stackPtr written)
    (hn : 0 < n) (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hMod : ValModelsOpt walk? kw (ir.stackPtr.toNat : Int) frameLo pv w)
    (hBox : ValCallerBoxSafe saved D pv w)
    (hOk : spillAccessOkFrameRel spLo spHi ancSpills (allReachSpillIntervalsFor p fcert ec hs u)
      written false pv n = true) :
    ∀ k < n, ¬ D (w + UInt64.ofNat k) := by
  intro k hk hD
  have hPriv := hDSub _ hD
  rcases (spillAccessOkFrameRel_bounds hn hLo hHi hMod hOk k hk).2 with
      hGeHi | ⟨clean, bytes, _, rfl, hNLe, hClOr, _⟩ | ⟨_, _, l, h, _, haL, haH, _, hRest⟩
  · have hBP := frameSpillPrivate_subset_backendPrivate hMaxF hCert hSpLo hSpHi hPriv
    have := hBP.1
    have := hBP.2
    have : STACK_MEM_LO.toNat = 0x200000000 := rfl
    omega
  · have hClean : clean = true := hClOr.resolve_left (by decide)
    exact hBox.2 hClean k (Nat.lt_of_lt_of_le hk hNLe) hD
  · rcases hRest with hFalse | hCov | hAll
    · exact Bool.noConfusion hFalse
    · exact ivCoveredBy_sound hW hCov _ haL haH hD
    · have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := hSp ▸ sp_4096_toNat (by omega)
      obtain ⟨iv, hIvMem, hIvLo, hIvHi⟩ :=
        frameSpillPrivate_mem_allReachSpills hMaxF hCert hSpLo hSpHi hd hu hPriv
      have hDisj := hAll iv hIvMem
      omega
private theorem rodataMirror_storeBytes {mem : UInt64 → UInt8} {base addr val : UInt64} {ro : ByteArray}
    {sz : MemSize} (hMir : RodataMirror mem base ro)
    (hRoBound : base.toNat + ro.size ≤ STACK_MEM_LO.toNat)
    (hAddrLo : ∀ j < memSizeNat sz, STACK_MEM_LO.toNat ≤ (addr + UInt64.ofNat j).toNat) :
    RodataMirror (storeBytes mem addr sz val) base ro := by
  intro k hk
  have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
  have hK : (base + UInt64.ofNat k).toNat = base.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [storeBytes_outside mem addr sz val (base + UInt64.ofNat k)]
  · exact hMir k hk
  · intro j hj hEq
    have hJ := hAddrLo j hj
    rw [hEq, hK] at hJ
    omega
private theorem evalIRStmt_rodata_pres {spLo spHi frameLo : Int}
    {stackAllocBytes roSize : Nat} {ancSpills allSpills written : List (Int × Int)}
    {preEnv : SpillEnv} {s : Stmt} {ir ir' : IRState} {base : UInt64} {ro : ByteArray}
    {walk? : Option SpillWalkSpec} {accClean : Bool} {k? : Option Nat}
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hMod : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo preEnv ir walk? accClean k?)
    {allocLo : Option Int} (hFloor : ∀ lo, allocLo = some lo → 0 ≤ lo ∧ lo ≤ 0x3EFF8)
    (hAcc : (regionAccess allocLo spLo spHi preEnv s ||
      checkSpillAccessFrame spLo spHi frameLo stackAllocBytes roSize ancSpills allSpills preEnv written s) = true)
    (hEval : evalIRStmt s ir = some ir')
    (hRoBound : base.toNat + ro.size ≤ STACK_MEM_LO.toNat)
    (hBase : ir.rodataBase = base) (hBytes : ir.rodataBytes = ro)
    (hMir : RodataMirror ir.mem base ro) :
    ir'.rodataBase = base ∧ ir'.rodataBytes = ro ∧ RodataMirror ir'.mem base ro := by
  have hSz : ∀ sz : MemSize, rodataStride sz = memSizeNat sz := fun | .b1 | .b2 | .b4 | .b8 => rfl
  have hStr : ∀ sz : MemSize, 0 < rodataStride sz := fun sz => by
    cases sz
    all_goals decide
  by_cases hR : regionAccess allocLo spLo spHi preEnv s = true
  · obtain ⟨lo, eq, apart⟩ := regionAccess_apart hLo hHi hMod hR
    obtain ⟨low, top⟩ := hFloor lo eq
    have store : stmtIsStore s = true → ∀ (sz : MemSize) (w : UInt64),
        stmtMemDisjointFromSpills (fun a => a.toNat < STACK_MEM_LO.toNat) ir s := fun isStore _ _ =>
      apart (fun a => a.toNat < STACK_MEM_LO.toNat) top (fun a h => by
        have lo_ : STACK_MEM_LO.toNat = 8589934592 := rfl
        exact ⟨by omega, Or.inl isStore⟩) low
    cases s
    case load =>
      simp only [evalIRStmt, Option.some.injEq] at hEval
      subst hEval
      exact ⟨hBase, hBytes, hMir⟩
    case store sz b o _ =>
      have away := store rfl sz 0
      simp only [evalIRStmt, Option.some.injEq] at hEval
      subst hEval
      exact ⟨hBase, hBytes, rodataMirror_storeBytes hMir hRoBound (fun j hj => Nat.le_of_not_lt (away j hj))⟩
    case storeImm sz b o _ =>
      have away := store rfl sz 0
      simp only [evalIRStmt, Option.some.injEq] at hEval
      subst hEval
      exact ⟨hBase, hBytes, rodataMirror_storeBytes hMir hRoBound (fun j hj => Nat.le_of_not_lt (away j hj))⟩
    all_goals
      unfold regionAccess at hR
      rw [eq] at hR
      cases hR
  replace hAcc := or_right hAcc hR
  cases s with
  | alloc _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    refine ⟨hBase, hBytes, ?_⟩
    change RodataMirror (storeBytes ir.mem stackCell .b8 _) base ro
    refine rodataMirror_storeBytes hMir hRoBound fun j hj => ?_
    have hc : stackCell.toNat = 8590196728 := by decide
    have hlo : STACK_MEM_LO.toNat = 8589934592 := rfl
    change j < 8 at hj
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  | callTagWord _ _ _ _ => simp [evalIRStmt] at hEval
  | store sz b o _ | storeImm sz b o _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    exact with_envModels_reg_val hMod b fun k hReg =>
      let hD := spillAccessOkFrameRel_ge_stackLo (hStr sz) hLo hHi
        (shiftAddrRange_sound_opt hLo hHi hReg) hAcc rfl
      ⟨hBase, hBytes, rodataMirror_storeBytes hMir hRoBound (fun j hj => hD j (hSz sz ▸ hj))⟩
  | storeStack sz o _ | storeStackImm sz o _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    have hD := spillAccessOkFrameRel_ge_stackLo (hStr sz) hLo hHi
      (frameSlotRange_sound_opt (walk? := walk?) (k := 0) hLo hHi hMod.1) hAcc rfl
    exact ⟨hBase, hBytes, rodataMirror_storeBytes hMir hRoBound (fun j hj => hD j (hSz sz ▸ hj))⟩
  | binOp _ _ _ _ | binImm _ _ _ _ =>
    simp only [evalIRStmt] at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · cases hEval
        exact ⟨hBase, hBytes, hMir⟩
  | syscall _ _ _ | call _ _ _ => cases hEval
  | constImm _ _ | constRodata _ _ | mov _ _ | neg64 _ _ | cmp _ _ _ _
  | load _ _ _ _ | loadStack _ _ _ | stackAddr _ _ | rodataLoad _ _ _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    exact ⟨hBase, hBytes, hMir⟩
private abbrev BlocksRodataSound (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (scert : SpillProgCert) (p : Program) (x : Input) (walk? : Option SpillWalkSpec) (fuel : Nat) : Prop :=
  ∀ u d hf hfc bid entryEnv ir env rv mem' env',
    d ≤ fcert.maxDepth → u ∈ reachNodesAtDepth p d → funcOfNode p u = some hf →
    (u = 0 ∧ hfc = scert.entry ∨ ∃ i, u = i + 1 ∧ p.helpers[i]? = some hf ∧
      lookupKey scert.helpers hf.labelPrefix = some hfc) →
    ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d →
    lookupKey hfc.blocks bid = some entryEnv →
    SpillEnvModels (ir.stackPtr.toNat : Int) scert.frameLo entryEnv ir walk?
      (!scert.useAccWalk || bid ∈ computeWalkCleanBlocks (frameOps fcert ec hs scert p)
        scert u (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
        (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2 hfc hf) →
    IRReach p x hf (.block bid) ir env →
    ir.rodataBase = x.rodataBase → ir.rodataBytes = p.rodata → RodataMirror ir.mem x.rodataBase p.rodata →
    Room fcert.maxDepth scert.allocLo ir.mem ((needOf scert.need u hf).getD bid 0) →
    firstResult (evalIRProgBlocks p CompileProofs.solanaSyscallSem hf fuel bid ir env) = some (rv, mem', env') →
    RodataMirror mem' x.rodataBase p.rodata
private theorem bindParallelVals_rodata (st : IRState) (ps : List (VReg × UInt64)) :
    (bindParallelVals st ps).rodataBase = st.rodataBase ∧
    (bindParallelVals st ps).rodataBytes = st.rodataBytes ∧
    (bindParallelVals st ps).mem = st.mem := by
  induction ps generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons kv rest ih => exact ih (st.setVReg kv.1 kv.2)
private theorem initFuncIRState_rodata (f : Func) (args : List UInt64) (mem : UInt64 → UInt8)
    (sp roBase : UInt64) (roBytes : ByteArray) :
    (initFuncIRState f args mem sp roBase roBytes).rodataBase = roBase ∧
    (initFuncIRState f args mem sp roBase roBytes).rodataBytes = roBytes ∧
    (initFuncIRState f args mem sp roBase roBytes).mem = mem :=
  bindParallelVals_rodata
    { vregs := fun _ => 0, mem := mem, stackPtr := sp, rodataBase := roBase, rodataBytes := roBytes }
    (f.params.toList.zip args)
private theorem call_resume_rodata_sound {fcert ec hs scert p} {x : Input} {fuel u d : Nat}
    {spLo spHi : Int} {sa : Nat} {f : Func} {b : Block}
    {preSt postSt : SpillEnv × List (Int × Int) × Bool} {dst? : Option VReg} {fnLabel : String}
    {args : Array VReg} {ir : IRState} {env : Host} {hf : Func}
    {rv : UInt64} {mem1 : Ptr → UInt8} {env1 : Host} {k? : Option Nat}
    {walk? : Option SpillWalkSpec} (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hBlocks : BlocksRodataSound fcert ec hs scert p x walk? fuel)
    (hu : u ∈ reachNodesAtDepth p d) (hFu : funcOfNode p u = some f)
    (hb : b ∈ f.blocks.toList) (hStmt : CallsIn b fnLabel)
    (hSpD : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) scert.frameLo preSt.1 ir walk? preSt.2.2 k?)
    (hStep : stepSpillCallWith (frameOps fcert ec hs scert p)
      scert u spLo spHi sa preSt dst? fnLabel args = some postSt)
    (hFind : findHelper? p.helpers.toList fnLabel = some hf)
    (hCalReach : IRReach p x hf (.block 0)
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes) env)
    (hBase : ir.rodataBase = x.rodataBase) (hBytes : ir.rodataBytes = p.rodata)
    (hMir : RodataMirror ir.mem x.rodataBase p.rodata)
    (hCall : firstResult (evalIRProgBlocks p CompileProofs.solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes)
      env) = some (rv, mem1, env1))
    (hRoom : Room fcert.maxDepth scert.allocLo ir.mem ((needOf scert.need 1 hf).getD 0 0)) :
    SpillEnvModels ((retState ir dst? rv mem1).stackPtr.toNat : Int) scert.frameLo postSt.1
      (retState ir dst? rv mem1) walk? postSt.2.2 k? ∧
    (retState ir dst? rv mem1).stackPtr = ir.stackPtr ∧
    (retState ir dst? rv mem1).rodataBase = x.rodataBase ∧
    (retState ir dst? rv mem1).rodataBytes = p.rodata ∧
    RodataMirror (retState ir dst? rv mem1).mem x.rodataBase p.rodata ∧
    Grew scert.allocLo ir.mem mem1 ((needOf scert.need 1 hf).getD 0 0) := by
  obtain ⟨idx, hfc, e0, _, hGet, _, hRV, hd1, hLook, hBlk0, _, _, _, _, _, _, hCont, _, _, _, _, _, _, _, _, _, _⟩ :=
    stepSpillStmtWith_call_sound walk? hWalk hLay hProg hSpHi hu hFu hb hStmt hSpD hLo hHi hPre
      (by simpa only [stepSpillStmtWith] using hStep) hFind
  refine hCont _ fun _ _ hCM _ => ?_
  let calIr := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
    ir.rodataBase ir.rodataBytes
  have ⟨hCalSp0, hCalSp⟩ := calIr_stackPtr hSpD hf (args.toList.map ir.vregs) ir.mem
    ir.rodataBase ir.rodataBytes
  have hP := initFuncIRState_rodata hf (args.toList.map ir.vregs) ir.mem
    (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes
  have hMir1 := hBlocks (idx + 1) (d + 1) hf hfc 0 e0 calIr env rv mem1 env1
    hd1 hRV hGet (Or.inr ⟨idx, rfl, hGet, hLook⟩) hCalSp hBlk0 (hCalSp0.symm ▸ spillEnvModels_dropK hCM)
    hCalReach (hP.1.trans hBase) (hP.2.1.trans hBytes) (hP.2.2.symm ▸ hMir) (hP.2.2.symm ▸ hRoom) hCall
  have ⟨hRetMod, hSpRet, _, _, hCalG⟩ := call_ret_env_sound (dst? := dst?) (postSt := postSt) hWalk hLay hSpHi hProg
    (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg _) hu hFu hb hStmt hSpD hLo hHi hPre
    (by simpa only [stepSpillStmtWith] using hStep) hFind hCall hRoom
  have hF := retState_fields ir dst? rv mem1
  exact ⟨hRetMod, hSpRet, hF.2.1.trans hBase, hF.2.2.1.trans hBytes, hF.2.2.2.symm ▸ hMir1, hCalG⟩
theorem rodataMirror_rent_above_stack {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {mem mem' : UInt64 → UInt8} {env env' : Host} {rv base : UInt64} {ro : ByteArray}
    (hCall : CompileProofs.solanaSyscallSem.call "sol_get_rent_sysvar" a mem env = some (rv, mem', env'))
    (hRo : base.toNat + ro.size ≤ STACK_MEM_LO.toNat) (hPtr : a.1 = 0 ∨ STACK_MEM_LO.toNat ≤ a.1.toNat)
    (hMir : RodataMirror mem base ro) : RodataMirror mem' base ro := by
  by_cases h0 : a.1 = 0
  · simp only [CompileProofs.solanaSyscallSem, sysGetRent, h0, beq_self_eq_true, ↓reduceIte] at hCall
    cases hCall
    exact hMir
  · have hLo : STACK_MEM_LO.toNat ≤ a.1.toNat := hPtr.elim (fun h => absurd h h0) id
    by_cases hBad : a.1.toNat ≥ ACC_MEM_LO.toNat ∨ a.1.toNat % 8 ≠ 0
    · simp only [CompileProofs.solanaSyscallSem, sysGetRent_abort a.1 _ hBad] at hCall
      cases hCall
    · have hLt : a.1.toNat < ACC_MEM_LO.toNat := Nat.lt_of_not_ge fun h => hBad (Or.inl h)
      have hMod : a.1.toNat % 8 = 0 := Classical.byContradiction fun h => hBad (Or.inr h)
      simp only [CompileProofs.solanaSyscallSem, sysGetRent, beq_false_of_ne h0,
        decide_eq_false (Nat.not_le.mpr hLt), hMod, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hCall
      cases hCall
      have hAccEq : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have hLen : (SvmState.ofMemMeta mem env).rent.toBytes.length = 24 := rfl
      exact rodataMirror_writeBytes_above_stack (SvmState.ofMemMeta mem env) a.1 base _ ro hMir hRo hLo (by omega)

private theorem evalCallArgs_fst (ir : IRState) {args : Array VReg} {r : VReg} (ha : args[0]? = some r) :
    (evalCallArgs ir args).1 = ir.vregs r := by
  obtain ⟨hsz, at_⟩ := Array.getElem?_eq_some_iff.mp ha
  simp only [evalCallArgs, hsz, ↓reduceDIte, at_]
/-- What the pointer checks speak of is never opaque, so a register they accept has its plain model. -/
private theorem plain_of_cellSpan {walk? : Option SpillWalkSpec} {k n : Nat} {sp spHi frameLo : Int} {v : SpillVal}
    {w : UInt64} (h : ValModelsOpt walk? k sp frameLo v w) (pos : 0 < n) (span : cellSpan spHi v n = true) :
    v.Models sp frameLo w := by
  cases walk? with
  | none => exact h
  | some ws =>
    exact (walk_models_or_opaque (show v.ModelsWalk ws k _ _ _ from h)).resolve_right
      fun op => Nat.ne_of_gt pos (op.1 _ _ span)
/-- What the rodata argument needs of the host calls: that they keep the mirror, or that there is nothing to keep, or,
in a program with `alloc` that calls no other program, that they are calls whose pointers the spill check has seen. In
a function without locals in its frame the spill check has seen the pointers of the memory calls, so the last case asks
nothing of those. -/
def SyscallRodataOk (scert : SpillProgCert) (p : Program) (x : Input) : Prop :=
  SyscallPreservesRodata p x ∨ p.rodata.size = 0 ∨
  (scert.allocLo.isSome = true ∧ ∀ f dst sym args ss ir env,
    IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env → isMemSym sym = true ∨
    sym ∈ ["sol_log_64_", "sol_log_compute_units_", "sol_get_clock_sysvar", "sol_get_rent_sysvar",
      "sol_create_program_address", "sol_try_find_program_address"]) ∨
  ∀ f dst sym args ss ir env rv mem' env',
    IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env → (isMemSym sym = true ∧ f.stackAllocBytes = 0) ∨
    (CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
      RodataMirror ir.mem x.rodataBase p.rodata → RodataMirror mem' x.rodataBase p.rodata)

/-- A clock or rent pointer the spill check passed lies in the stack region or above it. -/
private theorem sysvarPtr_lo {allocLo : Option Int} {sp spLo spHi frameLo : Int}
    {anc all written : List (Int × Int)} {v : SpillVal} {w : UInt64} {n : Nat}
    (hLo : spLo ≤ sp) (plain : v.Models sp frameLo w)
    (hOk : sysvarPtrOk allocLo spLo spHi anc all written v n = true)
    (floor : ∀ lo, allocLo = some lo → 0 ≤ lo) : STACK_MEM_LO.toNat ≤ w.toNat := by
  have lo_ : STACK_MEM_LO.toNat = 8589934592 := rfl
  unfold sysvarPtrOk at hOk
  unfold SpillVal.Models at plain
  cases hv : spillAddr v
  all_goals rw [hv] at hOk plain
  all_goals try exact Bool.noConfusion hOk
  case stackPtr bl bh l h =>
    dsimp only at hOk plain
    have low : 0x200000000 ≤ spLo + l := by
      unfold spillAccessOkFrameRel at hOk
      rw [hv] at hOk
      unfold spillAccessOkNonWalk at hOk
      rw [hv] at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      exact hOk.2.1.1.2
    have at_ : (0x200000000 : Int) ≤ sp + l := Int.le_trans low (Int.add_le_add_right hLo l)
    omega
  case regionPtr bl bh l h =>
    dsimp only at hOk plain
    rw [Bool.and_eq_true] at hOk
    cases eq : allocLo with
    | none => rw [eq] at hOk; exact Bool.noConfusion hOk.1
    | some lo =>
      have low := floor lo eq
      have above := hOk.1
      rw [eq] at above
      simp only [Option.any_some, decide_eq_true_eq] at above
      omega
/-- A host call of an accepted program keeps the rodata mirror. -/
private theorem syscall_mirror {fcert ec hs scert p} {x : Input} {walk? : Option SpillWalkSpec}
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSysRo : SyscallRodataOk scert p x)
    {u : Nat} {spLo spHi : Int} {preSt midSt : SpillEnv × List (Int × Int) × Bool}
    {f dst sym args ss ir env rv mem' env'} {k? : Option Nat}
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (_hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) scert.frameLo preSt.1 ir walk? preSt.2.2 k?)
    (hStep : stepSpillStmtWith (frameOps fcert ec hs scert p) scert u spLo spHi f.stackAllocBytes preSt
      (.syscall dst sym args) = some midSt)
    (hr : IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env)
    (hSys : CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env'))
    (hMir : RodataMirror ir.mem x.rodataBase p.rodata) : RodataMirror mem' x.rodataBase p.rodata := by
  have memory : isMemSym sym = true → scert.allocLo.isSome = true ∨ f.stackAllocBytes = 0 →
      RodataMirror mem' x.rodataBase p.rodata := by
    intro isMem clear i hi
    have top : STACK_MEM_LO.toNat = 8589934592 := rfl
    have acc : ACC_MEM_LO.toNat = 17179869184 := rfl
    have at_ : (x.rodataBase + UInt64.ofNat i).toNat = x.rodataBase.toNat + i := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [memCall_keeps (step_mem_apart hPre hStep isMem clear) hSys _
      ⟨by omega, fun lo eq => Or.inl (by have := (checkSpillProgWith_floorRange hProg lo eq).1; omega)⟩]
    exact hMir i hi
  rcases hSysRo with keeps | empty | ⟨alloc, static⟩ | others
  · exact keeps _ _ _ _ _ _ _ _ _ _ hr hSys hMir
  · intro i hi
    exact absurd hi (by omega)
  rotate_left
  · exact (others _ _ _ _ _ _ _ _ _ _ hr).elim (fun h => memory h.1 (Or.inr h.2)) fun keeps => keeps hSys hMir
  by_cases isMem : isMemSym sym = true
  · exact memory isMem (Or.inl alloc)
  have allowed := (static _ _ _ _ _ _ _ hr).resolve_left isMem
  have ptr : ∀ n, sysvarSlotBytes? sym = some n → 0 < n →
      (∀ e, syscallKeepsCell spHi e sym args = true →
        cellSpan spHi ((args[0]?.map e.get).getD .unknown) n = true) →
      STACK_MEM_LO.toNat ≤ (evalCallArgs ir args).1.toNat := by
    intro n len pos span
    have hHost := stepSpillStmtWith_syscall_host hStep (not_mem_of_slot len) alloc len
    have hSpan := span _ (stepSpillStmtWith_syscall_keeps hStep (not_mem_of_slot len) alloc)
    simp only [frameOps, frameOpsWith, frameIntervals] at hHost
    cases ha : args[0]? with
    | none =>
      rw [ha] at hHost
      exact Bool.noConfusion hHost
    | some r =>
      rw [ha] at hHost hSpan
      simp only [Option.map_some, Option.getD_some] at hHost hSpan
      rw [evalCallArgs_fst ir ha]
      refine with_envModels_reg_val hPre r fun k' hReg => ?_
      exact sysvarPtr_lo hLo (plain_of_cellSpan hReg pos hSpan) hHost
        fun lo eq => (checkSpillProgWith_floorRange hProg lo eq).1
  have pda : sym = "sol_create_program_address" ∨ sym = "sol_try_find_program_address" →
      RodataMirror mem' x.rodataBase p.rodata := by
    intro h
    have keeps := solanaSyscallSem_pda_keeps_below h (regs_of_env hPre)
      (stepSpillStmtWith_syscall_keeps hStep (Bool.not_eq_true _ |>.mp isMem) alloc) hSys
    intro i hi
    have lo : STACK_MEM_LO.toNat = 8589934592 := rfl
    have : (x.rodataBase + UInt64.ofNat i).toNat = x.rodataBase.toNat + i := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [keeps _ (by omega)]
    exact hMir i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right 2
  · exact pda (.inl rfl)
  · exact pda (.inr rfl)
  · simp only [CompileProofs.solanaSyscallSem, sysLog64] at hSys
    cases hSys
    exact hMir
  · simp only [CompileProofs.solanaSyscallSem, sysLogComputeUnits] at hSys
    cases hSys
    exact hMir
  · exact rodataMirror_clock_above_stack hSys hRoBound (Or.inr (ptr 40 rfl (by decide) fun _ h => h)) hMir
  · exact rodataMirror_rent_above_stack hSys hRoBound (Or.inr (ptr 24 rfl (by decide) fun _ h => h)) hMir
private theorem evalIRProgStmts_rodata_step {fcert ec hs scert p} {x : Input} {fuel : Nat}
    {walk? : Option SpillWalkSpec} (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSysRo : SyscallRodataOk scert p x)
    (hBlocksIH : BlocksRodataSound fcert ec hs scert p x walk? fuel)
    {u d : Nat} {f : Func} {b : Block} (hu : u ∈ reachNodesAtDepth p d) (hFu : funcOfNode p u = some f)
    (hb : b ∈ f.blocks.toList) {spLo spHi : Int} {ss : List Stmt} (hSub : ∀ s ∈ ss, s ∈ b.stmts.toList)
    {preSt postSt : SpillEnv × List (Int × Int) × Bool} {ir ir' : IRState} {env env' : Host}
    {k? : Option Nat}
    (hLo : spLo ≤ (ir.stackPtr.toNat : Int)) (hHi : (ir.stackPtr.toNat : Int) ≤ spHi)
    (hSpD : ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d)
    (hr : IRReach p x f (.stmts ss) ir env)
    (hRun : runSpillStmtsWith (frameOps fcert ec hs scert p)
      scert u spLo spHi f.stackAllocBytes preSt ss = some postSt)
    (hPre : SpillEnvModels (ir.stackPtr.toNat : Int) scert.frameLo preSt.1 ir walk? preSt.2.2 k?)
    (hBase : ir.rodataBase = x.rodataBase) (hBytes : ir.rodataBytes = p.rodata)
    (hMir : RodataMirror ir.mem x.rodataBase p.rodata)
    (hEval : evalIRProgBlocks.evalIRProgStmts p CompileProofs.solanaSyscallSem fuel ss ir env = some (ir', env'))
    (hFits : Fits p scert.need fcert.maxDepth scert.allocLo ir.mem ss) :
    ir'.rodataBase = x.rodataBase ∧ ir'.rodataBytes = p.rodata ∧ RodataMirror ir'.mem x.rodataBase p.rodata := by
  have facts := checkSpillProgWith_allocFacts hProg
  induction ss generalizing preSt ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at hEval
    cases hEval
    exact ⟨hBase, hBytes, hMir⟩
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at hEval
    obtain ⟨midSt, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have hTail : ∀ t ∈ rest, t ∈ b.stmts.toList := fun t ht => hSub t (List.mem_cons_of_mem _ ht)
    cases s with
    | syscall dst sym args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i rv mem1 env1 hSys
      have hRest' := stepSpillStmtWith_syscall hStep hRest
      have hF := retState_fields ir dst rv mem1
      have hMir1 := syscall_mirror hProg hRoBound hSysRo hLo hHi hPre hStep hr hSys hMir
      exact ih hTail (hF.1 ▸ hLo) (hF.1 ▸ hHi) (hF.1.trans hSpD) (.syscall hr hSys) hRest'
        (hF.1 ▸ spillEnvModels_syscall_walk hWalk hHi hPre hSys) (hF.2.1.trans hBase) (hF.2.2.1.trans hBytes)
        (hF.2.2.2.symm ▸ hMir1) hEval (hF.2.2.2.symm ▸ (hFits.host (mem' := mem1) fun some =>
          syscall_keeps_of_env hHi hPre hStep some hSys).1)
    | call dst fnLabel args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i hf hFind
      split at hEval
      all_goals try contradiction
      rename_i hArgsSz
      have hLen : args.size = hf.params.size := by simpa using hArgsSz
      split at hEval
      all_goals try contradiction
      rename_i rv mem1 env1 hCall
      obtain ⟨hRetMod, hSpRet, hB1, hBy1, hM1, hCalG⟩ := call_resume_rodata_sound hWalk hLay hSpHi hProg hBlocksIH
        hu hFu hb (callsIn_call (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi hPre
        (by simpa only [stepSpillStmtWith] using hStep) hFind (.callee hr hFind hLen)
        hBase hBytes hMir (by rw [hCall]; rfl) (hFits.enter (i := 0) rfl hFind)
      have hFits' := (hFits.back (i := 0) rfl hFind hCalG).1
      exact ih hTail (hSpRet ▸ hLo) (hSpRet ▸ hHi) (hSpRet.trans hSpD)
        (.resume hr hFind hLen hCall) hRest hRetMod hB1 hBy1 hM1 hEval
        (((retState_fields ir dst rv mem1).2.2.2).symm ▸ hFits')
    | callTagWord t w fnLabel args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i hf hFind
      split at hEval
      all_goals try contradiction
      rename_i hArgsSz
      have hLen : args.size = hf.params.size := by simpa using hArgsSz
      split at hEval
      all_goals try contradiction
      rename_i a1 b1 mem1 env1 hCall
      obtain ⟨mid0, hfcW, hCallStep, hLookW, rfl⟩ := stepSpillStmtWith_callTagWord_inv hStep
      obtain ⟨hRetMod, hSpRet, hB1, hBy1, hM1, hCalG⟩ := call_resume_rodata_sound hWalk hLay hSpHi hProg hBlocksIH
        hu hFu hb (callsIn_callTagWord (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi hPre
        (by simpa only [stepSpillStmtWith] using hCallStep) hFind (.calleeTagWord hr hFind hLen)
        hBase hBytes hMir (by rw [hCall]; rfl) (hFits.enter (i := 0) rfl hFind)
      have hFits' := (hFits.back (i := 0) rfl hFind hCalG).1
      obtain ⟨_, _, _, hWd, _⟩ := call_ret_env_sound hWalk hLay hSpHi hProg
        (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg fuel) hu hFu hb
        (callsIn_callTagWord (hSub _ (List.mem_cons_self ..))) hSpD hLo hHi hPre
        (by simpa only [stepSpillStmtWith] using hCallStep) hFind (by rw [hCall]; rfl)
        (hFits.enter (i := 0) rfl hFind)
      have hWM := hWd hfcW hLookW
      rw [hCall] at hWM
      have hAfter := (tagWord_after (args := args) (t := t) (w := w) hWalk hLookW hRetMod hWM).1
      have hSpW : (((ir.setMem mem1).setVReg t a1).setVReg w b1).stackPtr = ir.stackPtr := hSpRet
      exact ih (preSt := (mid0.1.set w (callSiteWordVal scert.useAccWalk hfcW.summary.calleeRetWord 4096),
          mid0.2.1, mid0.2.2)) hTail (hSpW ▸ hLo) (hSpW ▸ hHi) (hSpW.trans hSpD)
        (.resumeTagWord hr hFind hLen hCall) hRest (hSpW ▸ hAfter) hB1 hBy1 hM1 hEval hFits'
    | _ =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i ir1 hS
      have ⟨hChk, hAcc, _, hCleanEq⟩ := stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hStep
      dsimp only [frameOps, frameOpsWith, frameIntervals] at hAcc
      have hSp1 := evalIRStmt_sp _ ir ir1 hS
      have ⟨hB1, hBy1, hM1⟩ := evalIRStmt_rodata_pres hLo hHi hPre (checkSpillProgWith_floorRange hProg) hAcc hS hRoBound hBase hBytes hMir
      have hM' := hCleanEq ▸ spillTransferRange_sound_walk (ir.stackPtr.toNat : Int) spLo spHi scert.frameLo
        f.stackAllocBytes preSt.1 midSt.1 _ ir ir1 walk? scert.useAccWalk preSt.2.2 k? hWalk hLo hHi
        hPre hS scert.allocLo (hFits.room facts) hChk
      have hFits' := (hFits.plain (plain_keeps hLo hHi hStep hPre hS) hS).1
      exact ih hTail (hSp1 ▸ hLo) (hSp1 ▸ hHi) (hSp1.trans hSpD) (.plain hr hS) hRest
        (hSp1 ▸ hM') hB1 hBy1 hM1 hEval hFits'
private theorem evalIRProgBlocks_rodata_sound {fcert ec hs scert p} {x : Input}
    {walk? : Option SpillWalkSpec} (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSysRo : SyscallRodataOk scert p x) (fuel : Nat) :
    BlocksRodataSound fcert ec hs scert p x walk? fuel := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEval
    unfold evalIRProgBlocks at hEval
    cases hEval
  | succ fuel ih =>
    intro u d hf hfc bid entryEnv ir env rv mem' env' hd hu hFu hHas hSpD hBlkEnv hMod
      hReach hBase hBytes hMir hRoom hEval
    have facts := checkSpillProgWith_allocFacts hProg
    have node := node_of_has hFu hHas
    unfold evalIRProgBlocks at hEval
    cases hFind : findBlock? hf.blocks.toList bid with
    | none => rw [hFind] at hEval; cases hEval
    | some blk => ?_
    rw [hFind] at hEval
    dsimp only at hEval
    cases hStmts : evalIRProgBlocks.evalIRProgStmts p CompileProofs.solanaSyscallSem fuel blk.stmts.toList ir env with
    | none => rw [hStmts] at hEval; cases hEval
    | some res => ?_
    obtain ⟨ir1, env1⟩ := res
    rw [hStmts] at hEval
    dsimp only at hEval
    have hFuncH := checkSpillProgWith_at hProg hd hu hFu hHas
    have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := hSpD ▸ sp_4096_toNat (by omega)
    have hBd := nodeSpBounds_mem (initStackSp := x.initStackSp.toNat) (depthsOfNode_mem hd hu)
    obtain ⟨_, exitSt, hRun, hTermChk, _⟩ := checkSpillBlockWith_at hFuncH hFind hBlkEnv
    obtain ⟨hFits, hNeed⟩ := hRoom.block facts node hFind
    have ⟨hExitMod, hSp1, hExitCND, hExitCW, hBody⟩ := evalIRProgStmts_spill_step_with hWalk hLay hSpHi hProg
      (evalIRProgBlocks_spill_sound_with hWalk hLay hSpHi hProg _) hu hFu
      (List.mem_of_find?_eq_some hFind) (fun _ h => h) (hSpNat ▸ hBd.1) (hSpNat ▸ hBd.2) hSpD
      hRun hMod hStmts hFits
    have ⟨hB1, hBy1, hM1⟩ := evalIRProgStmts_rodata_step hWalk hLay hSpHi hProg hRoBound hSysRo ih hu hFu
      (List.mem_of_find?_eq_some hFind) (fun _ h => h) (hSpNat ▸ hBd.1) (hSpNat ▸ hBd.2) hSpD
      (.body hReach hFind) hRun hMod hBase hBytes hMir hStmts hFits
    cases hTerm : evalIRTerm blk.term ir1 with
    | trap => rw [hTerm] at hEval; cases hEval
    | ret _ => rw [hTerm] at hEval; cases hEval; exact hM1
    | retTagWord _ _ => rw [hTerm] at hEval; cases hEval; exact hM1
    | jump tgt args =>
      rw [hTerm] at hEval
      dsimp only at hEval
      cases hTgt : findBlock? hf.blocks.toList tgt with
      | none => rw [hTgt] at hEval; cases hEval
      | some tb => ?_
      rw [hTgt] at hEval
      dsimp only at hEval
      by_cases hTgtSz : (args.size == tb.params.size) = true
      case neg => rw [ite_eq_right hTgtSz] at hEval; cases hEval
      rw [ite_eq_left hTgtSz] at hEval
      have hLen : args.size = tb.params.size := by simpa using hTgtSz
      obtain ⟨tgtEnv, hTgtEnv, hTgtMod, _⟩ := checkSpillTerm_jump (!hfc.summary.fixesWalkIdx) none
        hWalk hTermChk hExitMod (fun _ _ _ _ _ hF => hF)
        (by
          unfold CondWrittenModels
          cases lastCallCondWrites scert
              (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
              (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2
              exitSt.1 blk.stmts.toList with
          | none => trivial
          | some _ => exact ⟨fun _ _ _ _ _ _ hF => hF, fun _ _ _ _ _ _ hF => hF⟩)
        hExitCND hExitCW hTerm hTgt
      have hSpB : (LowerProofs.bindBlockParams tb.params args ir1).stackPtr = ir.stackPtr := by
        simpa [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using hSp1
      have ⟨hB2, hBy2, hM2⟩ := bindParallelVals_rodata ir1 (tb.params.toList.zip (args.toList.map ir1.vregs))
      exact ih u d hf hfc tgt tgtEnv (LowerProofs.bindBlockParams tb.params args ir1) env1 rv mem' env'
        hd hu hFu hHas (hSpB.trans hSpD) hTgtEnv
        (by simpa [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using spillEnvModels_dropK hTgtMod)
        (.jump hReach hFind hStmts hTerm hTgt hLen)
        (hB2.trans hB1) (hBy2.trans hBy1) (hM2 ▸ hM1) (by
          have hBind : (LowerProofs.bindBlockParams tb.params args ir1).mem = ir1.mem := by
            simp [LowerProofs.bindBlockParams, bindParallelVals_mem]
          exact hBind.symm ▸ (hRoom.jump hBody hNeed (AllocBound.jump_target hTerm)).1) hEval
private theorem calAncDisjoint_frame {fcert ec hs p} (scert : SpillProgCert) {x : Input}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat) :
    CalAncDisjoint (frameOps fcert ec hs scert p)
      fcert ec hs p x := by
  have hMaxF := (checkFrameLayout_max hLay).2
  intro u d f fc saved spLo spHi sa env calW dst fnLabel args ir hd hu hFu hCU hSav hSp hAcc iv hIv a hALo hAHi hAct
  replace hAcc := or_right hAcc (by
    unfold regionAccess
    cases scert.allocLo
    all_goals exact Bool.false_ne_true)
  simp only [checkSpillAccessFrame, List.all_eq_true, decide_eq_true_eq] at hAcc
  obtain ⟨anc, hAncMem, hAncLo, hAncHi⟩ :=
    reach_activeAndSaved_mem_ancSpills hMaxF hCert hSpLo hSpHi hd hSp hCU hSav hAct
  have hDisj := hAcc iv hIv anc hAncMem
  omega
private theorem boxOpsValid_frame {fcert ec hs p x} (scert : SpillProgCert)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp) :
    BoxOpsValid (frameOps fcert ec hs scert p) fcert ec hs p x :=
  ⟨fun _ ha => frameSpillPrivate_subset_backendPrivate (checkFrameLayout_max hLay).2 hCert hSpLo hSpHi
      (hPrivEq ▸ ha),
   fun _ _ _ _ _ _ _ hr a ha => hPrivEq.symm ▸ reach_inFrameSpill_mem_private hLay hr a ha,
   fun _ _ hEq => ⟨(Option.some.inj hEq).symm, fun _ ha => hPrivEq ▸ ha⟩⟩
private theorem privRegion_frame {fcert ec hs p} {x : Input} {scert : SpillProgCert} {a0 : Int}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp) :
    ∀ a : Ptr, x.privateRegion a → (a.toNat : Int) < a0 ∨ a.toNat < framesEnd := fun _ ha => by
  have inside := frameSpillPrivate_bounds (checkFrameLayout_max hLay).2 hCert hSpLo hSpHi (hPrivEq ▸ ha)
  have := frame_depth hProg
  exact .inr (by omega)
private theorem reach_rodata_mirror {fcert scert p ec hs x f fc d saved D loc ir env}
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (hMir : RodataMirror x.initMem x.rodataBase p.rodata)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSysRo : SyscallRodataOk scert p x)
    (hr : ReachD p ec hs x f fc d saved D loc ir env) :
    ir.rodataBase = x.rodataBase ∧ ir.rodataBytes = p.rodata ∧ RodataMirror ir.mem x.rodataBase p.rodata := by
  have hCalAnc := calAncDisjoint_frame scert hLay hCert hSpLo hSpHi
  have hBoxV := boxOpsValid_frame scert hLay hCert hSpLo hSpHi hPrivEq
  induction hr with
  | entry =>
    have hP := initFuncIRState_rodata p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata
    exact ⟨hP.1, hP.2.1, hP.2.2.symm ▸ hMir⟩
  | body _ _ ih => exact ih
  | plain hrPre he ih =>
    obtain ⟨hB, hBy, hM⟩ := ih
    obtain ⟨_, _, _, _, _, _, _, _, _, hLo, hHi, preEnv, _, _, _, hMod, _, _, hRun, _⟩ :=
      reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg hCalAnc hBoxV (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hrPre
    obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
    have ⟨_, hAcc, _⟩ := stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h ▸ he)
      (fun _ _ _ h => by cases h ▸ he) (fun _ _ _ _ h => by cases h ▸ he) hStep
    dsimp only [frameOps, frameOpsWith, frameIntervals] at hAcc
    exact evalIRStmt_rodata_pres hLo hHi hMod (checkSpillProgWith_floorRange hProg) hAcc he hRoBound hB hBy hM
  | @syscall _ _ _ _ _ dst _ _ _ ir _ rv mem' _ hrPre hSys ih =>
    obtain ⟨hB, hBy, hM⟩ := ih
    have hF := retState_fields ir dst rv mem'
    obtain ⟨_, _, _, _, _, _, _, _, _, hLo, hHi, preEnv, _, _, _, hMod, _, _, hRun, _⟩ :=
      reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg hCalAnc hBoxV (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hrPre
    obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
    exact ⟨hF.2.1.trans hB, hF.2.2.1.trans hBy,
      hF.2.2.2.symm ▸ syscall_mirror hProg hRoBound hSysRo hLo hHi hMod hStep
        (reach_to_irReach hrPre.toReach) hSys hM⟩
  | @callee _ _ _ _ _ _ _ args _ ir _ hf _ _ _ _ _ _ ih =>
    have hP := initFuncIRState_rodata hf (args.toList.map ir.vregs) ir.mem
      (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes
    exact ⟨hP.1.trans ih.1, hP.2.1.trans ih.2.1, hP.2.2.symm ▸ ih.2.2⟩
  | @calleeTagWord _ _ _ _ _ _ _ _ args _ ir _ hf _ _ _ _ _ _ ih =>
    have hP := initFuncIRState_rodata hf (args.toList.map ir.vregs) ir.mem
      (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes
    exact ⟨hP.1.trans ih.1, hP.2.1.trans ih.2.1, hP.2.2.symm ▸ ih.2.2⟩
  | @resume _ _ _ _ _ dst _ args _ ir _ hf _ _ _ _ hrPre hFind hArgsSz hCall ih =>
    obtain ⟨hB, hBy, hM⟩ := ih
    obtain ⟨u, _, hFits, _, hu, hFu, _, _, _, hLo, hHi, preEnv, _, _, _, hMod, _, _, hRun, _⟩ :=
      reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg hCalAnc hBoxV (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hrPre
    obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨_, b, hb, hsSub⟩ := (reach_to_irReach hrPre.toReach).loc_in_prog
    obtain ⟨_, _, hB1, hBy1, hM1, _⟩ := call_resume_rodata_sound hWalk hLay hSpHi hProg
      (evalIRProgBlocks_rodata_sound hWalk hLay hSpHi hProg hRoBound hSysRo _) hu hFu hb
      (callsIn_call (hsSub _ (List.mem_cons_self ..))) (reach_stackPtr hrPre.toReach) hLo hHi hMod
      (by simpa only [stepSpillStmtWith] using hStep) hFind
      (.callee (reach_to_irReach hrPre.toReach) hFind hArgsSz) hB hBy hM (by rw [hCall]; rfl)
      (hFits.enter (i := 0) rfl hFind)
    exact ⟨hB1, hBy1, hM1⟩
  | @resumeTagWord _ _ _ _ _ tW wW _ args _ ir _ hf _ _ _ _ _ hrPre hFind hArgsSz hCall ih =>
    obtain ⟨hB, hBy, hM⟩ := ih
    obtain ⟨u, _, hFits, _, hu, hFu, _, _, _, hLo, hHi, preEnv, _, _, _, hMod, _, _, hRun, _⟩ :=
      reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg hCalAnc hBoxV (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hrPre
    obtain ⟨_, hStepT, _⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨_, _, hStep, _, _⟩ := stepSpillStmtWith_callTagWord_inv hStepT
    obtain ⟨_, b, hb, hsSub⟩ := (reach_to_irReach hrPre.toReach).loc_in_prog
    obtain ⟨_, _, hB1, hBy1, hM1, _⟩ := call_resume_rodata_sound hWalk hLay hSpHi hProg
      (evalIRProgBlocks_rodata_sound hWalk hLay hSpHi hProg hRoBound hSysRo _) hu hFu hb
      (callsIn_callTagWord (hsSub _ (List.mem_cons_self ..))) (reach_stackPtr hrPre.toReach) hLo hHi hMod
      (by simpa only [stepSpillStmtWith] using hStep) hFind
      (.calleeTagWord (reach_to_irReach hrPre.toReach) hFind hArgsSz) hB hBy hM (by rw [hCall]; rfl)
      (hFits.enter (i := 0) rfl hFind)
    exact ⟨hB1, hBy1, hM1⟩
  | @jump _ _ _ _ _ _ _ _ b _ ir1 _ _ args tb hrPre hb hSteps ht hTgt _ ih =>
    obtain ⟨hB, hBy, hM⟩ := ih
    obtain ⟨u, fcert', hRoom, hd, hu, hFu, _, _, hHas, hLo, hHi, bEnv, hBlkEnv, hMod, _, _⟩ :=
      reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg hCalAnc hBoxV (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hrPre
    have hFuncChk := checkSpillProgWith_at hProg hd hu hFu hHas
    obtain ⟨_, exitSt, hRun, _, _⟩ := checkSpillBlockWith_at hFuncChk hb hBlkEnv
    obtain ⟨fuel, hEv⟩ := hSteps.toEval
    have node := node_of_has hFu hHas
    have hFits := (hRoom.block (checkSpillProgWith_allocFacts hProg) node hb).1
    have ⟨hB1, hBy1, hM1⟩ := evalIRProgStmts_rodata_step hWalk hLay hSpHi hProg hRoBound hSysRo
      (evalIRProgBlocks_rodata_sound hWalk hLay hSpHi hProg hRoBound hSysRo fuel) hu hFu
      (List.mem_of_find?_eq_some hb) (fun _ h => h) hLo hHi (reach_stackPtr hrPre.toReach)
      (.body (reach_to_irReach hrPre.toReach) hb) hRun hMod hB hBy hM hEv hFits
    have hP := bindParallelVals_rodata ir1 (tb.params.toList.zip (args.toList.map ir1.vregs))
    exact ⟨hP.1.trans hB1, hP.2.1.trans hBy1, hP.2.2.symm ▸ hM1⟩
/-- Frame safety for the reachable spill region alone, independent of any memory-access certificate. -/
theorem frameSafe_of_frameSpill {fcert p ec hs} {x : Input}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp) :
    FrameSafe p ec hs x := by
  intro f fc d saved loc ir env hr
  have hd := Nat.lt_of_le_of_lt (reach_depth_bound hLay hr) (checkFrameLayout_max hLay).1
  obtain ⟨hNW, hLo, hHi, _, hDisj⟩ := reach_frame_disjoint hLay hCert hSpLo hSpHi hr
  exact ⟨reach_stackPtr hr, hd, hNW, hLo, hHi, hPrivEq.symm ▸ reach_inFrameSpill_mem_private hLay hr, hDisj⟩

/-- Call-graph-exact + ancestor/written-tracked spill-interval + `.rodataLoad` + account-walk discharge
    combining `RuntimeFrameSafety` + `SpillReachability`: simultaneously discharges `AccessSafe` (over `ReachD`)
    and `FrameSafe` (over `Reach`) for multi-depth helpers, sibling-overlapping slots, and walk loops. -/
theorem reach_access_disjoint_frameSpills_walk {fcert scert p ec hs} {x : Input}
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (hMir : RodataMirror x.initMem x.rodataBase p.rodata)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSysRo : SyscallRodataOk scert p x) :
    AccessSafe p ec hs x ∧ FrameSafe p ec hs x := by
  have hMaxF := (checkFrameLayout_max hLay).2
  have hFSub : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
      ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a :=
    fun _ _ _ _ _ _ _ hr a ha => hPrivEq.symm ▸ reach_inFrameSpill_mem_private hLay hr a ha
  have hCalAnc := calAncDisjoint_frame scert hLay hCert hSpLo hSpHi
  have hBoxV := boxOpsValid_frame scert hLay hCert hSpLo hSpHi hPrivEq
  refine ⟨?_, ?_⟩
  · intro f fc d saved D s ss ir env hr
    obtain ⟨u, _, _, hd, hu, _, hCU, hSav, _, hLo, hHi, preEnv, w, _, _, hMod, hW, hSafe, hRun, _⟩ :=
      reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg hCalAnc hBoxV (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hr
    obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
    have hSz : ∀ sz : MemSize, rodataStride sz = memSizeNat sz := fun | .b1 | .b2 | .b4 | .b8 => rfl
    have hStr : ∀ sz : MemSize, 0 < rodataStride sz := fun sz => by
      cases sz
      all_goals decide
    have hSp := reach_stackPtr hr.toReach
    have hDSub : ∀ a, D a → frameSpillPrivate p fcert ec hs x.initStackSp a := fun a hD =>
      hPrivEq ▸ ReachD.dirty_subset_private hFSub hr a hD
    have hFSNotBox : ∀ lo hi o, ValCallerBoxSafe saved D
        (spillFrameSlotRange lo hi scert.frameLo f.stackAllocBytes o) (ir.stackPtr + signExt16 o) := fun lo hi o => by
      apply valCallerBoxSafe_of_not_box
      dsimp only [spillFrameSlotRange]
      split
      all_goals rfl
    have below : ∀ sz d idx roOff n, s = .rodataLoad sz d idx roOff n →
        ir.rodataBase = x.rodataBase ∧ ir.rodataBytes = p.rodata ∧
        loadBytes ir.mem (rodataAddr x.rodataBase sz roOff (ir.vregs idx)) sz =
          rodataLoadVal p.rodata sz roOff n (ir.vregs idx) ∧
        ∀ k < memSizeNat sz,
          (rodataAddr x.rodataBase sz roOff (ir.vregs idx) + UInt64.ofNat k).toNat < STACK_MEM_LO.toNat := by
      intro sz d idx roOff n e
      subst e
      have hAcc := (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1
      replace hAcc := or_right hAcc (by
        unfold regionAccess
        cases scert.allocLo
        all_goals exact Bool.false_ne_true)
      simp only [checkSpillAccessFrame, decide_eq_true_eq] at hAcc
      obtain ⟨_, hIdxHi, hFit⟩ := hAcc
      have hRange := with_envModels_reg_val hMod idx fun _ hIdxReg => valModelsOpt_range hIdxReg
      have hIdxLt : (ir.vregs idx).toNat < n := by omega
      obtain ⟨hBase, hBytes, hMirCur⟩ :=
        reach_rodata_mirror walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero hMir hRoBound hSysRo hr
      refine ⟨hBase, hBytes, rodataLoad_mem_eq_of_mirror ir.mem x.rodataBase p.rodata sz roOff n
        (ir.vregs idx) hMirCur hIdxLt hFit, fun k hk => ?_⟩
      have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
      have hkS : k < rodataStride sz := hSz sz ▸ hk
      have hMul : (ir.vregs idx).toNat * rodataStride sz + k < n * rodataStride sz := by
        have h1 : ((ir.vregs idx).toNat + 1) * rodataStride sz ≤ n * rodataStride sz :=
          Nat.mul_le_mul_right _ hIdxLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hScaled : rodataScaled sz (ir.vregs idx) = (ir.vregs idx) * UInt64.ofNat (rodataStride sz) := by
        cases sz with
        | b1 => simp [rodataScaled, rodataStride]
        | b2 =>
          show ir.vregs idx <<< 1 = ir.vregs idx * 2
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul, Nat.shiftLeft_eq]
          rfl
        | b4 =>
          show ir.vregs idx <<< 2 = ir.vregs idx * 4
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul, Nat.shiftLeft_eq]
          rfl
        | b8 =>
          show ir.vregs idx <<< 3 = ir.vregs idx * 8
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul, Nat.shiftLeft_eq]
          rfl
      have hRo : UInt64.ofNat roOff.toNat = roOff.toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofNat', UInt32.toNat_toUInt64]
        exact Nat.mod_eq_of_lt (Nat.lt_trans roOff.toNat_lt (by decide))
      have hAddrEq : rodataAddr x.rodataBase sz roOff (ir.vregs idx) + UInt64.ofNat k =
          x.rodataBase + UInt64.ofNat (roOff.toNat + (ir.vregs idx).toNat * rodataStride sz + k) := by
        rw [rodataAddr, hScaled, UInt64.ofNat_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, hRo]
        ac_rfl
      have hAddrNat : (rodataAddr x.rodataBase sz roOff (ir.vregs idx) + UInt64.ofNat k).toNat =
          x.rodataBase.toNat + (roOff.toNat + (ir.vregs idx).toNat * rodataStride sz + k) := by
        rw [hAddrEq, UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (show roOff.toNat + (ir.vregs idx).toNat * rodataStride sz + k < 2 ^ 64 by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    refine stmtAccessSafe_of_keeps hLo hHi hMod (fun al => stepSpillStmtWith_keeps hStep
      ((checkSpillProgWith_floor hProg).trans al)) ?spills ?rodata
    case rodata =>
      intro sz d idx o n e
      obtain ⟨hBase, _, _, hBelow⟩ := below _ _ _ _ _ e
      rw [hBase]
      intro k hk
      have cell : STACK_MEM_LO.toNat ≤ stackCell.toNat := by decide
      exact Nat.lt_of_lt_of_le (hBelow k hk) cell
    have framesBelow : ∀ lo, scert.allocLo = some lo → ∀ a, frameSpillPrivate p fcert ec hs x.initStackSp a →
        STACK_MEM_LO.toNat ≤ a.toNat ∧ (a.toNat : Int) < 0x200001000 + lo := by
      intro lo eq a hIn
      have frames := (checkSpillProgWith_floorAt hProg eq).2.2.2
      have inside := frameSpillPrivate_bounds hMaxF hCert hSpLo hSpHi hIn
      exact ⟨inside.1, by omega⟩
    by_cases hR : regionAccess scert.allocLo
        (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1
        (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).2 preEnv s = true
    · obtain ⟨lo, eq, apart⟩ := regionAccess_apart hLo hHi hMod hR
      obtain ⟨low, top⟩ := checkSpillProgWith_floorRange hProg lo eq
      refine apart _ top (fun a ha => ?_) low
      have mine : frameSpillPrivate p fcert ec hs x.initStackSp a := by
        split at ha
        · exact hPrivEq ▸ reach_activeAndSaved_private hFSub hr.toReach a ha
        · exact hDSub a ha
      have inside := framesBelow lo eq a mine
      have lo_ : STACK_MEM_LO.toNat = 8589934592 := rfl
      exact ⟨inside.2, Or.inr (by omega)⟩
    cases s with
    | alloc _ _ =>
      exact alloc_apart hProg hStep fun lo eq a hD => (framesBelow lo eq a (hDSub a hD)).2
    | load sz _ b o =>
      exact with_envModels_reg_val hMod b fun _ hReg =>
        let hD := spillAccessOkFrameRel_disjoint_dirty hMaxF hCert hSpLo hSpHi hd hu hSp hDSub hW
          (hStr sz) hLo hHi (shiftAddrRange_sound_opt hLo hHi hReg)
          (valCallerBoxSafe_shift hReg (hSafe.1 b))
          (or_right (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1 hR)
        fun k hk => hD k (hSz sz ▸ hk)
    | store sz b o _ | storeImm sz b o _ =>
      exact with_envModels_reg_val hMod b fun _ hReg =>
        let hD := spillAccessOkFrameRel_disjoint_anc hMaxF hCert hSpLo hSpHi (frame_depth hProg) hd hSp hCU hSav
          (hStr sz) hLo hHi (shiftAddrRange_sound_opt hLo hHi hReg)
          (valCallerBoxSafe_shift hReg (hSafe.1 b))
          (or_right (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1 hR)
        fun k hk => hD k (hSz sz ▸ hk)
    | loadStack sz _ o =>
      have hD := spillAccessOkFrameRel_disjoint_dirty hMaxF hCert hSpLo hSpHi hd hu hSp hDSub hW
        (hStr sz) hLo hHi (frameSlotRange_sound_opt (walk? := walk?) (k := 0) hLo hHi hMod.1)
        (hFSNotBox _ _ o)
        (or_right (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1 hR)
      exact fun k hk => hD k (hSz sz ▸ hk)
    | storeStack sz o _ | storeStackImm sz o _ =>
      have hD := spillAccessOkFrameRel_disjoint_anc hMaxF hCert hSpLo hSpHi (frame_depth hProg) hd hSp hCU hSav
        (hStr sz) hLo hHi (frameSlotRange_sound_opt (walk? := walk?) (k := 0) hLo hHi hMod.1)
        (hFSNotBox _ _ o)
        (or_right (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) hStep).2.1 hR)
      exact fun k hk => hD k (hSz sz ▸ hk)
    | rodataLoad sz _ idx roOff n =>
      obtain ⟨hBase, hBytes, hEq, hBelow⟩ := below _ _ _ _ _ rfl
      simp only [stmtMemDisjointFromSpills, stmtIsStore, Bool.false_eq_true, ↓reduceIte]
      rw [hBase, hBytes]
      refine ⟨fun k hk hIn => ?_, hEq⟩
      have := (frameSpillPrivate_subset_backendPrivate hMaxF hCert hSpLo hSpHi (hDSub _ hIn)).1
      have := hBelow k hk
      omega
    | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _
    | neg64 _ _ | cmp _ _ _ _ | stackAddr _ _ | syscall _ _ _ | call _ _ _
  | callTagWord _ _ _ _ => trivial
  · exact frameSafe_of_frameSpill hLay hCert hSpLo hSpHi hPrivEq
/-- In an accepted program the header and the info array of a call to another program miss
both the stack cell and the private region; the array has at most 255 entries, is not at null and ends below the input. From the spill check alone: nothing is asked
about what the call reads. -/
theorem reach_invoke_header {fcert scert p ec hs} {x : Input}
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    {f fc d saved D dst args ss ir env}
    (hr : ReachD p ec hs x f fc d saved D (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir env)
    (alloc : p.allocates = true) :
    (∀ i < 56 * (evalCallArgs ir args).2.2.1.toNat, ∀ a, cellOf p a →
        a ≠ (evalCallArgs ir args).2.1 + UInt64.ofNat i) ∧
      (∀ i < 40, ∀ a, cellOf p a → a ≠ (evalCallArgs ir args).1 + UInt64.ofNat i) ∧
      (∀ i < 40, ¬ x.privateRegion ((evalCallArgs ir args).1 + UInt64.ofNat i)) ∧
      (∀ i < 56 * (evalCallArgs ir args).2.2.1.toNat,
        ¬ x.privateRegion ((evalCallArgs ir args).2.1 + UInt64.ofNat i)) ∧
      ((evalCallArgs ir args).2.2.1.toNat = 0 ∨ (evalCallArgs ir args).2.2.1.toNat ≤ 255 ∧
        0 < (evalCallArgs ir args).2.1.toNat ∧
        (evalCallArgs ir args).2.1.toNat + 56 * (evalCallArgs ir args).2.2.1.toNat ≤ ACC_MEM_LO.toNat) := by
  have hMaxF := (checkFrameLayout_max hLay).2
  obtain ⟨u, _, _, _, _, _, _, _, _, _, hHi, preEnv, _, _, _, hMod, _, _, hRun, _⟩ :=
    reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg
      (calAncDisjoint_frame scert hLay hCert hSpLo hSpHi)
      (boxOpsValid_frame scert hLay hCert hSpLo hSpHi hPrivEq)
      (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hr
  obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
  have some : scert.allocLo.isSome = true := (checkSpillProgWith_floor hProg).trans alloc
  obtain ⟨infos, header, buffered⟩ := invoke_header_of_keeps (ir := ir) (frameLo := scert.frameLo) hHi (regs_of_env hMod)
    (stepSpillStmtWith_syscall_keeps hStep (by decide) some)
  have ok := stepSpillStmtWith_syscall_invoke hStep some
  simp only [invokeArgsOk, Bool.and_eq_true] at ok
  obtain ⟨buffer, region⟩ := ok
  have array : (∀ i < 56 * (evalCallArgs ir args).2.2.1.toNat,
        ¬ x.privateRegion ((evalCallArgs ir args).2.1 + UInt64.ofNat i)) ∧
      ((evalCallArgs ir args).2.2.1.toNat = 0 ∨ (evalCallArgs ir args).2.2.1.toNat ≤ 255 ∧
        0 < (evalCallArgs ir args).2.1.toNat ∧
        (evalCallArgs ir args).2.1.toNat + 56 * (evalCallArgs ir args).2.2.1.toNat ≤ ACC_MEM_LO.toNat) := by
    by_cases empty : (evalCallArgs ir args).2.2.1.toNat = 0
    · exact ⟨fun i hi => by omega, .inl empty⟩
    obtain ⟨n, le, few, span, plain⟩ := buffered.resolve_left empty
    rw [Bool.or_eq_true] at region
    rcases region with none_ | region
    · have eq := beq_iff_eq.mp none_
      cases ha : args[2]? with
      | none =>
        have : ¬ 2 < args.size := fun lt => by rw [Array.getElem?_eq_getElem lt] at ha; cases ha
        refine absurd ?_ empty
        show (if h : 2 < args.size then ir.vregs args[2] else 0).toNat = 0
        rw [dite_eq_right this]
        rfl
      | some r =>
        have lt : 2 < args.size := (Array.getElem?_eq_some_iff.mp ha).1
        have at_ : args[2] = r := (Array.getElem?_eq_some_iff.mp ha).2
        rw [ha] at eq
        simp only [Option.map_some, Option.getD_some] at eq
        have model : (preEnv.get r).Models (ir.stackPtr.toNat : Int) scert.frameLo (ir.vregs r) :=
          (regs_of_env hMod r).resolve_right fun op => op.2.1 _ eq
        rw [eq] at model
        refine absurd ?_ empty
        show (if h : 2 < args.size then ir.vregs args[2] else 0).toNat = 0
        rw [dite_eq_left lt, at_, show ir.vregs r = 0 from model]
        rfl
    cases ha : args[1]? with
    | none =>
      rw [ha] at region
      simp [spillAddr] at region
    | some r =>
      rw [ha] at region span plain
      simp only [Option.map_some, Option.getD_some] at region span plain
      have at_ : (evalCallArgs ir args).2.1 = ir.vregs r := by
        have lt : 1 < args.size := (Array.getElem?_eq_some_iff.mp ha).1
        have eq : args[1] = r := (Array.getElem?_eq_some_iff.mp ha).2
        show (if h : 1 < args.size then ir.vregs args[1] else 0) = ir.vregs r
        rw [dite_eq_left lt, eq]
      rw [at_] at plain ⊢
      cases hv : spillAddr (preEnv.get r)
      all_goals rw [hv] at region
      all_goals try exact Bool.noConfusion region
      rename_i bl bh l h
      dsimp only at region
      unfold cellSpan at span
      rw [Bool.and_eq_true] at span
      have writable := span.1
      unfold spillAccessOk at writable
      rw [Bool.and_eq_true] at writable
      have writable := writable.1
      have hM := plain
      unfold SpillVal.Models at hM
      rw [hv] at hM
      dsimp only at hM
      cases eq : scert.allocLo with
      | none => rw [eq] at region; cases region
      | some lo =>
        rw [eq] at region
        simp only [Option.any_some, decide_eq_true_eq] at region
        simp only [spillWritable, hv, Bool.and_eq_true, decide_eq_true_eq] at writable
        have low := (checkSpillProgWith_floorRange hProg lo eq).1
        have frames := (checkSpillProgWith_floorAt hProg eq).2.2.2
        have accLo : ACC_MEM_LO.toNat = 17179869184 := by decide
        have fits : (ir.vregs r).toNat + 56 * n ≤ 17179869184 := by omega
        refine ⟨fun i hi inside => ?_, .inr ⟨by omega, by omega, by omega⟩⟩
        have small : i < 56 * n := by omega
        have below := frameSpillPrivate_bounds hMaxF hCert hSpLo hSpHi (hPrivEq ▸ inside)
        have hAdd : (ir.vregs r + UInt64.ofNat i).toNat = (ir.vregs r).toNat + i := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
          exact Nat.mod_eq_of_lt (by have := (ir.vregs r).toNat_lt; omega)
        omega
  refine ⟨fun i hi a ha => infos i hi a ha.2.1 ha.2.2, fun i hi a ha => header i hi a ha.2.1 ha.2.2,
    fun i hi inside => ?_, array.1, array.2⟩
  · cases ha : args[0]? with
    | none =>
      rw [ha] at buffer
      simp [spillAddr] at buffer
    | some r =>
      rw [ha] at buffer
      simp only [Option.map_some, Option.getD_some] at buffer
      rw [evalCallArgs_fst ir ha] at inside
      have span := (Bool.and_eq_true _ _ |>.mp (stepSpillStmtWith_syscall_keeps hStep (by decide) some)).1
      simp only [ha, Option.map_some, Option.getD_some] at span
      refine with_envModels_reg_val hMod r (P := False) fun k' hReg => ?_
      cases hv : spillAddr (preEnv.get r)
      all_goals rw [hv] at buffer
      all_goals try exact Bool.noConfusion buffer
      rename_i bl bh l h
      dsimp only at buffer
      rw [Bool.and_eq_true] at buffer
      obtain ⟨floor, writable⟩ := buffer
      have plain := plain_of_cellSpan hReg (by decide : 0 < 40) span
      have hM := plain
      unfold SpillVal.Models at hM
      rw [hv] at hM
      dsimp only at hM
      cases eq : scert.allocLo with
      | none => rw [eq] at floor; cases floor
      | some lo =>
        rw [eq] at floor
        simp only [Option.any_some, decide_eq_true_eq] at floor
        simp only [spillWritable, hv, Bool.and_eq_true, decide_eq_true_eq] at writable
        have low := (checkSpillProgWith_floorRange hProg lo eq).1
        have frames := (checkSpillProgWith_floorAt hProg eq).2.2.2
        have below := frameSpillPrivate_bounds hMaxF hCert hSpLo hSpHi (hPrivEq ▸ inside)
        have hAdd : (ir.vregs r + UInt64.ofNat i).toNat = (ir.vregs r).toNat + i := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
          exact Nat.mod_eq_of_lt (by have := (ir.vregs r).toNat_lt; omega)
        omega

/-- The header of a call is in a buffer of `alloc`, so its address is not null, which the runtime would refuse. -/
theorem reach_invoke_header_ne_zero {fcert scert p ec hs} {x : Input}
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    {f fc d saved D dst args ss ir env}
    (hr : ReachD p ec hs x f fc d saved D (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir env)
    (alloc : p.allocates = true) :
    (evalCallArgs ir args).1 ≠ 0 := by
  have hMaxF := (checkFrameLayout_max hLay).2
  obtain ⟨u, _, _, _, _, _, _, _, _, _, hHi, preEnv, _, _, _, hMod, _, _, hRun, _⟩ :=
    reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg
      (calAncDisjoint_frame scert hLay hCert hSpLo hSpHi)
      (boxOpsValid_frame scert hLay hCert hSpLo hSpHi hPrivEq)
      (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hr
  obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
  have some : scert.allocLo.isSome = true := (checkSpillProgWith_floor hProg).trans alloc
  have ok := stepSpillStmtWith_syscall_invoke hStep some
  simp only [invokeArgsOk, Bool.and_eq_true] at ok
  obtain ⟨buffer, _⟩ := ok
  intro zero
  cases ha : args[0]? with
  | none =>
    rw [ha] at buffer
    simp [spillAddr] at buffer
  | some r =>
    rw [ha] at buffer
    simp only [Option.map_some, Option.getD_some] at buffer
    have span := (Bool.and_eq_true _ _ |>.mp (stepSpillStmtWith_syscall_keeps hStep (by decide) some)).1
    simp only [ha, Option.map_some, Option.getD_some] at span
    refine with_envModels_reg_val hMod r (P := False) fun k' hReg => ?_
    have null : ir.vregs r = 0 := (evalCallArgs_fst ir ha).symm.trans zero
    cases hv : spillAddr (preEnv.get r)
    all_goals rw [hv] at buffer
    all_goals try exact Bool.noConfusion buffer
    rename_i bl bh l h
    dsimp only at buffer
    rw [Bool.and_eq_true] at buffer
    obtain ⟨floor, _⟩ := buffer
    have hM := plain_of_cellSpan hReg (by decide : 0 < 40) span
    unfold SpillVal.Models at hM
    rw [hv] at hM
    dsimp only at hM
    cases eq : scert.allocLo with
    | none => rw [eq] at floor; cases floor
    | some lo =>
      rw [eq] at floor
      simp only [Option.any_some, decide_eq_true_eq] at floor
      have low := (checkSpillProgWith_floorRange hProg lo eq).1
      rw [null] at hM
      have : ((0 : UInt64).toNat : Int) = 0 := rfl
      omega

/-- A host call of an accepted program leaves the stack cell alone, on any memory the machine may have. -/
theorem reach_syscall_keeps_cell {fcert scert p ec hs} {x : Input}
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    {f fc d saved D dst sym args ss ir env}
    (hr : ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env)
    {mem : UInt64 → UInt8} {rv : UInt64} {mem' : UInt64 → UInt8} {env' : Host}
    (hSys : CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) mem env = some (rv, mem', env')) :
    ∀ a, cellOf p a → mem' a = mem a := by
  intro a ha
  have hFSub : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
      ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a :=
    fun _ _ _ _ _ _ _ hr a ha => hPrivEq.symm ▸ reach_inFrameSpill_mem_private hLay hr a ha
  obtain ⟨u, _, _, _, _, _, _, _, _, _, hHi, preEnv, _, _, _, hMod, _, _, hRun, _⟩ :=
    reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg
      (calAncDisjoint_frame scert hLay hCert hSpLo hSpHi)
      (boxOpsValid_frame scert hLay hCert hSpLo hSpHi hPrivEq)
      (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hr
  obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
  have some : scert.allocLo.isSome = true := (checkSpillProgWith_floor hProg).trans ha.1
  exact syscall_keeps_of_env hHi hMod hStep some hSys a ha.2.1 ha.2.2
/-- What a memory call of an accepted program reads and writes, in a function without locals in its frame: no
spill slot of any frame, and no byte of the stack cell. -/
theorem reach_mem_apart {fcert scert p ec hs} {x : Input}
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    {f fc d saved D dst sym args ss ir env}
    (hr : ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env)
    (isMem : isMemSym sym = true) (clear : scert.allocLo.isSome = true ∨ f.stackAllocBytes = 0) :
    MemApart (fun a => x.privateRegion a ∨ stackCell.toNat ≤ a.toNat ∧ a.toNat < stackCell.toNat + 8) sym
      (evalCallArgs ir args) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMod, _, _, hRun, _⟩ :=
    reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg
      (calAncDisjoint_frame scert hLay hCert hSpLo hSpHi)
      (boxOpsValid_frame scert hLay hCert hSpLo hSpHi hPrivEq)
      (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hr
  obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
  have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine (step_mem_apart hMod hStep isMem clear).mono fun a bad => ?_
  rcases bad with priv | ⟨above, below⟩
  · rw [hPrivEq] at priv
    have inside := frameSpillPrivate_bounds (checkFrameLayout_max hLay).2 hCert hSpLo hSpHi priv
    exact ⟨by omega, fun lo eq => Or.inl (by have := (checkSpillProgWith_floorAt hProg eq).2.2.2; omega)⟩
  · exact ⟨by omega, fun _ _ => Or.inr above⟩
theorem checkSpillProgFrame_allocLo {fcert ec hs initStackSp cert p}
    (h : checkSpillProgFrame fcert ec hs initStackSp cert p = true) (allocates : p.allocates = true) :
    cert.allocLo.isSome = true :=
  (checkSpillProgWith_floor h).trans allocates
/-! ### What a pointer at a host call can read

The check that reads the arguments of the program address calls takes its input pointers from the spill
certificate: the certificate knows the walk cursors and the entry pointer of every function. -/

/-- The number a register holds, where the class says. -/
def classConst : SpillVal → Option Nat
  | .const c => some c.toNat
  | _ => none

private theorem classConst_sound {walk? : Option SpillWalkSpec} {k : Nat} {sp frameLo : Int} {v : SpillVal}
    {w : UInt64} {n : Nat} (hMod : ValModelsOpt walk? k sp frameLo v w) (h : classConst v = some n) :
    w.toNat = n := by
  cases v with
  | const c =>
    have models : w = c := by cases walk? <;> exact hMod
    exact models ▸ Option.some.inj h
  | _ => cases h

/-- The arguments of a host call, as the statement names them. -/
abbrev HostCall := Option VReg × String × Array VReg

private def hostCallOf (want : String → Bool) : Stmt → Option HostCall
  | .syscall dst sym args => if want sym then some (dst, sym, args) else none
  | _ => none

private def sitesOfStmts (step : SpillEnv × List (Int × Int) × Bool → Stmt →
      Option (SpillEnv × List (Int × Int) × Bool)) (want : String → Bool) :
    SpillEnv × List (Int × Int) × Bool → List Stmt → List (HostCall × SpillEnv)
  | _, [] => []
  | st, s :: rest =>
    (match hostCallOf want s with | some call => [(call, st.1)] | none => []) ++
    match step st s with | some next => sitesOfStmts step want next rest | none => []

/-- The host calls that `want` names, each with the classes the spill check has there, in every function. -/
def spillSites (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) (initStackSp : Int)
    (cert : SpillProgCert) (p : Program) (want : String → Bool) : List (HostCall × SpillEnv) :=
  (List.range (p.helpers.size + 1)).flatMap fun u =>
    match spillNode cert p u with
    | none => []
    | some (sfc, f) =>
      let bounds := nodeSpBounds initStackSp (depthsOfNode p fcert.maxDepth u)
      let ops := frameOps fcert ec hs cert p
      let named (b : Block) : Bool := b.stmts.toList.any fun s => (hostCallOf want s).isSome
      if !f.blocks.toList.any named then [] else
      let clean := computeWalkCleanBlocks ops cert u bounds.1 bounds.2 sfc f
      f.blocks.toList.flatMap fun b =>
        if named b then
          match lookupKey sfc.blocks b.id with
          | none => []
          | some start =>
            sitesOfStmts (stepSpillStmtWith ops cert u bounds.1 bounds.2 f.stackAllocBytes) want
              (start, blockWritten sfc b.id, !cert.useAccWalk || b.id ∈ clean) b.stmts.toList
        else []

private def minRoom : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: rest => min a (minRoom rest)

private theorem minRoom_le : ∀ {l : List Nat} {a : Nat}, a ∈ l → minRoom l ≤ a
  | [_], _, h => by
      obtain rfl := List.mem_singleton.mp h
      exact Nat.le_refl _
  | b :: c :: rest, a, h => by
      simp only [minRoom]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.min_le_left ..
      · exact Nat.le_trans (Nat.min_le_right ..) (minRoom_le h)

/-- How many input bytes the register `r` can read at the call: the least over the sites that look like it. -/
def siteRoom (sites : List (HostCall × SpillEnv)) (call : HostCall) (r : VReg) : Nat :=
  minRoom ((sites.filter fun site => site.1 == call).map fun site => farRoom (site.2.get r))

/-- The number the register `r` holds at the call: what every site that looks like it says. -/
def siteConst (sites : List (HostCall × SpillEnv)) (call : HostCall) (r : VReg) : Option Nat :=
  match (sites.filter fun site => site.1 == call).map fun site => classConst (site.2.get r) with
  | some n :: rest => if rest.all (· == some n) then some n else none
  | _ => none

private theorem siteConst_mem {sites : List (HostCall × SpillEnv)} {call : HostCall} {env : SpillEnv} {r : VReg}
    {n : Nat} (found : (call, env) ∈ sites) (h : siteConst sites call r = some n) :
    classConst (env.get r) = some n := by
  have mem : classConst (env.get r) ∈
      (sites.filter fun site => site.1 == call).map fun site => classConst (site.2.get r) :=
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨found, beq_self_eq_true _⟩, rfl⟩
  unfold siteConst at h
  split at h
  next m rest eq =>
    split at h
    case isFalse => cases h
    rename_i all
    obtain rfl := Option.some.inj h
    rw [eq] at mem
    rcases List.mem_cons.mp mem with e | tail
    · exact e
    · exact eq_of_beq (List.all_eq_true.mp all _ tail)
  next => cases h

private theorem mem_sitesOfStmts {step want dst sym args rest} (hWant : want sym = true) :
    ∀ {pre st mid} {run : SpillEnv × List (Int × Int) × Bool → List Stmt →
        Option (SpillEnv × List (Int × Int) × Bool)},
      (∀ st, run st [] = some st) → (∀ st s l, run st (s :: l) = (step st s).bind (run · l)) →
      run st pre = some mid →
      ((dst, sym, args), mid.1) ∈ sitesOfStmts step want st (pre ++ .syscall dst sym args :: rest)
  | [], st, mid, run, hNil, _, h => by
      rw [hNil] at h
      obtain rfl := Option.some.inj h
      simp only [List.nil_append, sitesOfStmts, hostCallOf, hWant, ite_true]
      exact List.mem_append_left _ (List.mem_singleton_self _)
  | s :: pre, st, mid, run, hNil, hCons, h => by
      rw [hCons] at h
      obtain ⟨next, first, more⟩ := Option.bind_eq_some_iff.mp h
      simp only [List.cons_append, sitesOfStmts, first]
      exact List.mem_append_right _ (mem_sitesOfStmts hWant hNil hCons more)

/-- At a host call that is reached, a register with room at its site points into the input, with that room. -/
theorem reach_site_facts {fcert scert p ec hs} {x : Input} {want : String → Bool}
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    {f fc d saved D dst sym args ss ir env}
    (hr : ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env)
    (hWant : want sym = true) (r : VReg) :
    (0 < siteRoom (spillSites fcert ec hs x.initStackSp.toNat scert p want) (dst, sym, args) r →
      ACC_MEM_LO.toNat ≤ (ir.vregs r).toNat ∧ (ir.vregs r).toNat +
        siteRoom (spillSites fcert ec hs x.initStackSp.toNat scert p want) (dst, sym, args) r ≤ 2 ^ 64) ∧
    ∀ n, siteConst (spillSites fcert ec hs x.initStackSp.toNat scert p want) (dst, sym, args) r = some n →
      (ir.vregs r).toNat = n := by
  obtain ⟨u, sfc, _, _, hu, hFu, _, _, hHas, _, _, env', w, clean, _, hMod, _, _, _, b, hb, pre, start, hAt, hStart,
      hPre⟩ :=
    reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg
      (calAncDisjoint_frame scert hLay hCert hSpLo hSpHi)
      (boxOpsValid_frame scert hLay hCert hSpLo hSpHi hPrivEq)
      (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hr
  have hNode : spillNode scert p u = some (sfc, f) := by
    rcases hHas with ⟨rfl, rfl⟩ | ⟨i, rfl, hGet, hLook⟩
    · have : f = p.entry := (Option.some.inj hFu).symm
      subst this
      rfl
    · simp only [spillNode, hGet, Option.bind_some, hLook, Option.map_some]
  have inRange : u ∈ List.range (p.helpers.size + 1) := by
    rcases hHas with ⟨rfl, _⟩ | ⟨i, rfl, hGet, _⟩
    · exact List.mem_range.mpr (by omega)
    · have := (Array.getElem?_eq_some_iff.mp hGet).1
      exact List.mem_range.mpr (by omega)
  have found : ((dst, sym, args), env') ∈ spillSites fcert ec hs x.initStackSp.toNat scert p want := by
    refine List.mem_flatMap.mpr ⟨u, inRange, ?_⟩
    simp only [hNode]
    have has : (b.stmts.toList.any fun s => (hostCallOf want s).isSome) = true := by
      rw [hAt]
      simp only [List.any_append, List.any_cons, hostCallOf, hWant, ite_true, Option.isSome_some, Bool.true_or,
        Bool.or_true]
    have any : (f.blocks.toList.any fun b => b.stmts.toList.any fun s => (hostCallOf want s).isSome) = true :=
      List.any_eq_true.mpr ⟨b, hb, has⟩
    simp only [any, Bool.not_true, Bool.false_eq_true, ite_false]
    refine List.mem_flatMap.mpr ⟨b, hb, ?_⟩
    simp only [has, ite_true, hStart]
    rw [hAt]
    exact mem_sitesOfStmts hWant (run := runSpillStmtsWith (frameOps fcert ec hs scert p) scert u _ _ f.stackAllocBytes)
      (fun _ => rfl) (fun _ _ _ => rfl) hPre
  have models : ∃ k, ValModelsOpt walk? k (ir.stackPtr.toNat : Int) scert.frameLo (env'.get r) (ir.vregs r) := by
    cases walk? with
    | none => exact ⟨0, hMod.2 r⟩
    | some ws =>
      obtain ⟨_, _, _, k, _, _, hRegs⟩ := hMod
      exact ⟨k, hRegs r⟩
  obtain ⟨k, model⟩ := models
  refine ⟨fun pos => ?_, fun n h => classConst_sound model (siteConst_mem found h)⟩
  have le : siteRoom (spillSites fcert ec hs x.initStackSp.toNat scert p want) (dst, sym, args) r ≤
      farRoom (env'.get r) := by
    refine minRoom_le (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨found, ?_⟩, rfl⟩)
    exact beq_self_eq_true _
  have := farRoom_sound model (Nat.lt_of_lt_of_le pos le)
  omega

/-- The buffers of an accepted program with `alloc` lie between the frames and the stack cell, and every spill slot
lies below them. -/
theorem reach_alloc_inside {fcert scert p ec hs} {x : Input}
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (hAlloc : scert.allocLo.isSome = true) :
    AllocBound.frameTop fcert.maxDepth ≤ stackCell.toNat ∧
    (∀ a, frameSpillPrivate p fcert ec hs x.initStackSp a → a.toNat < AllocBound.frameTop fcert.maxDepth) ∧
    ∀ f fc d saved D dst size ss ir env,
      ReachD p ec hs x f fc d saved D (.stmts (.alloc dst size :: ss)) ir env →
      AllocBound.frameTop fcert.maxDepth ≤
          (stackCell - evalBinImm .add64 (loadBytes ir.mem stackCell .b8) size).toNat ∧
        (stackCell - evalBinImm .add64 (loadBytes ir.mem stackCell .b8) size).toNat + size.toInt.toNat ≤
          stackCell.toNat := by
  have hMaxF := (checkFrameLayout_max hLay).2
  obtain ⟨lo, eq⟩ := Option.isSome_iff_exists.mp hAlloc
  have at_ := checkSpillProgWith_floorAt hProg eq
  have facts := checkSpillProgWith_allocFacts hProg lo eq
  have top := (AllocBound.verify_parts (facts.1)).1
  have cell : stackCell.toNat = 8590196728 := by decide
  have floor : (AllocBound.floorTop fcert.maxDepth : Int) = 0x200001000 + lo := by
    have unfolded : AllocBound.floorTop fcert.maxDepth = 0x200000000 + 4096 * (max fcert.maxDepth 32 + 1) := rfl
    have := facts.2.1
    omega
  have mono := frameTop_le_floorTop fcert.maxDepth
  refine ⟨by omega, fun a hIn => ?_, fun f fc d saved D dst size ss ir env hr => ?_⟩
  · have := (frameSpillPrivate_bounds hMaxF hCert hSpLo hSpHi hIn).2
    have := checkSpillProgWith_framesTop hProg eq
    omega
  · obtain ⟨u, _, fits, _⟩ :=
      reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg
        (calAncDisjoint_frame scert hLay hCert hSpLo hSpHi)
        (boxOpsValid_frame scert hLay hCert hSpLo hSpHi hPrivEq)
      (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hr
    obtain ⟨ok, fit⟩ := fits hAlloc
    have nonneg : 0 ≤ size.toInt := by
      rw [List.all_cons, Bool.and_eq_true] at ok
      simpa [AllocBound.stmtOk] using ok.1
    simp only [bytesOf, AllocBound.stmtsBytes, AllocBound.stmtBytes, AllocBound.room] at fit
    have taken : AllocBound.taken ir.mem = (loadBytes ir.mem stackCell .b8).toNat := rfl
    have ext : (signExt32 size).toNat = size.toInt.toNat := by
      have hi : size.toInt ≤ 2147483647 := size.toInt_le
      have e : size.toInt = (size.toInt.toNat : Int) := by omega
      unfold signExt32
      rw [e]
      change (size.toInt.toNat % 2 ^ 64) = size.toInt.toNat
      exact Nat.mod_eq_of_lt (by omega)
    have value : evalBinImm .add64 (loadBytes ir.mem stackCell .b8) size =
        loadBytes ir.mem stackCell .b8 + signExt32 size := rfl
    have bound : (loadBytes ir.mem stackCell .b8).toNat + (signExt32 size).toNat ≤
        stackCell.toNat - AllocBound.floorTop fcert.maxDepth := by omega
    have sum : (loadBytes ir.mem stackCell .b8 + signExt32 size).toNat =
        (loadBytes ir.mem stackCell .b8).toNat + (signExt32 size).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have diff : (stackCell - (loadBytes ir.mem stackCell .b8 + signExt32 size)).toNat =
        stackCell.toNat - ((loadBytes ir.mem stackCell .b8).toNat + (signExt32 size).toNat) := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), sum]
    rw [value, diff]
    omega
/-- A clock or rent call of an accepted program with `alloc` writes in the stack region, below the cell, and in no
active or saved spill. -/
theorem reach_syscall_writes_apart {fcert scert p ec hs} {x : Input}
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (hAlloc : scert.allocLo.isSome = true)
    {f fc d saved D dst sym args ss ir env n}
    (hr : ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env)
    (len : sysvarSlotBytes? sym = some n) :
    STACK_MEM_LO.toNat ≤ (evalCallArgs ir args).1.toNat ∧
    (evalCallArgs ir args).1.toNat + n ≤ stackCell.toNat ∧
    ∀ k < n, ¬ ActiveAndSaved fc ir.stackPtr saved ((evalCallArgs ir args).1 + UInt64.ofNat k) := by
  have hMaxF := (checkFrameLayout_max hLay).2
  have hFSub : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
      ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a :=
    fun _ _ _ _ _ _ _ hr a ha => hPrivEq.symm ▸ reach_inFrameSpill_mem_private hLay hr a ha
  obtain ⟨u, _, _, hd, _, _, hCU, hSav, _, hLo, hHi, preEnv, w, _, _, hMod, _, _, hRun, _⟩ :=
    reach_spill_models_with walk? hWalk hLay hCert hSpLo hSpHi hProg
      (calAncDisjoint_frame scert hLay hCert hSpLo hSpHi)
      (boxOpsValid_frame scert hLay hCert hSpLo hSpHi hPrivEq)
      (privRegion_frame hLay hCert hSpLo hSpHi hProg hPrivEq) hInit hZero hr
  obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
  have hSp := reach_stackPtr hr.toReach
  have hKeeps := stepSpillStmtWith_syscall_keeps hStep (not_mem_of_slot len) hAlloc
  have hHost := stepSpillStmtWith_syscall_host hStep (not_mem_of_slot len) hAlloc len
  simp only [frameOps, frameOpsWith, frameIntervals] at hHost
  have pos : 0 < n ∧ n ≤ 40 ∧ ∀ (spHi : Int) (e : SpillEnv), syscallKeepsCell spHi e sym args = true →
      cellSpan spHi ((args[0]?.map e.get).getD .unknown) n = true := by
    unfold sysvarSlotBytes? at len
    split at len
    case isTrue h =>
      cases len
      rw [beq_iff_eq] at h
      subst h
      exact ⟨by decide, by decide, fun _ _ h => h⟩
    case isFalse =>
      split at len
      case isFalse => cases len
      case isTrue h =>
        cases len
        rw [beq_iff_eq] at h
        subst h
        exact ⟨by decide, by decide, fun _ _ h => h⟩
  have hSpan := pos.2.2 _ _ hKeeps
  cases ha : args[0]? with
  | none =>
    rw [ha] at hHost
    exact Bool.noConfusion hHost
  | some r =>
    rw [ha] at hHost hSpan
    simp only [Option.map_some, Option.getD_some] at hHost hSpan
    have hPtr := evalCallArgs_fst ir ha
    rw [hPtr]
    have lo_ : STACK_MEM_LO.toNat = 8589934592 := rfl
    have cell : stackCell.toNat = 8590196728 := by decide
    have hTop : regionTop = 258040 := rfl
    refine with_envModels_reg_val hMod r fun k' hReg => ?_
    have plain := plain_of_cellSpan hReg pos.1 hSpan
    have hBelow := (Bool.and_eq_true _ _ |>.mp hSpan).2
    unfold sysvarPtrOk at hHost
    unfold spillBelowCell at hBelow
    have hM := plain
    unfold SpillVal.Models at hM
    have buffer : ∀ lo : Int, scert.allocLo = some lo → 0x200001000 + lo ≤ ((ir.vregs r).toNat : Int) →
        (ir.vregs r).toNat + n ≤ stackCell.toNat →
        STACK_MEM_LO.toNat ≤ (ir.vregs r).toNat ∧ (ir.vregs r).toNat + n ≤ stackCell.toNat ∧
        ∀ k < n, ¬ ActiveAndSaved fc ir.stackPtr saved (ir.vregs r + UInt64.ofNat k) := by
      intro lo eq above below
      have low := (checkSpillProgWith_floorRange hProg lo eq).1
      have frames := (checkSpillProgWith_floorAt hProg eq).2.2.2
      refine ⟨by omega, below, fun k hk hAct => ?_⟩
      have inside := frameSpillPrivate_bounds hMaxF hCert hSpLo hSpHi
        (hPrivEq ▸ reach_activeAndSaved_private hFSub hr.toReach _ hAct)
      have hAdd : (ir.vregs r + UInt64.ofNat k).toNat = (ir.vregs r).toNat + k := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    cases hv : spillAddr (preEnv.get r)
    all_goals rw [hv] at hHost hBelow hM
    all_goals try exact Bool.noConfusion hHost
    case stackPtr bl bh l h =>
      dsimp only at hHost hBelow hM
      rw [decide_eq_true_eq] at hBelow
      have low : 0x200000000 ≤ (nodeSpBounds x.initStackSp.toNat (depthsOfNode p fcert.maxDepth u)).1 + l := by
        have ok := hHost
        unfold spillAccessOkFrameRel at ok
        rw [hv] at ok
        unfold spillAccessOkNonWalk at ok
        rw [hv] at ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        exact ok.2.1.1.2
      have away := spillAccessOkFrameRel_disjoint_anc (D := D) hMaxF hCert hSpLo hSpHi (frame_depth hProg) hd hSp hCU hSav pos.1 hLo hHi hReg
        (by cases hp : preEnv.get r
            all_goals try trivial
            rw [hp] at hv
            simp [spillAddr] at hv)
        hHost
      have at_ : (0x200000000 : Int) ≤ (ir.stackPtr.toNat : Int) + l := Int.le_trans low (Int.add_le_add_right hLo l)
      have ge : (ir.stackPtr.toNat : Int) + l ≤ ((ir.vregs r).toNat : Int) := by omega
      have le_ : ((ir.vregs r).toNat : Int) ≤ (ir.stackPtr.toNat : Int) + h := by omega
      have up : (ir.stackPtr.toNat : Int) + h + n ≤ 0x20003FFF8 :=
        Int.le_trans (Int.add_le_add_right (Int.add_le_add_right hHi h) n) hBelow
      exact ⟨by omega, by omega, away⟩
    case regionPtr bl bh l h =>
      dsimp only at hHost hM
      rw [Bool.and_eq_true] at hHost
      obtain ⟨floor, writable⟩ := hHost
      cases eq : scert.allocLo with
      | none => rw [eq] at floor; cases floor
      | some lo =>
        rw [eq] at floor
        simp only [Option.any_some, decide_eq_true_eq] at floor
        simp only [spillWritable, hv, Bool.and_eq_true, decide_eq_true_eq] at writable
        exact buffer lo eq (by omega) (by omega)
theorem reach_access_disjoint_frameSpills {fcert scert p ec hs} {x : Input}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata))
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (hMir : RodataMirror x.initMem x.rodataBase p.rodata)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSysRo : SyscallRodataOk scert p x)
    (hNoWalk : scert.useAccWalk = false := by decide) :
    AccessSafe p ec hs x ∧ FrameSafe p ec hs x :=
  reach_access_disjoint_frameSpills_walk none hNoWalk.symm hLay hCert hSpLo hSpHi hProg hPrivEq
    hInit hZero hMir hRoBound hSysRo
theorem initEntry_models {p : Program} {x : Input} {sp frameLo : Int} {r0 : VReg} {v : SpillVal}
    (hParams : p.entry.params = #[r0]) (hSp : (x.initStackSp.toNat : Int) = sp) (hPtr : v.Models sp frameLo x.ptr) :
    SpillEnvModels sp frameLo { entries := [(r0, v)] }
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) := by
  refine ⟨by simp [initFuncIRState, bindParallelVals_stackPtr, hSp], fun r => ?_⟩
  by_cases hr : r = r0
  · subst hr
    simpa [initFuncIRState, hParams, bindParallelVals, IRState.setVReg, SpillEnv.get, SpillEnv.getList] using hPtr
  · simp [SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hr), SpillVal.Models, spillAddr]
theorem initEntry_models_walk {p : Program} {x : Input} {sp frameLo : Int} {r0 : VReg} {v : SpillVal}
    (walk? : Option SpillWalkSpec)
    (hMem : ∀ ws, walk? = some ws → ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → x.initMem a = ws.initMem a)
    (hNo : v.isWalk = false)
    (hParams : p.entry.params = #[r0]) (hSp : (x.initStackSp.toNat : Int) = sp) (hPtr : v.Models sp frameLo x.ptr) :
    SpillEnvModels sp frameLo { entries := [(r0, v)] }
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk? := by
  cases walk? with
  | none => exact initEntry_models hParams hSp hPtr
  | some ws =>
    refine ⟨by simp [initFuncIRState, bindParallelVals_stackPtr, hSp],
      fun _ a ha => (initFuncIRState_rodata ..).2.2 ▸ hMem ws rfl a ha.ge_accLo,
      And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)),
      0, trivial, Nat.zero_le _, fun r => ?_⟩
    by_cases hr : r = r0
    · subst hr
      simpa [initFuncIRState, hParams, bindParallelVals, IRState.setVReg, SpillEnv.get, SpillEnv.getList]
        using modelsWalk_of_models hNo hPtr
    · simp [SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hr), SpillVal.ModelsWalk,
        SpillVal.Models, spillAddr]
/-! ### 4. Multi-Block, Multi-Function Witness & Negative Rejection -/
def spillWitnessProg : Program :=
  { entry := { name := "entry", params := #[0], stackAllocBytes := 32, nextVReg := 6,
               blocks := #[{ id := 0, stmts := #[.constImm 1 16, .binOp .add64 2 0 1, .load .b8 3 0 0],
                             term := .br 3 1 #[2] 1 #[0] },
                           { id := 1, params := #[4], stmts := #[.store .b8 4 0 1, .call (some 5) "helper" #[4]],
                             term := .ret 5 }] },
    helpers := #[{ name := "helper", labelPrefix := "helper", isEntry := false, params := #[10], stackAllocBytes := 16,
                   nextVReg := 16, blocks := #[
                     { id := 0, stmts := #[.load .b8 11 10 0, .storeImm .b8 10 8 7], term := .br 11 1 #[10] 2 #[10] },
                     { id := 1, params := #[12], stmts := #[.store .b8 12 0 11, .constImm 13 1], term := .ret 13 },
                     { id := 2, params := #[14], stmts := #[.constImm 15 0], term := .ret 15 }] }], rodata := .empty }
def spillWitnessFrameCert : FrameLayoutCert :=
  { maxDepth := 1, maxFrameBytes := 64, entryRank := 1, helperRanks := [("helper", 0)] }
def spillWitnessCert : SpillProgCert :=
  ⟨0x300000000, ⟨[(0, ⟨[(0, .inputPtr 0 0)], [], [], []⟩), (1, ⟨[(4, .inputPtr 0 16), (1, .const 16)], [], [], []⟩)],
    ⟨#[0], ⟨[(0, .inputPtr 0 0)], [], [], []⟩, .range 0 1, [], [], false, false, .unknown, .unknown⟩,
    [], [], [], [], false, [], [], [], []⟩,
   [("helper", ⟨[(0, ⟨[(10, .inputPtr 0 16)], [], [], []⟩), (1, ⟨[(12, .inputPtr 0 16)], [], [], []⟩),
      (2, ⟨[(14, .inputPtr 0 16)], [], [], []⟩)],
      ⟨#[10], ⟨[(10, .inputPtr 0 16)], [], [], []⟩, .range 0 1, [], [], false, false, .unknown, .unknown⟩,
      [], [], [], [], false, [], [], [], []⟩)], false, none, ⟨#[], []⟩⟩
/-- 1-line static discharge of `RuntimeAdmissibility.access` for `spillWitnessProg` via `decide`. -/
theorem spillWitness_access (ec : FuncCert) (hs : List FuncCert) (mem : UInt64 → UInt8) (host : Host)
    (hCert : checkCertFrames spillWitnessFrameCert ec hs = true) :
    AccessSafe spillWitnessProg ec hs (witnessInput mem host) := by
  have hLay : checkFrameLayout spillWitnessFrameCert spillWitnessProg = true := by decide
  have hLo : STACK_MEM_LO.toNat + 64 ≤ (RuntimeFrameSafety.witnessInput mem host).initStackSp.toNat := by
    dsimp [RuntimeFrameSafety.witnessInput]
    decide
  have hHi : (RuntimeFrameSafety.witnessInput mem host).initStackSp.toNat + 4096 * 1 ≤
      STACK_MEM_HI.toNat := by
    dsimp [RuntimeFrameSafety.witnessInput]
    decide
  exact reach_stmtMemDisjointFromSpills (fcert := spillWitnessFrameCert) (scert := spillWitnessCert)
    hLay hCert hLo hHi
    (show checkSpillProg spillWitnessCert spillWitnessProg
        ((RuntimeFrameSafety.witnessInput mem host).initStackSp.toNat : Int) 1 = true from by
      dsimp [RuntimeFrameSafety.witnessInput]
      decide)
    (fun _ h => ⟨h, Int.ofNat_lt.mpr (Nat.lt_trans h.2 (by decide))⟩)
    (fun _ _ _ _ _ _ _ hr => (reach_frame_disjoint hLay hCert hLo hHi hr).2.2.2.1)
    (initEntry_models rfl rfl
      ⟨show 0x400000000 + 0 ≤ (ACC_MEM_LO.toNat : Int) from by decide,
       show (ACC_MEM_LO.toNat : Int) ≤ 0x400000000 + 0 from by decide⟩)
    (fun h => by cases h)
/-- Concrete stack-using + `.rodataLoad` + helper-calling program witness exercising
    `.rodataLoad`, `.storeStack`, `.loadStack`, `.stackAddr`, and rebased caller-stack reads
    under per-frame `frameSpillPrivate` with non-empty compiler spill slots in both frames. -/
def stackRodataHelper : Func :=
  { name := "stackHelper", labelPrefix := "stackHelper", isEntry := false, params := #[10],
    stackAllocBytes := 16, nextVReg := 13,
    blocks := #[{ id := 0, stmts := #[.load .b8 11 10 0, .storeStack .b8 (-8) 11, .loadStack .b8 12 (-8)],
                  term := .ret 12 }] }
def stackRodataEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 32, nextVReg := 6,
    blocks := #[{ id := 0,
                  stmts := #[.constImm 1 1, .rodataLoad .b8 2 1 0 2, .storeStack .b8 (-8) 2,
                    .loadStack .b8 3 (-8), .stackAddr 4 (-16), .store .b8 4 0 3,
                    .call (some 5) "stackHelper" #[4]],
                  term := .ret 5 }] }
def stackRodataWitnessProg : Program :=
  { entry := stackRodataEntry, helpers := #[stackRodataHelper],
    rodata := ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] }
private def mkSpillFuncCert (f : Func) (totalBytes : Nat) (spillCount : Nat := 2)
    (locs : List (VReg × Loc) := []) : FuncCert :=
  { func := f,
    alloc := { locs := locs.foldl (fun m kv => m.insert kv.1 kv.2) {}, orderedBlocks := f.blocks,
               totalStackBytes := totalBytes, spillCount := spillCount, usesScratch := false },
    inCert := [(0, [])], outCert := [(0, [])] }
def stackRodataEntryCert : FuncCert := mkSpillFuncCert stackRodataEntry 48
def stackRodataHelperCert : FuncCert := mkSpillFuncCert stackRodataHelper 32
def stackRodataFrameCert : FrameLayoutCert :=
  { maxDepth := 1, maxFrameBytes := 64, entryRank := 1, helperRanks := [("stackHelper", 0)] }
def stackRodataSpillCert : SpillProgCert :=
  ⟨0x200000000,
   ⟨[(0, ⟨[(0, .inputPtr 0 0)], [], [], []⟩)],
     ⟨#[0], ⟨[(0, .inputPtr 0 0)], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩, [], [], [], [],
       false, [], [], [], []⟩,
   [("stackHelper", ⟨[(0, ⟨[(10, .stackPtr (-4128) (-4096) (-4112) (-4112))], [], [], []⟩)],
     ⟨#[10], ⟨[(10, .stackPtr (-4128) (-4096) (-4112) (-4112))], [], [], []⟩,
       .unknown, [], [], false, false, .unknown, .unknown⟩, [], [], [], [], false, [], [], [], []⟩)], false, none, ⟨#[], []⟩⟩
private def witnessInput (p : Program) (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (mem : UInt64 → UInt8) (host : Host) (roBase : UInt64 := 0) : Input :=
  { ptr := ACC_MEM_LO, initMem := mem, initStackSp := STACK_MEM_LO + 4096,
    hostState := host, rodataBase := roBase,
    privateRegion := frameSpillPrivate p fcert ec hs (STACK_MEM_LO + 4096) }
private theorem witness_frame_discharge {p : Program} {ec : FuncCert} {hs : List FuncCert}
    {fcert : FrameLayoutCert} (scert : SpillProgCert) {mem : UInt64 → UInt8} {host : Host}
    {roBase : UInt64}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ (STACK_MEM_LO + 4096).toNat)
    (hHi : (STACK_MEM_LO + 4096).toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs ((STACK_MEM_LO + 4096).toNat : Int) scert p = true)
    (hParams : p.entry.params = #[0])
    (hCal : scert.entry.summary.calleeEntry = ⟨[(0, .inputPtr 0 0)], [], [], []⟩)
    (hNoWalk : scert.useAccWalk = false)
    (hMir : RodataMirror mem roBase p.rodata)
    (hRo : roBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSys : SyscallPreservesRodata p (witnessInput p fcert ec hs mem host roBase))
    (hNone : scert.allocLo = none) :
    AccessSafe p ec hs (witnessInput p fcert ec hs mem host roBase) ∧
    FrameSafe p ec hs (witnessInput p fcert ec hs mem host roBase) :=
  reach_access_disjoint_frameSpills (fcert := fcert) (scert := scert)
    hLay hCert hLo hHi hProg rfl
    (hCal ▸ initEntry_models hParams rfl
      ⟨show 0x400000000 + 0 ≤ (ACC_MEM_LO.toNat : Int) from by decide,
       show (ACC_MEM_LO.toNat : Int) ≤ 0x400000000 + 0 from by decide⟩)
    (fun h => by rw [hNone] at h; cases h) hMir hRo (Or.inl hSys) hNoWalk
def stackRodataWitnessInput (mem : UInt64 → UInt8) (host : Host) : Input :=
  witnessInput stackRodataWitnessProg stackRodataFrameCert stackRodataEntryCert [stackRodataHelperCert]
    mem host 0x100000000
/-- End-to-end static discharge of BOTH `AccessSafe` and `FrameSafe` for `stackRodataWitnessProg`
    (combining `.rodataLoad`, `.storeStack`, `.loadStack`, `.stackAddr`, and rebased helper call). -/
theorem stackRodataWitness_access_and_frame (mem : UInt64 → UInt8) (host : Host)
    (hMir : RodataMirror mem 0x100000000 stackRodataWitnessProg.rodata) :
    AccessSafe stackRodataWitnessProg stackRodataEntryCert [stackRodataHelperCert]
      (stackRodataWitnessInput mem host) ∧
    FrameSafe stackRodataWitnessProg stackRodataEntryCert [stackRodataHelperCert]
      (stackRodataWitnessInput mem host) :=
  witness_frame_discharge stackRodataSpillCert (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl hMir (by decide) (noSyscalls_preservesRodata (by decide)) rfl
/-- Stage 2A non-vacuity witness: multi-depth helper `multiH` (reachable at depth 1 AND depth 2) plus
    sibling helper `multiB` (`spillCount = 2` on `[-16, 0)`) overlapping helper `multiA`'s ABI frame
    `[-16, 0)` at depth 1, exercising `-4096`/`+4096` pointer rebasing, `calleeInit`, and `written`. -/
def multiDepthHelperH : Func :=
  { name := "multiH", labelPrefix := "multiH", isEntry := false, params := #[20],
    stackAllocBytes := 8, nextVReg := 22,
    blocks := #[{ id := 0, stmts := #[.load .b8 21 20 0, .storeImm .b8 20 0 99], term := .ret 20 }] }
def multiDepthHelperB : Func :=
  { name := "multiB", labelPrefix := "multiB", isEntry := false, params := #[],
    stackAllocBytes := 0, nextVReg := 31,
    blocks := #[{ id := 0, stmts := #[.constImm 30 0], term := .ret 30 }] }
def multiDepthHelperA : Func :=
  { name := "multiA", labelPrefix := "multiA", isEntry := false, params := #[],
    stackAllocBytes := 16, nextVReg := 15,
    blocks := #[{ id := 0,
                  stmts := #[.storeStackImm .b8 (-8) 77, .loadStack .b8 11 (-8), .stackAddr 12 (-8),
                    .call (some 13) "multiH" #[12], .load .b8 14 13 0],
                  term := .ret 14 }] }
def multiDepthEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 16, nextVReg := 4,
    blocks := #[{ id := 0,
                  stmts := #[.call none "multiB" #[], .call none "multiA" #[],
                    .storeStackImm .b8 (-8) 55, .stackAddr 1 (-8),
                    .call (some 2) "multiH" #[1], .load .b8 3 2 0],
                  term := .ret 3 }] }
def multiDepthProg : Program :=
  { entry := multiDepthEntry, helpers := #[multiDepthHelperH, multiDepthHelperB, multiDepthHelperA],
    rodata := .empty }
def multiDepthEntryCert : FuncCert :=
  mkSpillFuncCert multiDepthEntry 16 0
    [(0, .reg .r1), (1, .reg .r2), (2, .reg .r3), (3, .reg .r4)]
def multiDepthHelperCerts : List FuncCert :=
  [mkSpillFuncCert multiDepthHelperH 16 1 [(20, .reg .r1), (21, .stack (-16))],
   mkSpillFuncCert multiDepthHelperB 16 2 [(30, .stack (-8))],
   mkSpillFuncCert multiDepthHelperA 24 1
     [(11, .stack (-24)), (12, .reg .r1), (13, .reg .r2), (14, .reg .r3)]]
def multiDepthFrameCert : FrameLayoutCert :=
  { maxDepth := 2, maxFrameBytes := 64, entryRank := 2,
    helperRanks := [("multiA", 1), ("multiB", 0), ("multiH", 0)] }
def multiDepthSpillCert : SpillProgCert :=
  ⟨0x200000000,
   ⟨[(0, ⟨[(0, .inputPtr 0 0)], [], [], []⟩)],
     ⟨#[0], ⟨[(0, .inputPtr 0 0)], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩, [], [], [], [],
       false, [], [], [], []⟩,
   [("multiH", ⟨[(0, ⟨[(20, .stackPtr (-4112) (-4096) (-4104) (-4104))], [], [], []⟩)],
      ⟨#[20], ⟨[(20, .stackPtr (-4112) (-4096) (-4104) (-4104))], [], [], []⟩,
       .stackPtr (-4112) (-4096) (-4104) (-4104), [(-4104, -4096)], [], false, false, .unknown, .unknown⟩,
      [], [], [], [], false, [], [], [], []⟩),
    ("multiB", ⟨[(0, ⟨[], [], [], []⟩)], ⟨#[], ⟨[], [], [], []⟩, .const 0, [], [], false, false, .unknown, .unknown⟩,
      [], [], [], [], false, [], [], [], []⟩),
    ("multiA", ⟨[(0, ⟨[], [], [], []⟩)], ⟨#[], ⟨[], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩,
      [], [], [], [], false, [], [], [], []⟩)], false, none, ⟨#[], []⟩⟩
def multiDepthInput (mem : UInt64 → UInt8) (host : Host) : Input :=
  witnessInput multiDepthProg multiDepthFrameCert multiDepthEntryCert multiDepthHelperCerts mem host
/-- End-to-end Stage 2A non-vacuity: confirms `multiH` reaches BOTH depths `[1, 2]`, confirms sibling `multiB`
    overlaps `multiA`'s `allReachSpillIntervalsFor` slot `(-8, -7)` (`(-16, 0)` present), passes
    `Validate.lean` allocation/CFG validation (`validateProgramRefinement`), and discharges
    `AccessSafe` + `FrameSafe` across all frames. -/
theorem multiDepth_access_and_frame (mem : UInt64 → UInt8) (host : Host) :
    depthsOfNode multiDepthProg multiDepthFrameCert.maxDepth 1 = [1, 2] ∧
    (-16, (0 : Int)) ∈ allReachSpillIntervalsFor multiDepthProg multiDepthFrameCert
      multiDepthEntryCert multiDepthHelperCerts 3 ∧
    validateProgramRefinement multiDepthProg multiDepthEntryCert multiDepthHelperCerts = true ∧
    checkSpillProgFrame multiDepthFrameCert multiDepthEntryCert multiDepthHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) multiDepthSpillCert multiDepthProg = true ∧
    AccessSafe multiDepthProg multiDepthEntryCert multiDepthHelperCerts (multiDepthInput mem host) ∧
    FrameSafe multiDepthProg multiDepthEntryCert multiDepthHelperCerts (multiDepthInput mem host) :=
  let hProg : checkSpillProgFrame multiDepthFrameCert multiDepthEntryCert multiDepthHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) multiDepthSpillCert multiDepthProg = true := by decide
  ⟨by decide, by decide, by cbv, hProg,
   witness_frame_discharge multiDepthSpillCert (by decide) (by decide) (by decide) (by decide) hProg
     rfl rfl rfl (rodataMirror_empty _ _) (by decide) (noSyscalls_preservesRodata (by decide)) rfl⟩
/-- Concrete `ReachD` execution trace for `multiDepthProg`: exercises sibling dirtiness from
    `multiB` (`(-16, 0)` at depth 1) inside `multiA`, clearing of `sp + 4096 + signExt16 (-8)`
    by `multiA`'s `.storeStackImm`, and reaching `multiH` at BOTH depth 2 and depth 1. -/
theorem multiDepth_reachD_trace (mem : UInt64 → UInt8) (host : Host) :
    let x := multiDepthInput mem host
    let sp1 := x.initStackSp + 4096
    let clearedByte := sp1 + signExt16 (-8)
    (∃ fcA irA1 Dpre Dpost irA2,
      ReachD multiDepthProg multiDepthEntryCert multiDepthHelperCerts x multiDepthHelperA fcA 1
        [(x.initStackSp, 16, 16)] Dpre (.stmts multiDepthHelperA.blocks[0]!.stmts.toList) irA1 host ∧
      Dpre clearedByte ∧
      ReachD multiDepthProg multiDepthEntryCert multiDepthHelperCerts x multiDepthHelperA fcA 1
        [(x.initStackSp, 16, 16)] Dpost
        (.stmts (multiDepthHelperA.blocks[0]!.stmts.toList.drop 1)) irA2 host ∧
      ¬ Dpost clearedByte) ∧
    (∃ fcH2 s2 D2 irH2,
      ReachD multiDepthProg multiDepthEntryCert multiDepthHelperCerts x multiDepthHelperH fcH2 2 s2 D2
        (.block 0) irH2 host) ∧
    (∃ fcH1 s1 D1 irH1,
      ReachD multiDepthProg multiDepthEntryCert multiDepthHelperCerts x multiDepthHelperH fcH1 1 s1 D1
        (.block 0) irH1 host) := by
  let x := multiDepthInput mem host
  let ir0 := initFuncIRState multiDepthEntry [x.ptr] x.initMem x.initStackSp x.rodataBase multiDepthProg.rodata
  have hE : ReachD multiDepthProg multiDepthEntryCert multiDepthHelperCerts x multiDepthEntry
      multiDepthEntryCert 0 [] (ActiveAndSaved multiDepthEntryCert x.initStackSp [])
      (.stmts multiDepthEntry.blocks[0]!.stmts.toList) ir0 host :=
    ReachD.body (p := multiDepthProg) (ec := multiDepthEntryCert) (hs := multiDepthHelperCerts) (x := x)
      .entry rfl
  have hB : evalIRProgBlocks multiDepthProg CompileProofs.solanaSyscallSem multiDepthHelperB 1 0
      (initFuncIRState multiDepthHelperB ([] : List UInt64) ir0.mem (ir0.stackPtr + 4096)
        ir0.rodataBase ir0.rodataBytes) host = .halted 0 ir0.mem host := by
    simp [evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts, findBlock?, evalIRStmt,
      evalIRTerm, initFuncIRState, bindParallelVals, IRState.setVReg, multiDepthHelperB]
  have hAfterB := ReachD.resume hE rfl rfl hB
  let irA0 := initFuncIRState multiDepthHelperA ([] : List UInt64) (retState ir0 none 0 ir0.mem).mem
    ((retState ir0 none 0 ir0.mem).stackPtr + 4096)
    (retState ir0 none 0 ir0.mem).rodataBase (retState ir0 none 0 ir0.mem).rodataBytes
  have hA1 : ReachD multiDepthProg multiDepthEntryCert multiDepthHelperCerts x multiDepthHelperA
      multiDepthHelperCerts[2] 1 [((retState ir0 none 0 ir0.mem).stackPtr, 16, 16)] _
      (.stmts multiDepthHelperA.blocks[0]!.stmts.toList) irA0 host :=
    .body (.callee hAfterB rfl rfl (by simp [multiDepthHelperCerts]) rfl) rfl
  have hA2 := ReachD.plain hA1 (show evalIRStmt (.storeStackImm .b8 (-8) 77) irA0 = some _ from rfl)
  have hH2 := ReachD.callee (hc := multiDepthHelperCerts[0])
    (ReachD.plain (ReachD.plain hA2 (show evalIRStmt (.loadStack .b8 11 (-8)) _ = some _ from rfl))
      (show evalIRStmt (.stackAddr 12 (-8)) _ = some _ from rfl))
    rfl rfl (by simp [multiDepthHelperCerts]) rfl
  have hDirty : LaterSpills x multiDepthHelperCerts 0 (x.initStackSp + 4096 + signExt16 (-8)) := by
    have hMul1 : (4096 : UInt64) * UInt64.ofNat 1 = 4096 := by decide
    have hSpill : inFrameSpill (x.initStackSp + 4096 * UInt64.ofNat 1)
        (fcBase multiDepthHelperCerts[1]) (fcTotal multiDepthHelperCerts[1])
        (x.initStackSp + 4096 + signExt16 (-8)) := by
      refine ⟨-8, 0, by decide, by decide, by decide, ?_⟩
      rw [hMul1]
      simp
    exact ⟨⟨1, multiDepthHelperCerts[1], 2,
        ⟨by decide, by decide, by simp [multiDepthHelperCerts, nodeCerts, multiDepthProg, mkSpillFuncCert]⟩, hSpill⟩,
      1, multiDepthHelperCerts[1], by decide, by decide, by simp [multiDepthHelperCerts], hSpill⟩
  have hClear : ∀ D0, ¬ stmtNextDirty D0 irA0 (.storeStackImm .b8 (-8) 77)
      (x.initStackSp + 4096 + signExt16 (-8)) := by
    intro D0 hBad
    dsimp only [stmtNextDirty, stmtIsStore, ↓reduceIte] at hBad
    exact hBad.2 ⟨0, by decide, by
      rw [show irA0.stackPtr = x.initStackSp + 4096 from rfl]
      exact (UInt64.add_zero _).symm⟩
  obtain ⟨rvA, memA, hEvA⟩ : ∃ rvA memA,
      evalIRProgBlocks multiDepthProg CompileProofs.solanaSyscallSem multiDepthHelperA 2 0 irA0 host =
        .halted rvA memA host := by
    simp [evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts, findBlock?, findHelper?, evalIRStmt,
      evalIRTerm, initFuncIRState, bindParallelVals, multiDepthProg, multiDepthHelperA, multiDepthHelperH]
  have hH1 := ReachD.callee (hc := multiDepthHelperCerts[0])
    (ReachD.plain (ReachD.plain (ReachD.resume hAfterB rfl rfl hEvA)
      (show evalIRStmt (.storeStackImm .b8 (-8) 55) _ = some _ from rfl))
      (show evalIRStmt (.stackAddr 1 (-8)) _ = some _ from rfl))
    rfl rfl (by simp [multiDepthHelperCerts]) rfl
  exact ⟨⟨_, irA0, _, _, _, hA1, Or.inl (Or.inr (Or.inr hDirty)), hA2, hClear _⟩, ⟨_, _, _, _, hH2⟩, ⟨_, _, _, _, hH1⟩⟩
/-- Negative checks: unsafe store to unknown pointer, uninitialized stack read overlapping sibling
    spill, out-of-bounds `.rodataLoad`, and stack access inside allocation overlapping own spill slot
    (rejected specifically by ancestor/own-spill exclusion while `checkSpillProg` accepts it). -/
theorem negative_uncertified_rejected :
    checkSpillProg ⟨0x300000000, ⟨[(0, ⟨[(0, .inputPtr 0 0)], [], [], []⟩)],
      ⟨#[0], ⟨[(0, .inputPtr 0 0)], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩,
      [], [], [], [], false, [], [], [], []⟩, [], false, none, ⟨#[], []⟩⟩
      { entry := { name := "entry", params := #[0],
                   blocks := #[{ id := 0, stmts := #[.load .b8 1 0 0, .store .b8 1 0 0], term := .ret 1 }] },
        helpers := #[], rodata := .empty } = false ∧
    checkSpillProgFrame multiDepthFrameCert multiDepthEntryCert multiDepthHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) multiDepthSpillCert
      { multiDepthProg with
        helpers := #[multiDepthHelperH, multiDepthHelperB,
          { multiDepthHelperA with
            blocks := #[{ id := 0, stmts := #[.loadStack .b8 11 (-8)], term := .ret 11 }] }] } = false ∧
    checkSpillProgFrame stackRodataFrameCert stackRodataEntryCert [stackRodataHelperCert]
      0x200001000 stackRodataSpillCert
      { stackRodataWitnessProg with
        entry := { stackRodataEntry with
          blocks := #[{ id := 0, stmts := #[.constImm 1 2, .rodataLoad .b8 2 1 0 2], term := .ret 2 }] } } = false ∧
    (let ownSpillProg : Program :=
      { stackRodataWitnessProg with
        entry := { stackRodataEntry with
          stackAllocBytes := 48,
          blocks := #[{ id := 0, stmts := #[.storeStack .b8 (-40) 0], term := .ret 0 }] } }
     checkSpillProg stackRodataSpillCert ownSpillProg 0x200001000 1 = true ∧
     checkSpillProgFrame stackRodataFrameCert stackRodataEntryCert [stackRodataHelperCert]
       0x200001000 stackRodataSpillCert ownSpillProg = false) := by decide
/-- Non-empty `.rodata` + reachable `sol_get_clock_sysvar` program for Fix #6 non-vacuity. -/
def rodataClockEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 40, nextVReg := 5,
    blocks := #[{ id := 0,
                  stmts := #[.stackAddr 1 (-40), .syscall (some 2) "sol_get_clock_sysvar" #[1],
                    .constImm 3 0, .rodataLoad .b8 4 3 0 1],
                  term := .ret 4 }] }
def rodataClockProg : Program :=
  { entry := rodataClockEntry, helpers := #[], rodata := ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8] }
def rodataClockCert : FuncCert := mkSpillFuncCert rodataClockEntry 56
def rodataClockFrameCert : FrameLayoutCert :=
  { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
def rodataClockSpillCert : SpillProgCert :=
  ⟨0x200000000,
   ⟨[(0, ⟨[(0, .inputPtr 0 0)], [], [], []⟩)],
    ⟨#[0], ⟨[(0, .inputPtr 0 0)], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩,
    [], [], [], [], false, [], [], [], []⟩, [], false, none, ⟨#[], []⟩⟩
private def RcLoc (x : Input) (ir : IRState) : Location → Prop
  | .block bid => bid = 0 ∧ ir.stackPtr = x.initStackSp
  | .stmts ss =>
    (ss = rodataClockEntry.blocks[0]!.stmts.toList ∧ ir.stackPtr = x.initStackSp) ∨
    (ss = [.syscall (some 2) "sol_get_clock_sysvar" #[1], .constImm 3 0, .rodataLoad .b8 4 3 0 1] ∧
      ir.stackPtr = x.initStackSp ∧ ir.vregs 1 = x.initStackSp + signExt16 (-40)) ∨
    ss = [.constImm 3 0, .rodataLoad .b8 4 3 0 1] ∨ ss = [.rodataLoad .b8 4 3 0 1] ∨ ss = []
private theorem rodataClock_irReach_inv {x : Input} {f : Func} {loc : Location} {ir : IRState} {env : Host}
    (hr : IRReach rodataClockProg x f loc ir env) : f = rodataClockEntry ∧ RcLoc x ir loc := by
  induction hr with
  | entry => exact ⟨rfl, rfl, rfl⟩
  | body _ hb ih =>
    rcases ih with ⟨rfl, rfl, hSp⟩
    simp [rodataClockEntry, findBlock?] at hb
    exact ⟨rfl, Or.inl ⟨hb ▸ rfl, hSp⟩⟩
  | plain _ hs ih =>
    rcases ih with ⟨rfl, hLoc⟩
    rcases hLoc with ⟨hEq, hSp⟩ | ⟨hEq, _, _⟩ | hEq | hEq | hEq
    · dsimp only [rodataClockEntry] at hEq
      cases hEq
      simp only [evalIRStmt, Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, Or.inr (Or.inl ⟨rfl, hSp, by simp [IRState.setVReg, hSp]⟩)⟩
    · cases hEq
      cases hs
    · cases hEq
      simp only [evalIRStmt, Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · cases hEq
      simp only [evalIRStmt, Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    · cases hEq
  | syscall _ _ ih =>
    rcases ih with ⟨rfl, hLoc⟩
    rcases hLoc with ⟨hEq, _⟩ | ⟨hEq, _⟩ | hEq | hEq | hEq
    · dsimp only [rodataClockEntry] at hEq
      cases hEq
    · cases hEq
      exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · cases hEq
    · cases hEq
    · cases hEq
  | callee _ hFind _ ih | resume _ hFind _ _ ih | calleeTagWord _ hFind _ ih | resumeTagWord _ hFind _ _ ih =>
    rcases ih with ⟨rfl, _⟩
    simp [rodataClockProg, findHelper?] at hFind
  | jump _ hb _ ht _ _ ih =>
    rcases ih with ⟨rfl, rfl, _⟩
    simp [rodataClockEntry, findBlock?] at hb
    subst hb
    simp [evalIRTerm] at ht
/-- Fix #6 non-vacuity witness: a program with non-empty `.rodata` (`size = 8`) AND a reachable
    `sol_get_clock_sysvar` (disjoint stack output buffer) satisfies `SyscallPreservesRodata`,
    `AccessSafe`, and `FrameSafe`. -/
theorem rodataClockWitness_preservesRodata (x : Input)
    (hSp : x.initStackSp = STACK_MEM_LO + 4096)
    (hRo : x.rodataBase.toNat + rodataClockProg.rodata.size ≤ STACK_MEM_LO.toNat) :
    SyscallPreservesRodata rodataClockProg x := by
  intro f dst sym args ss ir env rv mem' env' hr hCall hMir
  obtain ⟨rfl, hLoc⟩ := rodataClock_irReach_inv hr
  rcases hLoc with ⟨hEq, _⟩ | ⟨hEq, _, hV1⟩ | hEq | hEq | hEq
  all_goals try cases hEq
  rw [hSp] at hV1
  have hArgs : evalCallArgs ir #[1] = ((STACK_MEM_LO + 4096) + signExt16 (-40), 0, 0, 0, 0) := by
    simp [evalCallArgs, hV1]
  rw [hArgs] at hCall
  exact rodataMirror_clock_above_stack hCall hRo (Or.inr (by decide)) hMir
theorem rodataClockWitness_access_and_frame (mem : UInt64 → UInt8) (host : Host)
    (hMir : RodataMirror mem 0x100000000 rodataClockProg.rodata) :
    AccessSafe rodataClockProg rodataClockCert []
      (witnessInput rodataClockProg rodataClockFrameCert rodataClockCert [] mem host 0x100000000) ∧
    FrameSafe rodataClockProg rodataClockCert []
      (witnessInput rodataClockProg rodataClockFrameCert rodataClockCert [] mem host 0x100000000) :=
  witness_frame_discharge rodataClockSpillCert (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl hMir
    (show (0x100000000 : UInt64).toNat + rodataClockProg.rodata.size ≤ STACK_MEM_LO.toNat from by decide)
    (rodataClockWitness_preservesRodata _ rfl
      (show (0x100000000 : UInt64).toNat + rodataClockProg.rodata.size ≤ STACK_MEM_LO.toNat from by decide))
    rfl
/-- Data-dependent account-walk stride witness (`#110` item #2b):
    loads `len := load .b64 [cursor + 80]`, checks `len ≤ 10485760` (`brCmpImm .ugt`),
    computes `stride := and64 (len + 10343) (-8)`, advances `cursor2 := cursor + stride`,
    and loads `[cursor2 + 88]` under `checkSpillProgFrame` + `AccessSafe ∧ FrameSafe`. -/
def accountWalkEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 0, nextVReg := 7,
    blocks := #[
      { id := 0,
        stmts := #[.binImm .add64 1 0 8, .load .b8 2 1 80],
        term := .brCmpImm .ugt 2 10485760 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 3 0], term := .ret 3 },
      { id := 2,
        stmts := #[.binImm .add64 3 2 10343, .binImm .and64 4 3 (-8),
                   .binOp .add64 5 1 4, .load .b8 6 5 88],
        term := .ret 6 }] }
def accountWalkProg : Program := { entry := accountWalkEntry, helpers := #[], rodata := .empty }
def accountWalkCert : FuncCert := mkSpillFuncCert accountWalkEntry 16
def accountWalkFrameCert : FrameLayoutCert :=
  { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
def accountWalkSpillCert : SpillProgCert :=
  ⟨0x200000000,
   ⟨[(0, ⟨[(0, .inputPtr 0 0)], [], [], []⟩),
     (1, ⟨[(2, .range 10485761 18446744073709551615), (1, .inputPtr 8 8), (0, .inputPtr 0 0)], [], [], []⟩),
     (2, ⟨[(2, .range 0 10485760), (1, .inputPtr 8 8), (0, .inputPtr 0 0)], [], [], []⟩)],
    ⟨#[0], ⟨[(0, .inputPtr 0 0)], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩,
    [], [], [], [], false, [], [], [], []⟩,
   [], false, none, ⟨#[], []⟩⟩
theorem accountWalk_checkSpillProgFrame :
    checkSpillProgFrame accountWalkFrameCert accountWalkCert []
      ((STACK_MEM_LO + 4096).toNat : Int) accountWalkSpillCert accountWalkProg = true := by
  decide +kernel
theorem accountWalk_access_and_frame (mem : UInt64 → UInt8) (host : Host) :
    AccessSafe accountWalkProg accountWalkCert []
      (witnessInput accountWalkProg accountWalkFrameCert accountWalkCert [] mem host 0x100000000) ∧
    FrameSafe accountWalkProg accountWalkCert []
      (witnessInput accountWalkProg accountWalkFrameCert accountWalkCert [] mem host 0x100000000) :=
  witness_frame_discharge accountWalkSpillCert (by decide) (by decide) (by decide) (by decide)
    accountWalk_checkSpillProgFrame rfl rfl rfl (fun _ hk => absurd hk (Nat.not_lt_zero _))
    (show (0x100000000 : UInt64).toNat + accountWalkProg.rodata.size ≤ STACK_MEM_LO.toNat from by decide)
    (noSyscalls_preservesRodata (by decide)) rfl
private theorem emptyRodata_preservesRodata {p : Program} {x : Input} (hEmpty : p.rodata.size = 0) :
    SyscallPreservesRodata p x := fun _ _ _ _ _ _ _ _ _ _ _ _ _ k hk => by
  rw [hEmpty] at hk
  exact absurd hk (Nat.not_lt_zero _)
/-- Shared sibling helper with a real spilled vreg `30` at `.stack (-8)` inside `[-64, 0)`,
    actually writing `99` to machine spill slot `[sp1 - 8, sp1)` during execution. -/
def siblingSpillB : Func :=
  { name := "siblingB", labelPrefix := "siblingB", isEntry := false, params := #[],
    stackAllocBytes := 0, nextVReg := 31,
    blocks := #[{ id := 0, stmts := #[.constImm 30 99], term := .ret 30 }] }
def siblingSpillBCert : FuncCert := mkSpillFuncCert siblingSpillB 64 8 [(30, .stack (-8))]
/-- Real machine spill check: `siblingSpillBCert` has non-empty `locs` mapping vreg `30` to
    `.stack (-8)`, and executing `siblingSpillB`'s emitted machine code actually writes byte `99`
    to `sp1 + signExt16 (-8)`. -/
theorem siblingSpillB_machine_spill :
    siblingSpillBCert.alloc.locs.isEmpty = false ∧
    siblingSpillBCert.alloc.locs[30]? = some (.stack (-8)) ∧
    let sp1 : UInt64 := STACK_MEM_LO + 8192
    let st0 : MachineState :=
      { pc := 0, regs := fun r => if r == .r10 then sp1 else 0, mem := fun _ => 0,
        host := SvmState.empty.toMeta, frames := [], rodataBase := 0, status := .running }
    let code := generateFuncCodeWithAlloc siblingSpillB siblingSpillBCert.alloc
    let st1 := machineRun code ByteArray.empty code.size st0
    st1.mem (sp1 + signExt16 (-8)) = 99 ∧ st1.regs .r0 = 99 := by
  refine ⟨by simp [siblingSpillBCert, mkSpillFuncCert], by simp [siblingSpillBCert, mkSpillFuncCert],
    by cbv, by cbv⟩
private theorem siblingSpillB_halted (p : Program) (fuel : Nat) (mem : UInt64 → UInt8) (sp ro : UInt64)
    (roB : ByteArray) (host : Host) :
    evalIRProgBlocks p CompileProofs.solanaSyscallSem siblingSpillB (fuel + 1) 0
      (initFuncIRState siblingSpillB ([] : List UInt64) mem sp ro roB) host = .halted 99 mem host := by
  simp [evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts, findBlock?, evalIRStmt,
    evalIRTerm, initFuncIRState, bindParallelVals, IRState.setVReg, siblingSpillB]
private theorem laterSpill_siblingB {p : Program} {fcert : FrameLayoutCert} {ec : FuncCert}
    {hs : List FuncCert} (x : Input) (hPriv : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hMem : siblingSpillBCert ∈ hs) (hReach : reachableFrame p fcert ec hs 1 siblingSpillBCert 1) :
    LaterSpills x hs 0 (x.initStackSp + 4096 + signExt16 (-8)) := by
  have hMul1 : (4096 : UInt64) * UInt64.ofNat 1 = 4096 := by decide
  have hSpill : inFrameSpill (x.initStackSp + 4096 * UInt64.ofNat 1)
      (fcBase siblingSpillBCert) (fcTotal siblingSpillBCert)
      (x.initStackSp + 4096 + signExt16 (-8)) := by
    refine ⟨-8, 0, by decide, by decide, by decide, ?_⟩
    rw [hMul1]
    simp
  exact ⟨hPriv ▸ ⟨1, siblingSpillBCert, 1, hReach, hSpill⟩,
    1, siblingSpillBCert, by decide, by decide, hMem, hSpill⟩
/-- Syscall-initialized caller stack buffer witness (`#110` Item 1 / Stage 2F-1): sibling helper B
    runs FIRST with a real machine spill (`[-64, 0)`), then helper A takes `stackAddr 10 (-8)`,
    fills 8 bytes with `85` (`0x55`) via `sol_memset_`, and reads `[-8]` back via `loadStack .b8 14 (-8)`. -/
def syscallInitHelperA : Func :=
  { name := "sysA", labelPrefix := "sysA", isEntry := false, params := #[],
    stackAllocBytes := 8, nextVReg := 15,
    blocks := #[{ id := 0,
                  stmts := #[.stackAddr 10 (-8), .constImm 11 85, .constImm 12 8,
                    .syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b8 14 (-8)],
                  term := .ret 14 }] }
def syscallInitEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 0, nextVReg := 2,
    blocks := #[{ id := 0,
                  stmts := #[.call none "siblingB" #[], .call (some 1) "sysA" #[]],
                  term := .ret 1 }] }
def syscallInitProg : Program :=
  { entry := syscallInitEntry, helpers := #[siblingSpillB, syscallInitHelperA], rodata := .empty }
def syscallInitEntryCert : FuncCert :=
  mkSpillFuncCert syscallInitEntry 0 0 [(0, .reg .r1), (1, .reg .r2)]
def syscallInitHelperCerts : List FuncCert :=
  [siblingSpillBCert,
   mkSpillFuncCert syscallInitHelperA 8 0
     [(10, .reg .r1), (11, .reg .r2), (12, .reg .r3), (13, .reg .r4), (14, .reg .r1)]]
def syscallInitFrameCert : FrameLayoutCert :=
  { maxDepth := 1, maxFrameBytes := 64, entryRank := 1, helperRanks := [("siblingB", 0), ("sysA", 0)] }
def syscallInitSpillCert : SpillProgCert :=
  ⟨0x200000000,
   ⟨[(0, ⟨[(0, .inputPtr 0 0)], [], [], []⟩)],
     ⟨#[0], ⟨[(0, .inputPtr 0 0)], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩,
     [], [], [], [], false, [], [], [], []⟩,
   [("siblingB", ⟨[(0, ⟨[], [], [], []⟩)], ⟨#[], ⟨[], [], [], []⟩, .const 99, [], [], false, false, .unknown, .unknown⟩,
      [], [], [], [], false, [], [], [], []⟩),
    ("sysA", ⟨[(0, ⟨[], [], [], []⟩)], ⟨#[], ⟨[], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩,
      [], [], [], [], false, [], [], [], []⟩)], false, none, ⟨#[], []⟩⟩
private theorem syscallInit_check :
    checkSpillProgFrame syscallInitFrameCert syscallInitEntryCert syscallInitHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) syscallInitSpillCert syscallInitProg = true ∧
    checkSpillProgFrame syscallInitFrameCert syscallInitEntryCert syscallInitHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) syscallInitSpillCert
      { syscallInitProg with
        helpers := #[siblingSpillB, { syscallInitHelperA with
          blocks := #[{ id := 0, stmts := #[.stackAddr 10 (-8), .loadStack .b8 14 (-8)], term := .ret 14 }] }] } =
      false := by
  decide +kernel
/-- Connected `ReachD` trace for `syscallInitProg`: sibling B runs FIRST and dirties `bufByte`
    (`Dpre bufByte`), then `sysA` executes `sol_memset_(sp1 - 8, 85, 8)` clearing `bufByte`
    (`¬ Dpost bufByte`), reads back `0x5555555555555555` (eight `0x55` bytes), and returns it from `entry`. -/
theorem syscallInit_reachD_trace (mem : UInt64 → UInt8) (host : Host) :
    let x := witnessInput syscallInitProg syscallInitFrameCert syscallInitEntryCert
      syscallInitHelperCerts mem host
    let sp1 := x.initStackSp + 4096
    let bufByte := sp1 + signExt16 (-8)
    (∃ fcA Dpre irPre Dpost irPost,
      ReachD syscallInitProg syscallInitEntryCert syscallInitHelperCerts x syscallInitHelperA fcA 1
        [(x.initStackSp, 0, 0)] Dpre
        (.stmts [.syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b8 14 (-8)]) irPre host ∧
      Dpre bufByte ∧
      ReachD syscallInitProg syscallInitEntryCert syscallInitHelperCerts x syscallInitHelperA fcA 1
        [(x.initStackSp, 0, 0)] Dpost (.stmts [.loadStack .b8 14 (-8)]) irPost host ∧
      ¬ Dpost bufByte ∧
      irPost.vregs 10 = bufByte ∧ irPost.mem bufByte = 85) ∧
    (∃ mem', evalIRProgBlocks syscallInitProg CompileProofs.solanaSyscallSem syscallInitEntry 2 0
      (initFuncIRState syscallInitEntry [x.ptr] x.initMem x.initStackSp x.rodataBase syscallInitProg.rodata)
      host = .halted 0x5555555555555555 mem' host) := by
  let x := witnessInput syscallInitProg syscallInitFrameCert syscallInitEntryCert
    syscallInitHelperCerts mem host
  let ir0 := initFuncIRState syscallInitEntry [x.ptr] x.initMem x.initStackSp x.rodataBase syscallInitProg.rodata
  have hE : ReachD syscallInitProg syscallInitEntryCert syscallInitHelperCerts x syscallInitEntry
      syscallInitEntryCert 0 [] (ActiveAndSaved syscallInitEntryCert x.initStackSp [])
      (.stmts syscallInitEntry.blocks[0]!.stmts.toList) ir0 host :=
    .body .entry rfl
  have hB := siblingSpillB_halted syscallInitProg 0 ir0.mem (ir0.stackPtr + 4096) ir0.rodataBase
    ir0.rodataBytes host
  have hAfterB := ReachD.resume hE rfl rfl hB
  let irA0 := initFuncIRState syscallInitHelperA ([] : List UInt64) (retState ir0 none 99 ir0.mem).mem
    ((retState ir0 none 99 ir0.mem).stackPtr + 4096)
    (retState ir0 none 99 ir0.mem).rodataBase (retState ir0 none 99 ir0.mem).rodataBytes
  let D0 := fun a =>
    callNextDirty syscallInitProg syscallInitHelperCerts x syscallInitEntryCert 0 []
      (ActiveAndSaved syscallInitEntryCert x.initStackSp []) ir0 host siblingSpillB #[] 1 a ∨
    inFrameSpill ((retState ir0 none 99 ir0.mem).stackPtr + 4096)
      (fcBase syscallInitHelperCerts[1]) (fcTotal syscallInitHelperCerts[1]) a
  have hA0 : ReachD syscallInitProg syscallInitEntryCert syscallInitHelperCerts x syscallInitHelperA
      syscallInitHelperCerts[1] 1 [((retState ir0 none 99 ir0.mem).stackPtr, 0, 0)] D0
      (.stmts syscallInitHelperA.blocks[0]!.stmts.toList) irA0 host :=
    .body (.callee hAfterB rfl rfl (by simp [syscallInitHelperCerts]) rfl) rfl
  let ir1 := irA0.setVReg 10 (irA0.stackPtr + signExt16 (-8))
  let ir2 := ir1.setVReg 11 85
  let irPre := ir2.setVReg 12 8
  have hA1 : ReachD syscallInitProg syscallInitEntryCert syscallInitHelperCerts x syscallInitHelperA
      syscallInitHelperCerts[1] 1 [((retState ir0 none 99 ir0.mem).stackPtr, 0, 0)]
      (stmtNextDirty D0 irA0 (.stackAddr 10 (-8)))
      (.stmts [.constImm 11 85, .constImm 12 8,
        .syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b8 14 (-8)]) ir1 host :=
    ReachD.plain hA0 rfl
  have hA2 : ReachD syscallInitProg syscallInitEntryCert syscallInitHelperCerts x syscallInitHelperA
      syscallInitHelperCerts[1] 1 [((retState ir0 none 99 ir0.mem).stackPtr, 0, 0)]
      (stmtNextDirty (stmtNextDirty D0 irA0 (.stackAddr 10 (-8))) ir1 (.constImm 11 85))
      (.stmts [.constImm 12 8, .syscall (some 13) "sol_memset_" #[10, 11, 12],
        .loadStack .b8 14 (-8)]) ir2 host :=
    ReachD.plain hA1 rfl
  have hA3 : ReachD syscallInitProg syscallInitEntryCert syscallInitHelperCerts x syscallInitHelperA
      syscallInitHelperCerts[1] 1 [((retState ir0 none 99 ir0.mem).stackPtr, 0, 0)]
      (stmtNextDirty (stmtNextDirty (stmtNextDirty D0 irA0 (.stackAddr 10 (-8))) ir1 (.constImm 11 85))
        ir2 (.constImm 12 8))
      (.stmts [.syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b8 14 (-8)])
      irPre host :=
    ReachD.plain hA2 rfl
  have hPre10 : irPre.vregs 10 = x.initStackSp + 4096 + signExt16 (-8) := rfl
  have hPre11 : irPre.vregs 11 = 85 := rfl
  have hPre12 : irPre.vregs 12 = 8 := rfl
  have hArgs : evalCallArgs irPre #[10, 11, 12] = (x.initStackSp + 4096 + signExt16 (-8), 85, 8, 0, 0) := by
    simp [evalCallArgs, hPre10, hPre11, hPre12]
  have hSysCall : CompileProofs.solanaSyscallSem.call "sol_memset_" (evalCallArgs irPre #[10, 11, 12])
      irPre.mem host =
      some (0, memFillBytes irPre.mem (x.initStackSp + 4096 + signExt16 (-8)) 85 8, host) := by
    rw [hArgs]
    have hSp : x.initStackSp = STACK_MEM_LO + 4096 := rfl
    have hDstNZ : (STACK_MEM_LO + 4096 + 4096 + signExt16 (-8) == 0) = false := by decide
    rw [hSp]
    simp only [CompileProofs.solanaSyscallSem, sysMemset, hDstNZ, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  have hA4 := ReachD.syscall hA3 hSysCall
  have hDirty : LaterSpills x syscallInitHelperCerts 0 (x.initStackSp + 4096 + signExt16 (-8)) :=
    laterSpill_siblingB x rfl (List.mem_cons_self ..)
      ⟨by decide, by decide, List.mem_filter.mpr ⟨List.mem_cons_self .., rfl⟩⟩
  have hClear : ∀ D1, ¬ stmtNextDirty D1 irPre
      (.syscall (some 13) "sol_memset_" #[10, 11, 12])
      (x.initStackSp + 4096 + signExt16 (-8)) := by
    intro D1 hBad
    dsimp only [stmtNextDirty, stmtIsStore, Bool.false_eq_true, ↓reduceIte, syscallCleared] at hBad
    rw [hArgs] at hBad
    exact hBad.2 ⟨0, show 0 < (8 : UInt64).toNat from by decide, (UInt64.add_zero _).symm⟩
  have hMem85 : (retState irPre (some 13) 0 (memFillBytes irPre.mem
      (x.initStackSp + 4096 + signExt16 (-8)) 85 8)).mem
      (x.initStackSp + 4096 + signExt16 (-8)) = 85 := by
    simp [retState, memFillBytes]
  have hFillB0 : memFillBytes irPre.mem (x.initStackSp + 4096 + signExt16 (-8)) 85 8
      (x.initStackSp + 4096 + signExt16 (-8)) = 85 := by
    simp [memFillBytes]
  have hFillB : ∀ off : UInt64, off.toNat < 8 →
      memFillBytes irPre.mem (x.initStackSp + 4096 + signExt16 (-8)) 85 8
        (x.initStackSp + 4096 + signExt16 (-8) + off) = 85 := fun off ho => by
    simp only [memFillBytes, UInt64.add_comm, UInt64.add_sub_cancel, ho, ↓reduceIte]
  have hRd85 : loadBytes (memFillBytes irPre.mem (x.initStackSp + 4096 + signExt16 (-8)) 85 8)
      (x.initStackSp + 4096 + signExt16 (-8)) .b8 = 0x5555555555555555 := by
    simp only [loadBytes, hFillB0, hFillB 1 (by decide), hFillB 2 (by decide),
      hFillB 3 (by decide), hFillB 4 (by decide), hFillB 5 (by decide), hFillB 6 (by decide),
      hFillB 7 (by decide)]
    decide
  have hEvSys : ∃ memA, evalIRProgBlocks syscallInitProg CompileProofs.solanaSyscallSem syscallInitHelperA 1 0
      irA0 host = .halted 0x5555555555555555 memA host := by
    refine ⟨(retState irPre (some 13) 0 (memFillBytes irPre.mem (x.initStackSp + 4096 + signExt16 (-8)) 85 8)).mem, ?_⟩
    rw [evalIRProgBlocks]
    simp only [syscallInitHelperA, findBlock?, List.find?, beq_self_eq_true,
      evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm]
    have hPreEq : ((irA0.setVReg 10 (irA0.stackPtr + signExt16 (-8))).setVReg 11 85).setVReg 12 8 = irPre := rfl
    rw [hPreEq, hSysCall]
    dsimp only
    simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, IRState.setMem,
      show irPre.stackPtr = x.initStackSp + 4096 from rfl, hRd85, retState]
  obtain ⟨memA, hEvA⟩ := hEvSys
  refine ⟨⟨_, _, irPre, _, _, hA3, Or.inl (Or.inr (Or.inr hDirty)), hA4, hClear _, hPre10, hMem85⟩, memA, ?_⟩
  have hFindB : findHelper? syscallInitProg.helpers.toList "siblingB" = some siblingSpillB := rfl
  have hFindA : findHelper? syscallInitProg.helpers.toList "sysA" = some syscallInitHelperA := rfl
  rw [evalIRProgBlocks]
  simp only [syscallInitEntry, findBlock?, List.find?, beq_self_eq_true, ↓reduceIte,
    evalIRProgBlocks.evalIRProgStmts, hFindB, hFindA,
    show (#[].size == siblingSpillB.params.size) = true from rfl,
    show (#[].size == syscallInitHelperA.params.size) = true from rfl, List.map, evalIRTerm]
  have hB' := hB
  dsimp only [ir0, syscallInitEntry] at hB'
  rw [hB']
  dsimp only
  have hA' := hEvA
  dsimp only [irA0, retState, ir0, syscallInitEntry] at hA'
  rw [hA']
  rfl
theorem syscallInit_readback_accepted (mem : UInt64 → UInt8) (host : Host) :
    siblingSpillBCert.alloc.locs.isEmpty = false ∧
    checkSpillProgFrame syscallInitFrameCert syscallInitEntryCert syscallInitHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) syscallInitSpillCert syscallInitProg = true ∧
    checkSpillProgFrame syscallInitFrameCert syscallInitEntryCert syscallInitHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) syscallInitSpillCert
      { syscallInitProg with
        helpers := #[siblingSpillB, { syscallInitHelperA with
          blocks := #[{ id := 0, stmts := #[.stackAddr 10 (-8), .loadStack .b8 14 (-8)], term := .ret 14 }] }] } =
      false ∧
    AccessSafe syscallInitProg syscallInitEntryCert syscallInitHelperCerts
      (witnessInput syscallInitProg syscallInitFrameCert syscallInitEntryCert syscallInitHelperCerts mem host) ∧
    FrameSafe syscallInitProg syscallInitEntryCert syscallInitHelperCerts
      (witnessInput syscallInitProg syscallInitFrameCert syscallInitEntryCert syscallInitHelperCerts mem host) :=
  ⟨by simp [siblingSpillBCert, mkSpillFuncCert, Std.HashMap.isEmpty_insert], syscallInit_check.1, syscallInit_check.2,
   witness_frame_discharge syscallInitSpillCert (by decide) (by decide) (by decide) (by decide)
     syscallInit_check.1 rfl rfl rfl (fun _ hk => absurd hk (Nat.not_lt_zero _)) (by decide)
     (emptyRodata_preservesRodata rfl) rfl⟩
/-- Callee-initialized caller stack buffer witness (`#110` Item 1 / Stage 2F-1): sibling helper B
    runs FIRST with a real machine spill (`[-64, 0)`), then helper A allocates `[-8, 0)`, calls
    `writePtr(p)` (`calleeWrites := [(-4104, -4096)]`) writing `7`, and reads `[-8]` back via
    `loadStack .b8 12 (-8)`. -/
def writePtrCallee : Func :=
  { name := "writePtr", labelPrefix := "writePtr", isEntry := false, params := #[20],
    stackAllocBytes := 0, nextVReg := 22,
    blocks := #[{ id := 0, stmts := #[.constImm 21 7, .store .b8 20 0 21], term := .ret 21 }] }
def calleeInitHelperA : Func :=
  { name := "calA", labelPrefix := "calA", isEntry := false, params := #[],
    stackAllocBytes := 8, nextVReg := 13,
    blocks := #[{ id := 0,
                  stmts := #[.stackAddr 10 (-8), .call (some 11) "writePtr" #[10], .loadStack .b8 12 (-8)],
                  term := .ret 12 }] }
def calleeInitEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 0, nextVReg := 2,
    blocks := #[{ id := 0,
                  stmts := #[.call none "siblingB" #[], .call (some 1) "calA" #[]],
                  term := .ret 1 }] }
def calleeInitProg : Program :=
  { entry := calleeInitEntry, helpers := #[siblingSpillB, writePtrCallee, calleeInitHelperA], rodata := .empty }
def calleeInitEntryCert : FuncCert :=
  mkSpillFuncCert calleeInitEntry 0 0 [(0, .reg .r1), (1, .reg .r2)]
def calleeInitHelperCerts : List FuncCert :=
  [siblingSpillBCert,
   mkSpillFuncCert writePtrCallee 0 0 [(20, .reg .r1), (21, .reg .r2)],
   mkSpillFuncCert calleeInitHelperA 8 0 [(10, .reg .r1), (11, .reg .r2), (12, .reg .r1)]]
def calleeInitFrameCert : FrameLayoutCert :=
  { maxDepth := 2, maxFrameBytes := 64, entryRank := 2,
    helperRanks := [("calA", 1), ("siblingB", 0), ("writePtr", 0)] }
def calleeInitSpillCert : SpillProgCert :=
  ⟨0x200000000,
   ⟨[(0, ⟨[(0, .inputPtr 0 0)], [], [], []⟩)],
     ⟨#[0], ⟨[(0, .inputPtr 0 0)], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩,
     [], [], [], [], false, [], [], [], []⟩,
   [("siblingB", ⟨[(0, ⟨[], [], [], []⟩)], ⟨#[], ⟨[], [], [], []⟩, .const 99, [], [], false, false, .unknown, .unknown⟩,
      [], [], [], [], false, [], [], [], []⟩),
    ("writePtr", ⟨[(0, ⟨[(20, .stackPtr (-4104) (-4096) (-4104) (-4104))], [], [], []⟩)],
      ⟨#[20], ⟨[(20, .stackPtr (-4104) (-4096) (-4104) (-4104))], [], [], []⟩,
        .const 7, [], [(-4104, -4096)], false, false, .unknown, .unknown⟩, [], [], [], [], false, [], [], [], []⟩),
    ("calA", ⟨[(0, ⟨[], [], [], []⟩)], ⟨#[], ⟨[], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩,
      [], [], [], [], false, [], [], [], []⟩)], false, none, ⟨#[], []⟩⟩
private theorem calleeInit_check :
    checkSpillProgFrame calleeInitFrameCert calleeInitEntryCert calleeInitHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) calleeInitSpillCert calleeInitProg = true ∧
    checkSpillProgFrame calleeInitFrameCert calleeInitEntryCert calleeInitHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int)
      { calleeInitSpillCert with
        helpers := [("siblingB", ⟨[(0, ⟨[], [], [], []⟩)],
          ⟨#[], ⟨[], [], [], []⟩, .const 99, [], [], false, false, .unknown, .unknown⟩, [], [], [], [], false, [],
            [], [], []⟩),
          ("writePtr", ⟨[(0, ⟨[(20, .stackPtr (-4104) (-4096) (-4104) (-4104))], [], [], []⟩)],
            ⟨#[20], ⟨[(20, .stackPtr (-4104) (-4096) (-4104) (-4104))], [], [], []⟩,
              .const 7, [], [], false, false, .unknown, .unknown⟩, [], [], [], [], false, [], [], [], []⟩),
          ("calA", ⟨[(0, ⟨[], [], [], []⟩)], ⟨#[], ⟨[], [], [], []⟩, .unknown, [], [], false, false, .unknown,
            .unknown⟩,
            [], [], [], [], false, [], [], [], []⟩)] }
      calleeInitProg = false := by
  decide +kernel
/-- Connected `ReachD` trace for `calleeInitProg`: sibling B runs FIRST and dirties `bufByte`
    (`Dpre bufByte`), then `calA` calls `writePtr(bufByte)` clearing `bufByte` (`¬ Dpost bufByte`),
    reads back `7`, and returns `7` from `entry`. -/
theorem calleeInit_reachD_trace (mem : UInt64 → UInt8) (host : Host) :
    let x := witnessInput calleeInitProg calleeInitFrameCert calleeInitEntryCert
      calleeInitHelperCerts mem host
    let sp1 := x.initStackSp + 4096
    let bufByte := sp1 + signExt16 (-8)
    (∃ fcA Dpre irPre Dpost irPost,
      ReachD calleeInitProg calleeInitEntryCert calleeInitHelperCerts x calleeInitHelperA fcA 1
        [(x.initStackSp, 0, 0)] Dpre
        (.stmts [.call (some 11) "writePtr" #[10], .loadStack .b8 12 (-8)]) irPre host ∧
      Dpre bufByte ∧
      ReachD calleeInitProg calleeInitEntryCert calleeInitHelperCerts x calleeInitHelperA fcA 1
        [(x.initStackSp, 0, 0)] Dpost (.stmts [.loadStack .b8 12 (-8)]) irPost host ∧
      ¬ Dpost bufByte ∧
      loadBytes irPost.mem bufByte .b8 = 7) ∧
    (∃ mem', evalIRProgBlocks calleeInitProg CompileProofs.solanaSyscallSem calleeInitEntry 3 0
      (initFuncIRState calleeInitEntry [x.ptr] x.initMem x.initStackSp x.rodataBase calleeInitProg.rodata)
      host = .halted 7 mem' host) := by
  let x := witnessInput calleeInitProg calleeInitFrameCert calleeInitEntryCert
    calleeInitHelperCerts mem host
  let ir0 := initFuncIRState calleeInitEntry [x.ptr] x.initMem x.initStackSp x.rodataBase calleeInitProg.rodata
  have hE : ReachD calleeInitProg calleeInitEntryCert calleeInitHelperCerts x calleeInitEntry
      calleeInitEntryCert 0 [] (ActiveAndSaved calleeInitEntryCert x.initStackSp [])
      (.stmts calleeInitEntry.blocks[0]!.stmts.toList) ir0 host :=
    .body .entry rfl
  have hB := siblingSpillB_halted calleeInitProg 0 ir0.mem (ir0.stackPtr + 4096) ir0.rodataBase
    ir0.rodataBytes host
  have hAfterB := ReachD.resume hE rfl rfl hB
  let irA0 := initFuncIRState calleeInitHelperA ([] : List UInt64) (retState ir0 none 99 ir0.mem).mem
    ((retState ir0 none 99 ir0.mem).stackPtr + 4096)
    (retState ir0 none 99 ir0.mem).rodataBase (retState ir0 none 99 ir0.mem).rodataBytes
  let D0 := fun a =>
    callNextDirty calleeInitProg calleeInitHelperCerts x calleeInitEntryCert 0 []
      (ActiveAndSaved calleeInitEntryCert x.initStackSp []) ir0 host siblingSpillB #[] 1 a ∨
    inFrameSpill ((retState ir0 none 99 ir0.mem).stackPtr + 4096)
      (fcBase calleeInitHelperCerts[2]) (fcTotal calleeInitHelperCerts[2]) a
  have hA0 : ReachD calleeInitProg calleeInitEntryCert calleeInitHelperCerts x calleeInitHelperA
      calleeInitHelperCerts[2] 1 [((retState ir0 none 99 ir0.mem).stackPtr, 0, 0)] D0
      (.stmts calleeInitHelperA.blocks[0]!.stmts.toList) irA0 host :=
    .body (.callee hAfterB rfl rfl (by simp [calleeInitHelperCerts]) rfl) rfl
  let irPre := irA0.setVReg 10 (irA0.stackPtr + signExt16 (-8))
  have hA1 : ReachD calleeInitProg calleeInitEntryCert calleeInitHelperCerts x calleeInitHelperA
      calleeInitHelperCerts[2] 1 [((retState ir0 none 99 ir0.mem).stackPtr, 0, 0)]
      (stmtNextDirty D0 irA0 (.stackAddr 10 (-8)))
      (.stmts [.call (some 11) "writePtr" #[10], .loadStack .b8 12 (-8)]) irPre host :=
    ReachD.plain hA0 rfl
  have hPre10 : irPre.vregs 10 = x.initStackSp + 4096 + signExt16 (-8) := rfl
  let memW := storeBytes irPre.mem (x.initStackSp + 4096 + signExt16 (-8)) .b8 7
  have hEvW : evalIRProgBlocks calleeInitProg CompileProofs.solanaSyscallSem writePtrCallee 1 0
      (initFuncIRState writePtrCallee [irPre.vregs 10] irPre.mem (irPre.stackPtr + 4096)
        irPre.rodataBase irPre.rodataBytes) host = .halted 7 memW host := by
    simp [evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts, findBlock?, evalIRStmt,
      evalIRTerm, initFuncIRState, bindParallelVals, IRState.setVReg, writePtrCallee, hPre10,
      show signExt16 0 = 0 from by decide, memW]
  have hMemW : loadBytes memW (x.initStackSp + 4096 + signExt16 (-8)) .b8 = 7 :=
    loadBytes_storeBytes_b8_same _ _ 7
  have hA2 := ReachD.resume hA1 rfl rfl hEvW
  have hDirty : LaterSpills x calleeInitHelperCerts 0 (x.initStackSp + 4096 + signExt16 (-8)) :=
    laterSpill_siblingB x rfl (List.mem_cons_self ..)
      ⟨by decide, by decide, List.mem_filter.mpr ⟨List.mem_cons_self .., rfl⟩⟩
  have hNotPost : ¬ callNextDirty calleeInitProg calleeInitHelperCerts x calleeInitHelperCerts[2] 1
      [((retState ir0 none 99 ir0.mem).stackPtr, 0, 0)]
      (stmtNextDirty D0 irA0 (.stackAddr 10 (-8))) irPre host writePtrCallee #[10] 1
      (x.initStackSp + 4096 + signExt16 (-8)) := by
    rintro (hBlk | ⟨_, hAct⟩ | hLat)
    · simp only [evalIRBlocksDirty, findBlock?, List.find?, beq_self_eq_true, ↓reduceIte,
        evalIRStmtsDirtyWith, writePtrCallee, evalIRStmt, evalIRTerm, initFuncIRState,
        IRState.setVReg, stmtNextDirty, stmtIsStore, stmtCleared] at hBlk
      exact hBlk.2 ⟨0, by decide, by simp [bindParallelVals, hPre10, show signExt16 0 = 0 from by decide]⟩
    · rcases hAct with ⟨off, k, hLo, hHi, _, _⟩ | ⟨fr, hFr, ⟨off, k, hLo, hHi, _, _⟩⟩
      · simp only [show fcTotal calleeInitHelperCerts[2] = 8 from by decide,
          show fcBase calleeInitHelperCerts[2] = 8 from by decide] at hLo hHi
        omega
      · simp only [List.mem_singleton] at hFr
        subst hFr
        dsimp only at hLo hHi
        omega
    · exact laterSpills_ge_caller (fcert := calleeInitFrameCert) (ec := calleeInitEntryCert) (by decide) (by decide)
        (by rw [show x.initStackSp = STACK_MEM_LO + 4096 from rfl]
            decide) rfl (by decide) _
        (by rw [show x.initStackSp = STACK_MEM_LO + 4096 from rfl]
            decide) hLat
  refine ⟨⟨_, _, irPre, _, _, hA1, Or.inl (Or.inr (Or.inr hDirty)), hA2, hNotPost, hMemW⟩, memW, ?_⟩
  have hB2 := siblingSpillB_halted calleeInitProg 1 ir0.mem (ir0.stackPtr + 4096) ir0.rodataBase
    ir0.rodataBytes host
  have hFindB : findHelper? calleeInitProg.helpers.toList "siblingB" = some siblingSpillB := rfl
  have hFindW : findHelper? calleeInitProg.helpers.toList "writePtr" = some writePtrCallee := rfl
  have hFindA : findHelper? calleeInitProg.helpers.toList "calA" = some calleeInitHelperA := rfl
  have hEvA : evalIRProgBlocks calleeInitProg CompileProofs.solanaSyscallSem calleeInitHelperA 2 0
      irA0 host = .halted 7 memW host := by
    rw [evalIRProgBlocks]
    simp only [calleeInitHelperA, findBlock?, List.find?, beq_self_eq_true, ↓reduceIte,
      evalIRProgBlocks.evalIRProgStmts, evalIRStmt, hFindW,
      show (#[10].size == writePtrCallee.params.size) = true from rfl, List.map, evalIRTerm]
    have hPreEq : irA0.setVReg 10 (irA0.stackPtr + signExt16 (-8)) = irPre := rfl
    have hW' : evalIRProgBlocks calleeInitProg CompileProofs.solanaSyscallSem writePtrCallee 1 0
        (initFuncIRState writePtrCallee [irPre.vregs 10] irPre.mem (irPre.stackPtr + 4096)
          irPre.rodataBase irPre.rodataBytes) host = .halted 7 memW host := hEvW
    simp only [hPreEq]
    rw [hW']
    dsimp only
    simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, IRState.setMem,
      show irPre.stackPtr = x.initStackSp + 4096 from rfl, hMemW]
  rw [evalIRProgBlocks]
  simp only [calleeInitEntry, findBlock?, List.find?, beq_self_eq_true, ↓reduceIte,
    evalIRProgBlocks.evalIRProgStmts, hFindB, hFindA,
    show (#[].size == siblingSpillB.params.size) = true from rfl,
    show (#[].size == calleeInitHelperA.params.size) = true from rfl, List.map, evalIRTerm]
  have hB' := hB2
  dsimp only [ir0, calleeInitEntry] at hB'
  rw [hB']
  dsimp only
  have hA' := hEvA
  dsimp only [irA0, retState, ir0, calleeInitEntry] at hA'
  rw [hA']
  rfl
theorem calleeInit_readback_accepted (mem : UInt64 → UInt8) (host : Host) :
    siblingSpillBCert.alloc.locs.isEmpty = false ∧
    validateProgramRefinement calleeInitProg calleeInitEntryCert calleeInitHelperCerts = true ∧
    checkSpillProgFrame calleeInitFrameCert calleeInitEntryCert calleeInitHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) calleeInitSpillCert calleeInitProg = true ∧
    checkSpillProgFrame calleeInitFrameCert calleeInitEntryCert calleeInitHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int)
      { calleeInitSpillCert with
        helpers := [("siblingB", ⟨[(0, ⟨[], [], [], []⟩)],
          ⟨#[], ⟨[], [], [], []⟩, .const 99, [], [], false, false, .unknown, .unknown⟩, [], [], [], [], false, [],
            [], [], []⟩),
          ("writePtr", ⟨[(0, ⟨[(20, .stackPtr (-4104) (-4096) (-4104) (-4104))], [], [], []⟩)],
            ⟨#[20], ⟨[(20, .stackPtr (-4104) (-4096) (-4104) (-4104))], [], [], []⟩,
              .const 7, [], [], false, false, .unknown, .unknown⟩, [], [], [], [], false, [], [], [], []⟩),
          ("calA", ⟨[(0, ⟨[], [], [], []⟩)], ⟨#[], ⟨[], [], [], []⟩, .unknown, [], [], false, false, .unknown,
            .unknown⟩,
            [], [], [], [], false, [], [], [], []⟩)] }
      calleeInitProg = false ∧
    AccessSafe calleeInitProg calleeInitEntryCert calleeInitHelperCerts
      (witnessInput calleeInitProg calleeInitFrameCert calleeInitEntryCert calleeInitHelperCerts mem host) ∧
    FrameSafe calleeInitProg calleeInitEntryCert calleeInitHelperCerts
      (witnessInput calleeInitProg calleeInitFrameCert calleeInitEntryCert calleeInitHelperCerts mem host) :=
  ⟨by simp [siblingSpillBCert, mkSpillFuncCert, Std.HashMap.isEmpty_insert], by cbv,
   calleeInit_check.1, calleeInit_check.2,
   witness_frame_discharge calleeInitSpillCert (by decide) (by decide) (by decide) (by decide)
     calleeInit_check.1 rfl rfl rfl (fun _ hk => absurd hk (Nat.not_lt_zero _)) (by decide)
     (emptyRodata_preservesRodata rfl) rfl⟩
def parseIxOnlyBb7 : Block :=
  { id := 7,
    stmts := #[.load .b8 9 4 80, .binImm .add64 10 9 10343, .binImm .and64 11 10 (-8),
               .binOp .add64 12 4 11, .binImm .add64 13 5 1],
    term := .jmp 5 #[12, 13] }
/-- Concrete unguarded looping `parseIxOnly` witness (`#110` Stage 2E-B):
    loops over serialized accounts (`bb5` → `bb6` → `bb7`/`bb8` → `bb5` → `bb10`) WITHOUT
    any `dataLen ≤ 10485760` runtime guard in `bb7`, backed by `useAccWalk = true` (`SpillWalkSpec`). -/
def parseIxOnlyEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 0, nextVReg := 15,
    blocks := #[
      { id := 0,
        stmts := #[.load .b8 1 0 0, .binImm .add64 2 0 8, .constImm 3 0],
        term := .jmp 5 #[2, 3] },
      { id := 5, params := #[4, 5],
        stmts := #[],
        term := .brCmp .ult 5 1 6 #[] 10 #[] },
      { id := 6,
        stmts := #[.load .b1 6 4 0],
        term := .brCmpImm .eq 6 255 7 #[] 8 #[] },
      { id := 8,
        stmts := #[.binImm .add64 7 4 8, .binImm .add64 8 5 1],
        term := .jmp 5 #[7, 8] },
      parseIxOnlyBb7,
      { id := 10,
        stmts := #[.load .b8 14 4 0],
        term := .ret 14 }] }
def parseIxOnlyProg : Program := { entry := parseIxOnlyEntry, helpers := #[], rodata := .empty }
def parseIxOnlyCert : FuncCert := mkSpillFuncCert parseIxOnlyEntry 16
def parseIxOnlyFrameCert : FrameLayoutCert :=
  { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
def parseIxOnlySpillCert : SpillProgCert :=
  { frameLo := 0x200000000,
    useAccWalk := true,
    entry :=
      ⟨[(0, ⟨[(0, .inputPtr 0 0)], [], [], []⟩),
        (5, ⟨[(4, .accWalk false .any), (5, .accIdx (.up 0 18446744073709551615) false false),
          (1, .accCount)], [], [], []⟩),
        (6, ⟨[(4, .accWalk false .inBounds), (5, .accIdx (.up 0 18446744073709551615) false true),
          (1, .accCount)], [], [], []⟩),
        (8, ⟨[(4, .accWalk false .dup), (5, .accIdx (.up 0 18446744073709551615) false true),
          (1, .accCount)], [], [], []⟩),
        (7, ⟨[(4, .accWalk false .nonDup), (5, .accIdx (.up 0 18446744073709551615) false true),
          (1, .accCount)], [], [], []⟩),
        (10, ⟨[(4, .accWalk false .atEnd), (5, .accIdx (.up 0 18446744073709551615) false false),
          (1, .accCount)], [], [], []⟩)],
       ⟨#[0], ⟨[(0, .inputPtr 0 0)], [], [], []⟩, .unknown, [], [], false, false, .unknown, .unknown⟩,
       [], [], [], [], false, [], [], [], []⟩,
    helpers := [] }
theorem parseIxOnly_checkSpillProgFrame :
    checkSpillProgFrame parseIxOnlyFrameCert parseIxOnlyCert []
      ((STACK_MEM_LO + 4096).toNat : Int) parseIxOnlySpillCert parseIxOnlyProg = true := by
  decide +kernel
theorem parseIxOnly_access_and_frame {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen) (x : Input)
    (hxMem : x.initMem = s.mem) (hxPtr : x.ptr = ACC_MEM_LO)
    (hSp : x.initStackSp = STACK_MEM_LO + 4096)
    (hRo : x.rodataBase.toNat ≤ STACK_MEM_LO.toNat)
    (hPriv : x.privateRegion = frameSpillPrivate parseIxOnlyProg parseIxOnlyFrameCert
      parseIxOnlyCert [] x.initStackSp) :
    AccessSafe parseIxOnlyProg parseIxOnlyCert [] x ∧
    FrameSafe parseIxOnlyProg parseIxOnlyCert [] x := by
  let ws : SpillWalkSpec := ⟨s, accs, ixLen, hv⟩
  have hInit : SpillEnvModels (x.initStackSp.toNat : Int) parseIxOnlySpillCert.frameLo
      parseIxOnlySpillCert.entry.summary.calleeEntry
      (initFuncIRState parseIxOnlyProg.entry [x.ptr] x.initMem x.initStackSp x.rodataBase
        parseIxOnlyProg.rodata) (some ws) :=
    initEntry_models_walk (some ws) (fun _ hEq a _ => (Option.some.inj hEq) ▸ congrFun hxMem a) rfl rfl rfl
      (hxPtr ▸ ⟨by decide, by decide⟩)
  exact reach_access_disjoint_frameSpills_walk (some ws) rfl (by decide) (by decide)
    (hSp ▸ show STACK_MEM_LO.toNat + 64 ≤ (STACK_MEM_LO + 4096).toNat from by decide)
    (hSp ▸ show (STACK_MEM_LO + 4096).toNat + 4096 * 0 ≤ STACK_MEM_HI.toNat from by decide)
    (hSp ▸ parseIxOnly_checkSpillProgFrame) hPriv hInit (fun h => by cases h)
    (fun _ hk => absurd hk (Nat.not_lt_zero _))
    (by simpa [parseIxOnlyProg] using hRo)
    (Or.inl (noSyscalls_preservesRodata (by decide)))
private def parseIxOnlySetBlk (idx : Nat) (b : Block) : Program :=
  { parseIxOnlyProg with entry := { parseIxOnlyEntry with blocks := parseIxOnlyEntry.blocks.set! idx b } }
private def parseIxOnlyMutBb7 (f : Array Stmt → Array Stmt) : Program :=
  parseIxOnlySetBlk 4 { parseIxOnlyBb7 with stmts := f parseIxOnlyBb7.stmts }
private def parseIxOnlyInsert1 (s : Stmt) (xs : Array Stmt) : Array Stmt :=
  #[xs[0]!, s] ++ xs.extract 1 xs.size
theorem parseIxOnly_negative_rejected :
    let chk := checkSpillProgFrame parseIxOnlyFrameCert parseIxOnlyCert []
      ((STACK_MEM_LO + 4096).toNat : Int)
    chk parseIxOnlySpillCert
      (parseIxOnlySetBlk 2 { id := 6, stmts := #[.load .b1 6 4 0], term := .jmp 7 #[] }) = false ∧
    chk parseIxOnlySpillCert (parseIxOnlyMutBb7 (parseIxOnlyInsert1 (.storeImm .b8 4 0 0))) = false ∧
    chk parseIxOnlySpillCert (parseIxOnlyMutBb7 (·.set! 1 (.binImm .add64 10 9 10344))) = false ∧
    chk parseIxOnlySpillCert
      (parseIxOnlyMutBb7 (parseIxOnlyInsert1 (.syscall none "sol_invoke_signed_c" #[]))) = false ∧
    chk { parseIxOnlySpillCert with useAccWalk := false } parseIxOnlyProg = false := by
  decide +kernel
end LeanSVM.Compiler.SpillReachability
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillReachability.")
