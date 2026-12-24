/-
  LeanSVM.Compiler.DataLenBoundsInfer
  Infers helper contracts from call sites (`aeyakovenko/lean-svm#136`).  Each call site that no
  earlier contract accepts yields a new one from its argument kinds and length bounds, so one
  helper can be certified separately for each account it is applied to.

  Untrusted: the result is re-validated by `checkDataLenBounds`.
-/
import LeanSVM.Compiler.DataLenBoundsSynth

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler

/-- Contracts found so far, keyed by helper label. -/
abbrev HelperCerts := List (String × FuncDataLenCert)

/-- Extend the contracts so that the call statement `s` is accepted from `env`, if possible. -/
abbrev CallResolver := HelperCerts → Stmt → DataLenEnv → HelperCerts

/-- Step through a block, resolving each call before it is checked. -/
private def inferStmts (numSlots rank : Nat) (helpers : List Func) (resolve : CallResolver) :
    List Stmt → DataLenEnv → HelperCerts → Option (DataLenEnv × HelperCerts)
  | [], env, acc => some (env, acc)
  | s :: rest, env, acc =>
    let acc' := resolve acc s env
    match checkAndStepStmt numSlots rank helpers acc' env s with
    | some env' => inferStmts numSlots rank helpers resolve rest env' acc'
    | none => none

/-- `synthFuncWorklist` with calls resolved on the way. -/
private def inferWorklist (numSlots rank : Nat) (helpers : List Func) (resolve : CallResolver)
    (blocks : List Block) :
    Nat → List (BlockId × DataLenEnv) → List BlockId → HelperCerts →
      Option (List (BlockId × DataLenEnv) × HelperCerts)
  | 0, _, _, _ => none
  | _ + 1, envMap, [], acc => some (envMap, acc)
  | fuel + 1, envMap, bid :: rest, acc =>
    match findBlockById? blocks bid, assocGet envMap bid with
    | some blk, some env0 =>
      match inferStmts numSlots rank helpers resolve blk.stmts.toList env0 acc with
      | none => none
      | some (env1, acc') =>
        match propagateTerm blocks blk env1 envMap rest with
        | none => none
        | some (envMap', wl') =>
          inferWorklist numSlots rank helpers resolve blocks fuel envMap' wl' acc'
    | _, _ => none

/-- Join of the kinds returned by the reachable `ret` terminators of `f`. -/
private def inferRetKind (numSlots rank : Nat) (helpers : List Func) (acc : HelperCerts)
    (f : Func) (envMap : List (BlockId × DataLenEnv)) : PtrKind :=
  let kinds := f.blocks.toList.filterMap fun blk =>
    match blk.term, assocGet envMap blk.id with
    | .ret v, some env0 =>
      (checkAndStepStmts numSlots rank helpers acc blk.stmts.toList env0).map (·.getReg v)
    | _, _ => none
  match kinds with
  | [] => .unknown
  | k :: ks => ks.foldl PtrKind.join k

/-- Infer a certificate for `f` under the contract in `c` (its `blocks` and `retKind` are
    ignored), returning it with the callee contracts found. -/
private def inferFunc (numSlots : Nat) (helpers : List Func) (resolve : CallResolver)
    (f : Func) (c : FuncDataLenCert) (acc : HelperCerts) :
    Option (FuncDataLenCert × HelperCerts) :=
  let initEnv := entryEnv f c
  let fuel := (f.blocks.size + 1) * 32
  match inferWorklist numSlots c.rank helpers resolve f.blocks.toList fuel [(0, initEnv)] [0] acc with
  | none => none
  | some (envMap, acc') =>
    some ({ c with
              retKind := inferRetKind numSlots c.rank helpers acc' f envMap
              blocks := envMap }, acc')

/-- A contract that requires no walk facts and promises none. -/
private def isFlat (c : FuncDataLenCert) : Bool := c.paramWalk.isEmpty && c.retAfter.isNone

/-- Add a contract.  Flat ones stay in front, because a call takes its result kind from the first
    contract that accepts it. -/
private def addContract (acc : HelperCerts) (lbl : String) (c : FuncDataLenCert) : HelperCerts :=
  if isFlat c then
    acc.filter (fun p => isFlat p.2) ++ [(lbl, c)] ++ acc.filter (fun p => !isFlat p.2)
  else acc ++ [(lbl, c)]

/-- The facts about loop indices that `env` shows of the arguments, said of the parameters. -/
private def rangeFacts (env : DataLenEnv) (hf : Func) (args : Array VReg) :
    List (Nat × WalkFact) :=
  (List.range args.size).filterMap fun i =>
    match args[i]?.bind (walkGet env.walk) with
    | some (.ixFits c k) => some (i, .ixFits c k)
    | some (.below r) =>
      ((List.range args.size).find? fun j => args[j]? == some r).bind fun j =>
        hf.params[j]?.map fun p => (i, .below p)
    | _ =>
      -- A constant offset followed by a constant count of words: a countdown loop over them.
      match (args[i]?.map env.getReg), (args[i + 1]?.map env.getReg), hf.params[i + 1]? with
      | some (.constVal off), some (.constVal n), some p =>
        if 0 < n.toNat ∧ off.toNat + 8 * n.toNat ≤ 10485760 then
          some (i, .sumLe 8 (off.toNat + 8 * n.toNat) p)
        else none
      | _, _, _ => none

/-- The boundary `env` shows the value of `a` to be at. -/
private def boundaryOf (env : DataLenEnv) (a : VReg) : Option Nat :=
  match walkGet env.walk a, env.getReg a with
  | some (.first k), _ => some k
  | _, .slotBase k => some k
  | _, _ => none

/-- `k`, if `env` shows the value of `a` to be `n - k`. -/
private def countOf (env : DataLenEnv) (a : VReg) : Option Nat :=
  match walkGet env.walk a with
  | some (.numDec k) => some k
  | _ => if env.getReg a == .numAccs then some 0 else none

/-- The contracts about the account walk that a call may be checked under: the parameter facts
    and the header parameter.  One says that the callee returns the boundary after the account
    in its first argument.  The other is a walk of `n - k` accounts from boundary `k`. -/
private def walkShapes (env : DataLenEnv) (hf : Func) (args : Array VReg) :
    List (List (Nat × WalkFact) × Option VReg) :=
  let step :=
    match args[0]?, hf.params[0]? with
    | some a, some p => if argSatisfies env a .hdr then [([(0, .hdr)], some p)] else []
    | _, _ => []
  let walk := (List.range args.size).findSome? fun i =>
    (args[i]?.bind (boundaryOf env)).bind fun k =>
      ((List.range args.size).find? fun j => args[j]?.bind (countOf env) == some k).map fun j =>
        ([(i, .first k), (j, .numDec k)], none)
  step ++ walk.toList

/-- Resolve calls made by a function of rank `depth`.  Its callees get rank `depth - 1`. -/
private def inferCall (numSlots : Nat) (helpers : List Func) : Nat → CallResolver
  | 0, acc, _, _ => acc
  | depth + 1, acc, .call _ lbl args, env =>
    match helpers.find? (fun h => h.labelPrefix == lbl) with
    | none => acc
    | some hf =>
      if !funcHasNoCpi hf then acc else
      let resolve := inferCall numSlots helpers depth
      let ranges := rangeFacts env hf args
      -- The contract from what the arguments are at this call, without walking accounts.
      let flat : FuncDataLenCert :=
        { paramKinds := args.map env.getReg
          paramMinLens := env.minLen
          paramPreCpi := env.preCpi
          paramWalk := ranges
          rank := depth
          blocks := [] }
      let accFlat :=
        if acc.any (fun p => p.1 == lbl && p.2.retAfter.isNone && p.2.paramWalk == ranges &&
            callAccepts (depth + 1) env hf args p.2)
        then acc
        else match inferFunc numSlots helpers resolve hf flat acc with
          | some (hc, acc') => addContract acc' lbl hc
          | none => acc
      (walkShapes env hf args).foldl (fun acc (facts, header) =>
        if acc.any (fun p => p.1 == lbl && p.2.paramWalk == facts &&
            callAccepts (depth + 1) env hf args p.2) then acc
        else
          let c : FuncDataLenCert :=
            { paramKinds := Array.replicate args.size .unknown
              paramPreCpi := env.preCpi
              rank := depth
              blocks := []
              paramWalk := facts
              retAfter := header }
          match inferFunc numSlots helpers resolve hf c acc with
          | some (hc, acc') =>
            if checkFuncDataLenBounds numSlots helpers acc' hf hc then addContract acc' lbl hc
            else acc
          | none => acc) accFlat
  | _ + 1, acc, _, _ => acc

/-- Deepest helper call chain that is inferred. -/
abbrev maxInferDepth : Nat := 8

/-- Infer an entry certificate and helper contracts for `prog` with at most `maxSlots` account
    slots, keeping the smallest account count `checkDataLenBounds` accepts. -/
private def inferAtMaxSlots (prog : Program) (maxSlots : Nat) : Option DataLenBoundsCert :=
  let helpers := prog.helpers.toList
  let entry : FuncDataLenCert :=
    { paramKinds :=
        if prog.entry.params.size == 0 then #[]
        else #[.inputPtr] ++ Array.replicate (prog.entry.params.size - 1) .unknown
      rank := maxInferDepth
      blocks := [] }
  match inferFunc maxSlots helpers (inferCall maxSlots helpers maxInferDepth) prog.entry entry [] with
  | none => none
  | some (ecert, hcerts) =>
    let used := hcerts.foldl (fun a p => max a (neededSlotsOfBlocks p.2.blocks))
      (neededSlotsOfBlocks ecert.blocks)
    let cands := (List.range (maxSlots + 1)).filter (fun n => used ≤ n)
    -- Without helper contracts no call is accepted, so the entry needs no stack rank.
    let entry' := { ecert with rank := if hcerts.isEmpty then 0 else ecert.rank }
    let certAt (n : Nat) : DataLenBoundsCert := { minSlots := n, entry := entry', helpers := hcerts }
    (cands.find? (fun n => checkDataLenBounds (certAt n) prog)).map certAt

/-- Synthesize a certificate whose helper contracts are inferred from call sites.  Slot limits are
    tried in increasing order, so that the walk past the last account a program names is not
    typed as a further account. -/
def inferDataLenBoundsCert (prog : Program) (maxSlots : Nat := 16) : Option DataLenBoundsCert :=
  (List.range maxSlots).findSome? (fun i => inferAtMaxSlots prog (i + 1))

end LeanSVM.Compiler.DataLenBounds
