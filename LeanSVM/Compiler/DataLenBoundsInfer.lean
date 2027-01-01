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

/-- Join of the bytes taken at the reachable returns of `f`, which starts with `start` bytes taken. -/
private def inferRetUsed (numSlots rank : Nat) (helpers : List Func) (acc : HelperCerts)
    (f : Func) (envMap : List (BlockId × DataLenEnv)) (start : Option Nat) : Option Nat :=
  let ends := f.blocks.toList.filterMap fun blk =>
    match blk.term, assocGet envMap blk.id with
    | .ret _, some env0 | .retTagWord _ _, some env0 =>
      (checkAndStepStmts numSlots rank helpers acc blk.stmts.toList env0).map (·.used)
    | _, _ => none
  ends.foldl usedJoin start

/-- Infer a certificate for `f` under the contract in `c` (its `blocks`, `retKind` and `retUsed` are
    ignored), returning it with the callee contracts found. -/
private def inferFunc (numSlots : Nat) (helpers : List Func) (resolve : CallResolver)
    (f : Func) (c : FuncDataLenCert) (acc : HelperCerts) :
    Option (FuncDataLenCert × HelperCerts) :=
  let initEnv := DataLenEnv.ofParams f.params c.paramKinds c.paramMinLens c.paramPreCpi c.paramUsed
  let fuel := (f.blocks.size + 1) * 32
  match inferWorklist numSlots c.rank helpers resolve f.blocks.toList fuel [(0, initEnv)] [0] acc with
  | none => none
  | some (envMap, acc') =>
    some ({ c with
              retKind := inferRetKind numSlots c.rank helpers acc' f envMap
              retUsed := inferRetUsed numSlots c.rank helpers acc' f envMap c.paramUsed
              blocks := envMap }, acc')

/-- Resolve calls made by a function of rank `depth`.  Its callees get rank `depth - 1`. -/
private def inferCall (numSlots : Nat) (helpers : List Func) : Nat → CallResolver
  | 0, acc, _, _ => acc
  | depth + 1, acc, .call _ lbl args, env
  | depth + 1, acc, .callTagWord _ _ lbl args, env =>
    match helpers.find? (fun h => h.labelPrefix == lbl) with
    | none => acc
    | some hf =>
      if acc.any (fun p => p.1 == lbl && callAccepts (depth + 1) env hf args p.2) then acc
      else if funcHasNoCpi hf then
        let c : FuncDataLenCert :=
          { paramKinds := args.map env.getReg
            paramMinLens := env.minLen
            paramPreCpi := env.preCpi
            rank := depth
            paramUsed := env.used
            blocks := [] }
        match inferFunc numSlots helpers (inferCall numSlots helpers depth) hf c acc with
        | some (hc, acc') => acc' ++ [(lbl, hc)]
        | none => acc
      else acc
  | _ + 1, acc, _, _ => acc

/-- Deepest helper call chain that is inferred. -/
abbrev maxInferDepth : Nat := 8

/-- Infer an entry certificate and helper contracts for `prog` with at most `maxSlots` account
    slots, keeping the smallest account count `checkDataLenBounds` accepts.  `used` is the bound on the
    bytes `alloc` has taken at the start. -/
private def inferAtMaxSlots (prog : Program) (used : Option Nat) (maxSlots : Nat) : Option DataLenBoundsCert :=
  let helpers := prog.helpers.toList
  let entry : FuncDataLenCert :=
    { paramKinds :=
        if prog.entry.params.size == 0 then #[]
        else #[.inputPtr] ++ Array.replicate (prog.entry.params.size - 1) .unknown
      rank := maxInferDepth
      paramUsed := used
      blocks := [] }
  match inferFunc maxSlots helpers (inferCall maxSlots helpers maxInferDepth) prog.entry entry [] with
  | none => none
  | some (ecert, hcerts) =>
    let slots := hcerts.foldl (fun a p => max a (neededSlotsOfBlocks p.2.blocks))
      (neededSlotsOfBlocks ecert.blocks)
    let cands := (List.range (maxSlots + 1)).filter (fun n => slots ≤ n)
    -- Without helper contracts no call is accepted, so the entry needs no stack rank.
    let entry' := { ecert with rank := if hcerts.isEmpty then 0 else ecert.rank }
    let certAt (n : Nat) : DataLenBoundsCert := { minSlots := n, entry := entry', helpers := hcerts }
    (cands.find? (fun n => checkDataLenBounds (certAt n) prog)).map certAt

/-- Synthesize a certificate whose helper contracts are inferred from call sites.  Slot limits are
    tried in increasing order, so that the walk past the last account a program names is not
    typed as a further account.  A program with `alloc` is tried with the bytes it takes bounded, and
    then without, since a loop may take any number of bytes in buffers it never writes through. -/
def inferDataLenBoundsCert (prog : Program) (maxSlots : Nat := 16) : Option DataLenBoundsCert :=
  let infer (used : Option Nat) := (List.range maxSlots).findSome? (fun i => inferAtMaxSlots prog used (i + 1))
  (if prog.allocates then infer (some 0) else none).or (infer none)

end LeanSVM.Compiler.DataLenBounds
