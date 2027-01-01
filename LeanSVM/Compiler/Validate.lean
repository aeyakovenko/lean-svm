/-
  LeanSVM.Compiler.Validate
  Formally verified post-Optimize / post-RegAlloc Translation Validator for `SbfIR`.

  Architecture (shrinking the compiler TCB):
  - `computeLivenessCert` (untrusted): computes candidate `(liveIn, liveOut)` sets over `orderedBlocks`.
  - `checkFuncCFG`, `checkProgramCFG`, `checkAllocCert` (TRUSTED & FORMALLY PROVEN SOUND in
    `LeanSVM.Compiler.Proofs`): tiny, pure, total boolean checkers that independently certify:
    1. CFG integrity: unique block IDs, block 0 present, every edge target exists with exact
       block-parameter arity, every `.call` target exists in `Program.helpers`.
    2. ISA / verifier safety: every shift immediate is in `[0, 63]` / `[0, 31]` and every
       `div`/`mod` immediate is non-zero (`stmtImmWellFormed`). `sub64`/`sub32` immediates,
       including `Int32.minValue`, are deliberately NOT restricted here: `CodeGen` lowers every
       one of them to `ADD_IMM` (`-2^31` as two `add64 2^30`), and `checkSbpfInsn` rejects any
       emitted `SUB_IMM` (`sbpfAluImmLegal`), guaranteeing sBPF v3 safety.
    3. Register & stack well-formedness: every allocated reg is in `r1..r9` (never `r0` or `r10`),
       every spill slot is 8-byte aligned, strictly disjoint from user `stackAllocBytes`, and within
       the 4096-byte sBPF stack frame (`totalStackBytes ≤ 4096`).
    4. Exact `CodeGen` preconditions: non-`constImm` defs never target `.imm`, `constImm` remats
       match their exact value, `r5` scratch safety holds whenever any 2nd operand or stack move
       uses `r5`, and every call/syscall-crossing live `VReg` resides in callee-saved `r6..r9`,
       `.stack`, or `.imm`.
    5. Pairwise live-range non-interference: at every statement def and every block-parameter entry,
       no two simultaneously live `VReg`s share a physical register or overlapping stack slot
       (`Int.natAbs (o1 - o2) < 8`), backed by verified backward dataflow fixed-point inequations!
-/
import LeanSVM.Compiler.IR
import LeanSVM.SBPF.ElfReadback
import LeanSVM.Compiler.RegAlloc
import LeanSVM.Compiler.CodeGen
import LeanSVM.Compiler.NatTrie
import LeanSVM.Compiler.SameArr
import Std.Data.HashMap
import Std.Data.HashSet

namespace LeanSVM.Compiler

open LeanSVM.SBPF

/-! ### 1. Pure Decidable Predicates (Proved Sound in `LeanSVM.Compiler.Proofs`) -/

/-- Outgoing `(targetBlockId, edgeArgs)` edges of a terminator. -/
def Term.edges : Term → List (BlockId × Array VReg)
  | .jmp tgt args                  => [(tgt, args)]
  | .br _ t ta e ea                => [(t, ta), (e, ea)]
  | .brCmp _ _ _ t ta e ea         => [(t, ta), (e, ea)]
  | .brCmpImm _ _ _ t ta e ea      => [(t, ta), (e, ea)]
  | .ret _ | .unreach | .retTagWord _ _ => []

/-- Direct operand uses of a terminator (excluding edge arguments). -/
def Term.directUses : Term → List VReg
  | .jmp _ _                => []
  | .br c _ _ _ _           => [c]
  | .brCmp _ l r _ _ _ _    => [l, r]
  | .brCmpImm _ l _ _ _ _ _ => [l]
  | .ret v                  => [v]
  | .unreach                => []
  | .retTagWord t w         => [t, w]

/-- True iff `r` is a callee-saved sBPF register (`r6..r9`). -/
def isCalleeSavedReg (r : Reg) : Bool :=
  6 ≤ r.idx.toNat && r.idx.toNat ≤ 9

/-- True iff `r` is a valid allocatable sBPF register (`r1..r9`, never `r0` scratch or `r10` FP). -/
def isAllocatableReg (r : Reg) : Bool :=
  1 ≤ r.idx.toNat && r.idx.toNat ≤ 9

/-- Aligned user stack allocation size (bytes reserved directly below `r10`). -/
def alignedBaseStack (stackAllocBytes : Nat) : Nat :=
  ((stackAllocBytes + 7) / 8) * 8

/-- Memory access byte width for `MemSize`. -/
def memSizeBytes : MemSize → Int
  | .b1 => 1
  | .b2 => 2
  | .b4 => 4
  | .b8 => 8

/-- True iff any explicit IR stack load/store/addressing statement stays strictly within
    `[-frameSize, 0)` (with access byte width respected for loads and stores). -/
def stmtStackBoundsOk (frameSize : Nat) : Stmt → Bool
  | .loadStack sz _ off     => -(frameSize : Int) ≤ off.toInt && off.toInt + memSizeBytes sz ≤ 0
  | .storeStack sz off _    => -(frameSize : Int) ≤ off.toInt && off.toInt + memSizeBytes sz ≤ 0
  | .storeStackImm sz off _ => -(frameSize : Int) ≤ off.toInt && off.toInt + memSizeBytes sz ≤ 0
  | .stackAddr _ off        => -(frameSize : Int) ≤ off.toInt && off.toInt < 0
  | _                       => true

/-- Static IR stack-frame bounds check for a function's blocks:
    `frameSize ≤ 4096` and every stack load/store/addr stays strictly within `[-frameSize, 0)`. -/
def checkBlocksStackBounds (frameSize : Nat) (blocks : List Block) : Bool :=
  frameSize ≤ 4096 &&
  blocks.all fun blk => blk.stmts.toList.all (stmtStackBoundsOk frameSize)

/-- True iff a physical `Loc` is valid for a function with `baseStackAligned` and `totalStackBytes`. -/
def locWellFormed (baseStackAligned totalStackBytes : Nat) : Loc → Bool
  | .reg r     => isAllocatableReg r
  | .stack off =>
    off.toInt ≤ -(baseStackAligned : Int) - 8 &&
    -(totalStackBytes : Int) ≤ off.toInt &&
    off.toInt % 8 == 0
  | .imm _     => true

/-- True iff two physical locations alias or overlap in registers or 8-byte stack slots. -/
def locsConflict : Loc → Loc → Bool
  | .reg r1,   .reg r2   => r1 == r2
  | .stack o1, .stack o2 => Int.natAbs (o1.toInt - o2.toInt) < 8
  | _,         _         => false

/-- True iff a `Loc` is preserved across sBPF `call` / `syscall` instructions. -/
def locPreservedAcrossCall (nargs : Nat) : Loc → Bool
  | .reg r   => isCalleeSavedReg r && !(argRegList.take nargs).contains r
  | .stack _ => true
  | .imm _   => true

/-- True iff `Stmt` has verifier-legal shift and non-zero division/modulo immediates (note: `CodeGen`
    lowers ALL `.sub64`/`.sub32` immediates, including `-2^31`, to `ADD_IMM` without ever emitting `SUB_IMM`). -/
def stmtImmWellFormed : Stmt → Bool
  | .binImm op _ _ imm =>
    match op with
    | .lsh64 | .rsh64 | .arsh64         => 0 ≤ imm.toInt && imm.toInt < 64
    | .lsh32 | .rsh32                   => 0 ≤ imm.toInt && imm.toInt < 32
    | .div64 | .mod64 | .div32 | .mod32 => imm.toInt ≠ 0
    | _                                 => true
  | .alloc _ size => 0 ≤ size.toInt && size.toInt % 8 == 0
  | _ => true

open OptimizeProofs (NatTrie)

/-- Pure lookup of a block by `BlockId` in a block list. -/
def findBlock? (blocks : List Block) (bid : BlockId) : Option Block :=
  blocks.find? (fun b => b.id == bid)

/-- The blocks by their numbers, so that the kernel finds one without walking the list. -/
def blockTable (blocks : List Block) : OptimizeProofs.NatTrie Block :=
  .ofList (·.id) id blocks

theorem blockTable_get (blocks : List Block) (bid : BlockId) :
    (blockTable blocks).get bid = findBlock? blocks bid := by
  rw [blockTable, OptimizeProofs.NatTrie.get_ofList, Option.map_id, findBlock?]
  rfl

/-- Check that a list has no duplicate keys. -/
def listNoDup [BEq α] : List α → Bool
  | []      => true
  | x :: xs => !xs.contains x && listNoDup xs

/-- `listNoDup` on numbers, with the numbers seen as the bits of one number. The kernel computes the
bit operations natively, where `listNoDup` costs it a comparison for each pair: most of the time of a
checked optimizer step at a few hundred registers. -/
def listNoDupBitsAux (seen : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if seen.testBit x then false else listNoDupBitsAux (seen ||| 1 <<< x) xs

def listNoDupBits (l : List Nat) : Bool :=
  listNoDupBitsAux 0 l

private theorem testBit_insert (seen x y : Nat) :
    (seen ||| 1 <<< x).testBit y = (seen.testBit y || x == y) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  rfl

private theorem listNoDupBitsAux_eq (seen : Nat) (l : List Nat) :
    listNoDupBitsAux seen l = (l.all (fun y => !seen.testBit y) && listNoDup l) := by
  induction l generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    unfold listNoDupBitsAux
    cases hc : seen.testBit x with
    | true => simp [hc]
    | false =>
      have hall : xs.all (fun y => !(seen ||| 1 <<< x).testBit y) =
          (!xs.contains x && xs.all (fun y => !seen.testBit y)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', testBit_insert,
          Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        constructor
        · intro h
          exact ⟨fun hx => (h x hx).2 rfl, fun y hy => (h y hy).1⟩
        · rintro ⟨hx, hseen⟩ y hy
          exact ⟨hseen y hy, fun heq => hx (heq ▸ hy)⟩
      simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, hc, Bool.not_false, Bool.true_and, listNoDup]
      rw [ih, hall, Bool.and_assoc, Bool.and_left_comm]

theorem listNoDupBits_eq (l : List Nat) : listNoDupBits l = listNoDup l := by
  unfold listNoDupBits
  rw [listNoDupBitsAux_eq]
  simp

/-- The numbers of `l` as the bits of one number: membership is then one native operation in the
kernel, where `List.contains` walks the list through the `BEq` instance. -/
def natMask (l : List Nat) : Nat :=
  l.foldl (fun m x => m ||| 1 <<< x) 0

private theorem testBit_foldl_insert (l : List Nat) (m y : Nat) :
    (l.foldl (fun m x => m ||| 1 <<< x) m).testBit y = (m.testBit y || l.contains y) := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    have hxy : (x == y) = (y == x) := BEq.comm
    rw [List.foldl_cons, ih, testBit_insert, List.contains_cons, Bool.or_assoc, hxy]

theorem testBit_natMask (l : List Nat) : (natMask l).testBit = fun y => l.contains y := by
  funext y
  rw [natMask, testBit_foldl_insert, Nat.zero_testBit, Bool.false_or]

/-- HashSet-backed duplicate check helper for `BlockId` (`Nat`) lists. -/
def listNoDupFastAux (seen : Std.HashSet Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    if seen.contains x then false
    else listNoDupFastAux (seen.insert x) xs

/-- O(N) HashSet-backed `listNoDup` for `BlockId` (`Nat`) lists. -/
def listNoDupFast (l : List Nat) : Bool :=
  listNoDupFastAux {} l

private theorem all_not_contains_insert (seen : Std.HashSet Nat) (x : Nat) (xs : List Nat) :
    xs.all (fun y => !(seen.insert x).contains y) =
      (!xs.contains x && xs.all (fun y => !seen.contains y)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Std.HashSet.contains_insert, Bool.or_eq_false_iff, List.contains_eq_mem,
    decide_eq_false_iff_not, beq_eq_false_iff_ne]
  constructor
  · intro h
    refine ⟨fun hx => ?_, fun y hy => (h y hy).2⟩
    exact (h x hx).1 rfl
  · rintro ⟨hx, hall⟩ y hy
    refine ⟨fun heq => hx ?_, hall y hy⟩
    subst heq
    exact hy

private theorem listNoDupFastAux_eq (seen : Std.HashSet Nat) (l : List Nat) :
    listNoDupFastAux seen l = (l.all (fun y => !seen.contains y) && listNoDup l) := by
  induction l generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    unfold listNoDupFastAux
    cases hc : seen.contains x with
    | true => simp [hc]
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.not_false, Bool.true_and,
        listNoDup]
      rw [ih (seen.insert x), all_not_contains_insert, Bool.and_assoc, Bool.and_left_comm]

/-- `listNoDupFast` agrees byte-for-byte with `listNoDup`. -/
theorem listNoDupFast_eq (l : List Nat) : listNoDupFast l = listNoDup l := by
  unfold listNoDupFast
  rw [listNoDupFastAux_eq]
  simp

/-- HashMap index recording the first element of `l` for each `key`. -/
def indexFirst (key : α → Nat) (l : List α) : Std.HashMap Nat α :=
  l.foldl (fun m a => m.insertIfNew (key a) a) {}

private theorem foldl_insertIfNew_getElem? (key : α → Nat) (l : List α) (k : Nat)
    (m : Std.HashMap Nat α) :
    (l.foldl (fun m a => m.insertIfNew (key a) a) m)[k]? =
      (m[k]?).or (l.find? (fun a => key a == k)) := by
  induction l generalizing m with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getElem?_insertIfNew, List.find?_cons]
    by_cases hk : key a = k
    · subst hk
      by_cases hm : key a ∈ m
      · simp [hm]
      · simp [hm]
    · simp [beq_eq_false_iff_ne.mpr hk]

/-- `indexFirst` lookups agree with a first-match linear scan. -/
theorem indexFirst_getElem? (key : α → Nat) (l : List α) (k : Nat) :
    (indexFirst key l)[k]? = l.find? (fun a => key a == k) := by
  unfold indexFirst
  rw [foldl_insertIfNew_getElem?, Std.HashMap.getElem?_empty, Option.none_or]

/-- Collect every `VReg` defined in `params` and `blocks` (params + block params + stmt defs). -/
def collectAllDefVRegs (params : Array VReg) (blocks : List Block) : List VReg :=
  params.toList ++ blocks.flatMap fun blk =>
    blk.params.toList ++ blk.stmts.toList.flatMap Stmt.defRegs

/-- Check strict SSA unique-definition property: no `VReg` is defined more than once in `f`. -/
def checkFuncSSA (params : Array VReg) (blocks : List Block) : Bool :=
  listNoDupBits (collectAllDefVRegs params blocks)

theorem checkFuncSSA_eq (params : Array VReg) (blocks : List Block) :
    checkFuncSSA params blocks = listNoDup (collectAllDefVRegs params blocks) :=
  listNoDupBits_eq _

/-- O(V) hashed `checkFuncSSA`. -/
def checkFuncSSAFast (params : Array VReg) (blocks : List Block) : Bool :=
  listNoDupFast (collectAllDefVRegs params blocks)

@[csimp] theorem checkFuncSSA_eq_fast : @checkFuncSSA = @checkFuncSSAFast := by
  funext params blocks
  exact (checkFuncSSA_eq _ _).trans (listNoDupFast_eq _).symm

/-- `checkBlocksCFG` over an arbitrary duplicate check `noDup` and block lookup `getBlock`. -/
@[specialize] def checkBlocksCFGWith (noDup : List Nat → Bool) (getBlock : BlockId → Option Block)
    (params : Array VReg) (blocks : List Block) : Bool :=
  params.size ≤ 7 &&
  noDup (blocks.map (·.id)) &&
  checkFuncSSA params blocks &&
  (getBlock 0).isSome &&
  blocks.all fun blk =>
    noDup blk.params.toList &&
    blk.stmts.toList.all stmtImmWellFormed &&
    blk.term.edges.all fun (tgt, args) =>
      match getBlock tgt with
      | some tb => args.size == tb.params.size
      | none    => false

/-- Check CFG structural integrity of `blocks` (unique IDs, block 0 exists, strict SSA unique-def,
    all edges match existing target blocks with exact parameter arity, and all statement immediates are legal). -/
def checkBlocksCFG (params : Array VReg) (blocks : List Block) : Bool :=
  checkBlocksCFGWith listNoDupBits (blockTable blocks).get params blocks

theorem checkBlocksCFG_eq (params : Array VReg) (blocks : List Block) :
    checkBlocksCFG params blocks = checkBlocksCFGWith listNoDup (findBlock? blocks) params blocks := by
  rw [checkBlocksCFG, funext listNoDupBits_eq, funext (blockTable_get blocks)]

/-- `checkBlocksCFG_eq` for places that pass `checkBlocksCFG` without its arguments. -/
theorem checkBlocksCFG_eq_fun :
    checkBlocksCFG = fun params blocks => checkBlocksCFGWith listNoDup (findBlock? blocks) params blocks :=
  funext fun params => funext (checkBlocksCFG_eq params)

/-- O(B + E) `checkBlocksCFG`: hashed duplicate checks and one block index for all edge targets. -/
def checkBlocksCFGFast (params : Array VReg) (blocks : List Block) : Bool :=
  let index := indexFirst (·.id) blocks
  checkBlocksCFGWith listNoDupFast (index[·]?) params blocks

@[csimp] theorem checkBlocksCFG_eq_fast : @checkBlocksCFG = @checkBlocksCFGFast := by
  funext params blocks
  simp only [checkBlocksCFG, checkBlocksCFGFast, checkBlocksCFGWith, listNoDupFast_eq, funext listNoDupBits_eq,
    funext (blockTable_get blocks), indexFirst_getElem?, findBlock?]

/-- One level of the traversal per step. The visited set is one natural number, which the kernel
computes; it cannot reduce a hash set. -/
private def visitReachable (blocks : List Block) :
    Nat → List BlockId → Nat → List BlockId → List BlockId
  | 0, _, _, reached => reached
  | _, [], _, reached => reached
  | fuel + 1, frontier, visited, reached =>
    let (next, visited, reached) := frontier.foldl (fun acc id =>
      (blocks.filter (·.id == id)).foldl (fun acc blk =>
        (blk.term.edges.map Prod.fst).foldl (fun (next, visited, reached) target =>
          if visited.testBit target then (next, visited, reached)
          else (target :: next, visited ||| (1 <<< target), target :: reached)) acc) acc)
      ([], visited, reached)
    visitReachable blocks fuel next visited reached

/-- Breadth-first CFG traversal, bounded by path length `fuel`. -/
def reachableBlockIds (blocks : List Block) (fuel : Nat) (seeds : List BlockId) : List BlockId :=
  visitReachable blocks fuel seeds (seeds.foldl (fun set id => set ||| (1 <<< id)) 0) seeds

/-- First reachable impossible branch, for both certification and diagnostics. -/
def reachableUnreachBlock? (f : Func) : Option BlockId :=
  let reached := reachableBlockIds f.blocks.toList f.blocks.size [0]
  f.blocks.toList.findSome? fun blk =>
    if reached.contains blk.id then
      match blk.term with
      | .unreach => some blk.id
      | _ => none
    else none

/-- A reachable impossible branch is a compiler error, never an executable exit. That no block jumps to
    it is tried first, because it is cheap: the traversal starts at block 0, so a block that is not 0
    and that no block jumps to cannot be reached. -/
def checkNoReachableUnreach (f : Func) : Bool :=
  let targets := f.blocks.toList.flatMap (·.term.edges.map Prod.fst)
  let reached := reachableBlockIds f.blocks.toList f.blocks.size [0]
  f.blocks.toList.all fun blk =>
    match blk.term with
    | .unreach => (blk.id != 0 && !targets.contains blk.id) || !reached.contains blk.id
    | _ => true

/-- Whether a function ends with `ret`. -/
def hasRet (f : Func) : Bool :=
  f.blocks.toList.any fun blk => match blk.term with | .ret _ => true | _ => false

/-- Whether a function ends with `retTagWord`. -/
def hasRetTagWord (f : Func) : Bool :=
  f.blocks.toList.any fun blk => match blk.term with | .retTagWord _ _ => true | _ => false

/-- Check interprocedural `Program` CFG, entrypoint/helper role discipline, static IR stack bounds,
    and call-target integrity: a `call` reaches a helper with no `retTagWord`, a `callTagWord` one
    with no `ret`, and the entry has no `retTagWord`. -/
def checkProgramCFG (prog : Program) : Bool :=
  let helperLabels := prog.helpers.toList.map (·.labelPrefix)
  let validCallLabel (lbl : String) : Bool := helperLabels.contains lbl
  let calleeHas (lbl : String) (exit : Func → Bool) : Bool :=
    prog.helpers.toList.any fun h => h.labelPrefix == lbl && exit h
  let checkCalls (f : Func) : Bool :=
    f.blocks.toList.all fun blk =>
      blk.stmts.toList.all fun s =>
        match s with
        | .call _ lbl _ => validCallLabel lbl && !calleeHas lbl hasRetTagWord
        | .callTagWord _ _ lbl _ => validCallLabel lbl && !calleeHas lbl hasRet
        | _             => true
  prog.entry.isEntry &&
  !hasRetTagWord prog.entry &&
  prog.helpers.toList.all (!·.isEntry) &&
  listNoDup helperLabels &&
  !helperLabels.contains prog.entry.labelPrefix &&
  checkBlocksCFG prog.entry.params prog.entry.blocks.toList &&
  checkBlocksStackBounds (alignedBaseStack prog.entry.stackAllocBytes) prog.entry.blocks.toList &&
  checkCalls prog.entry &&
  (prog.helpers.toList.all fun h =>
    checkBlocksCFG h.params h.blocks.toList &&
    checkBlocksStackBounds (alignedBaseStack h.stackAllocBytes) h.blocks.toList &&
    checkCalls h)
  && checkNoReachableUnreach prog.entry
  && prog.helpers.toList.all checkNoReachableUnreach

/-- True iff `v` is explicitly allocated in `alloc.locs` to a well-formed location. -/
def vregLocValid (baseStackAligned totalStackBytes : Nat) (alloc : AllocResult) (v : VReg) : Bool :=
  match alloc.locs.get? v with
  | some loc => locWellFormed baseStackAligned totalStackBytes loc
  | none     => false

/-- True iff `stmt`'s defined destination `VReg` (if any) satisfies `CodeGen` destination invariants:
    - explicitly allocated to a well-formed location (hence never `r0` or `r10`)
    - non-`constImm` statements NEVER write to `.imm _`
    - `constImm d val` rematerialized as `.imm v` satisfies `v == val`. -/
def stmtDstValid (baseStackAligned totalStackBytes : Nat) (alloc : AllocResult) (s : Stmt) : Bool :=
  s.defRegs.all fun d =>
    match alloc.locs.get? d with
    | none => false
    | some loc =>
      locWellFormed baseStackAligned totalStackBytes loc &&
      match s, loc with
      | .constImm _ val, .imm v => v == val
      | _, .imm _               => false
      | _, _                    => true

/-- True iff `v`'s allocated location is a non-register (`.stack _` or `.imm _`). -/
def isNonRegLoc (alloc : AllocResult) (v : VReg) : Bool :=
  match getLoc alloc v with
  | .reg _ => false
  | .stack _ | .imm _ => true

/-- True iff `CodeGen.emitStmt` uses scratch register `r5` when lowering `s` under `alloc`. -/
def stmtUsesScratchR5 (alloc : AllocResult) (s : Stmt) : Bool :=
  match s with
  | .binOp _ _ _ r => isNonRegLoc alloc r
  | .cmp _ _ _ r   => isNonRegLoc alloc r
  | .store _ _ _ v => isNonRegLoc alloc v
  | .rodataLoad _ d _ _ _ => isNonRegLoc alloc d
  | _              => false

/-- Check `r5` scratch safety and call callee-saved safety for statement `s` with live-after set `liveAfter`. -/
def stmtRegSafety (alloc : AllocResult) (s : Stmt) (liveAfter : List VReg) : Bool :=
  let r5Ok : Bool :=
    if stmtUsesScratchR5 alloc s then
      let operandsOk : Bool :=
        match s with
        | .binOp _ d l _ => getLoc alloc l != .reg Reg.r5 && getLoc alloc d != .reg Reg.r5
        | .cmp _ d l _   => getLoc alloc l != .reg Reg.r5 && getLoc alloc d != .reg Reg.r5
        | .store _ b _ _ => getLoc alloc b != .reg Reg.r5
        | _              => true
      operandsOk && liveAfter.all (fun u => s.defRegs.contains u || getLoc alloc u != .reg Reg.r5)
    else true
  let callOk : Bool :=
    if s.isCallLike then
      liveAfter.all (fun u => s.defRegs.contains u || locPreservedAcrossCall s.callArgCount (getLoc alloc u))
    else true
  r5Ok && callOk

/-- Check pairwise non-conflict among all distinct `VReg`s in `vs`. -/
def pairwiseDisjointLocs (alloc : AllocResult) : List VReg → Bool
  | [] => true
  | v :: rest =>
    rest.all (fun u => u == v || !locsConflict (getLoc alloc v) (getLoc alloc u)) &&
    pairwiseDisjointLocs alloc rest

/-- Pure backward pass checking every statement in a block (given in reverse order, starting from
    `liveAfter` at block exit). Returns `some liveBefore` iff EVERY statement satisfies:
    - `stmtDstValid` & all `usedRegs` well-formed
    - `stmtRegSafety` (`r5` scratch & call callee-saved preservation)
    - non-interference: `defReg` does not conflict with any `u ∈ liveAfter` (`u ≠ defReg`)! -/
def checkStmtsBackward (baseStackAligned totalStackBytes : Nat) (alloc : AllocResult)
    (revStmts : List Stmt) (liveAfter : List VReg) : Option (List VReg) :=
  match revStmts with
  | [] => some liveAfter
  | s :: rest =>
    let dstOk := stmtDstValid baseStackAligned totalStackBytes alloc s
    let usesOk := s.usedRegs.toList.all (vregLocValid baseStackAligned totalStackBytes alloc)
    let regOk := stmtRegSafety alloc s liveAfter
    let interfOk :=
      s.defRegs.all fun d =>
        liveAfter.all (fun u => u == d || !locsConflict (getLoc alloc d) (getLoc alloc u))
    if dstOk && usesOk && regOk && interfOk then
      let liveBefore :=
        (liveAfter.filter (fun u => !s.defRegs.contains u)) ++
        (s.usedRegs.toList.filter (fun u => !liveAfter.contains u || s.defRegs.contains u))
      checkStmtsBackward baseStackAligned totalStackBytes alloc rest liveBefore
    else none

/-- Lookup a block's liveness list from a pure association list certificate. -/
def lookupLive (cert : List (BlockId × List VReg)) (bid : BlockId) : List VReg :=
  match cert.find? (fun p => p.1 == bid) with
  | some (_, vs) => vs
  | none         => []

/-- `lookupLive` through an `indexFirst (·.1)` index of the certificate. -/
def lookupLiveIndexed (index : Std.HashMap BlockId (BlockId × List VReg)) (bid : BlockId) :
    List VReg :=
  match index[bid]? with
  | some (_, vs) => vs
  | none         => []

theorem lookupLiveIndexed_eq (cert : List (BlockId × List VReg)) (bid : BlockId) :
    lookupLiveIndexed (indexFirst (·.1) cert) bid = lookupLive cert bid := by
  unfold lookupLiveIndexed lookupLive
  rw [indexFirst_getElem?]

/-- Check whether a parallel move `(dst, src)` requires `memTmp = r5` in `emitSingleLocMove`. -/
def moveUsesMemTmpR5 (dst src : Loc) : Bool :=
  match dst, src with
  | .stack _, .stack _ => true
  | .stack _, .imm v   => (fitsInt32 v).isNone
  | _, _               => false

/-- `checkAllocCert` over an arbitrary CFG check `cfgOk`, block lookup `getBlock` and liveness
    lookups `getIn` / `getOut`. -/
@[specialize] def checkAllocCertWith (cfgOk : Array VReg → List Block → Bool)
    (getBlock : BlockId → Option Block) (getIn getOut : BlockId → List VReg)
    (f : Func) (alloc : AllocResult) : Bool :=
  let blocks := alloc.orderedBlocks.toList
  let baseAligned := alignedBaseStack f.stackAllocBytes
  let totalStack := alloc.totalStackBytes
  -- 1. Stack frame within Solana's 4096 B hard limit & covers user stack allocations
  (baseAligned ≤ totalStack) &&
  (totalStack ≤ 4096) &&
  -- 1b. Static IR stack bounds (`[-baseAligned, 0)`) and block-0-first ordering invariant
  checkBlocksStackBounds baseAligned blocks &&
  (alloc.orderedBlocks[0]?.map (·.id) == some 0) &&
  -- 2. CFG structural integrity on the exact `orderedBlocks` compiled by `CodeGen`
  cfgOk f.params blocks &&
  -- 3. Function parameters well-formed, non-`.imm`, and pairwise location-disjoint
  (f.params.toList.all fun p =>
    vregLocValid baseAligned totalStack alloc p &&
    match getLoc alloc p with | .imm _ => false | _ => true) &&
  pairwiseDisjointLocs alloc f.params.toList &&
  -- 4. Per-block liveness fixed-point + statement/terminator/edge non-interference checks
  blocks.all fun blk =>
    let bIn  := getIn blk.id
    let bOut := getOut blk.id
    -- 4a. Block parameters well-formed, non-`.imm`, pairwise disjoint, and disjoint from live-in passthroughs
    let paramsOk :=
      blk.params.toList.all (fun bp =>
        vregLocValid baseAligned totalStack alloc bp &&
        (match getLoc alloc bp with | .imm _ => false | _ => true) &&
        bIn.all (fun v => blk.params.contains v || !locsConflict (getLoc alloc bp) (getLoc alloc v))) &&
      pairwiseDisjointLocs alloc blk.params.toList
    -- 4b. Outgoing edge fixed-point inequations + edge-move `r5` safety
    let edgesOk :=
      blk.term.edges.all fun (tgtId, args) =>
        match getBlock tgtId with
        | none => false
        | some tb =>
          let tIn := getIn tgtId
          let passthroughOk := tIn.all (fun v => tb.params.contains v || bOut.contains v)
          let argsOk := args.toList.all (fun a => bOut.contains a && vregLocValid baseAligned totalStack alloc a)
          let edgeMemTmpOk :=
            let pairs := List.zip tb.params.toList args.toList
            if pairs.any (fun (p, a) => moveUsesMemTmpR5 (getLoc alloc p) (getLoc alloc a)) then
              bOut.all (fun v => getLoc alloc v != .reg Reg.r5) &&
              tb.params.toList.all (fun p => getLoc alloc p != .reg Reg.r5)
            else true
          passthroughOk && argsOk && edgeMemTmpOk
    -- 4c. Terminator direct uses well-formed & `brCmp` `r5` scratch safety
    let termUsesOk := blk.term.directUses.all (vregLocValid baseAligned totalStack alloc)
    let termR5Ok :=
      match blk.term with
      | .brCmp _ l r _ _ _ _ =>
        if isNonRegLoc alloc r then
          getLoc alloc l != .reg Reg.r5 &&
          bOut.all (fun u => getLoc alloc u != .reg Reg.r5)
        else true
      | _ => true
    -- 4d. Backward statement checking from `liveAtTerm = bOut ∪ directUses`
    let liveAtTerm := bOut ++ blk.term.directUses.filter (fun u => !bOut.contains u)
    let stmtsOk :=
      match checkStmtsBackward baseAligned totalStack alloc blk.stmts.toList.reverse liveAtTerm with
      | none => false
      | some liveBefore =>
        -- Fixed-point inequation at block entry: every live-before reg not defined by block/func params is in `bIn`!
        liveBefore.all fun v =>
          blk.params.contains v || (blk.id == 0 && f.params.contains v) || bIn.contains v
    paramsOk && edgesOk && termUsesOk && termR5Ok && stmtsOk

/-- Pure, total, formally verified Allocation & Liveness Certificate Checker!
    Checks ALL `CodeGen` / `RegAlloc` / stack-frame / liveness / non-interference invariants
    for `f` under `alloc`, using candidate `(liveInCert, liveOutCert)`. -/
def checkAllocCert (f : Func) (alloc : AllocResult)
    (liveInCert liveOutCert : List (BlockId × List VReg)) : Bool :=
  checkAllocCertWith checkBlocksCFG (findBlock? alloc.orderedBlocks.toList)
    (lookupLive liveInCert) (lookupLive liveOutCert) f alloc

/-- `checkAllocCert` with one block index and one index per liveness certificate in place of the
    per-block and per-edge `findBlock?` / `lookupLive` scans. -/
def checkAllocCertFast (f : Func) (alloc : AllocResult)
    (liveInCert liveOutCert : List (BlockId × List VReg)) : Bool :=
  let index := indexFirst (·.id) alloc.orderedBlocks.toList
  let liveIn := indexFirst (·.1) liveInCert
  let liveOut := indexFirst (·.1) liveOutCert
  checkAllocCertWith (checkBlocksCFGWith listNoDupFast (index[·]?)) (index[·]?)
    (lookupLiveIndexed liveIn) (lookupLiveIndexed liveOut) f alloc

@[csimp] theorem checkAllocCert_eq_fast : @checkAllocCert = @checkAllocCertFast := by
  funext f alloc liveInCert liveOutCert
  simp only [checkAllocCert, checkAllocCertFast, checkAllocCertWith, checkBlocksCFG_eq_fun,
    checkBlocksCFGWith, listNoDupFast_eq, lookupLiveIndexed_eq,
    indexFirst_getElem?, findBlock?]

/-! ### 2. Fast Untrusted Liveness Certificate Producer + Public Validator Entrypoints -/

/-- Independently compute exact backward `(liveIn, liveOut)` sets over `orderedBlocks`
    to serve as a liveness certificate for `checkAllocCert`. -/
def computeLivenessCert (f : Func) (blocks : Array Block) :
    List (BlockId × List VReg) × List (BlockId × List VReg) := Id.run do
  let mut blkUse : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut blkDef : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut blkParams : Std.HashMap BlockId (Std.HashSet VReg) := {}
  for blk in blocks do
    let mut ps : Std.HashSet VReg := {}
    let mut defs : Std.HashSet VReg := {}
    let mut uses : Std.HashSet VReg := {}
    for bp in blk.params do
      ps := ps.insert bp
      defs := defs.insert bp
    if blk.id == 0 then
      for fp in f.params do defs := defs.insert fp
    for s in blk.stmts do
      for u in s.usedRegs do
        if !defs.contains u then uses := uses.insert u
      for d in s.defRegs do defs := defs.insert d
    for u in blk.term.usedRegs do
      if !defs.contains u then uses := uses.insert u
    blkParams := blkParams.insert blk.id ps
    blkDef := blkDef.insert blk.id defs
    blkUse := blkUse.insert blk.id uses

  let mut liveIn  : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut liveOut : Std.HashMap BlockId (Std.HashSet VReg) := {}
  for blk in blocks do
    liveIn  := liveIn.insert blk.id (blkUse.getD blk.id {})
    let mut out0 : Std.HashSet VReg := {}
    for (_, args) in blk.term.edges do
      for a in args do out0 := out0.insert a
    liveOut := liveOut.insert blk.id out0

  -- A visit of a block changes something only if the live-in set of a successor grew since its last visit,
  -- so each round visits those blocks only. The sets grow in the same order as in rounds over all blocks.
  let mut preds : Std.HashMap BlockId (Array Nat) := {}
  for h : i in [0:blocks.size] do
    for (s, _) in blocks[i].term.edges do
      preds := preds.alter s fun is => some ((is.getD #[]).push i)
    -- blocks with the same number share their sets
    preds := preds.alter blocks[i].id fun is => some ((is.getD #[]).push i)
  let mut dirty := Array.replicate blocks.size true
  let mut changed := true
  while changed do
    changed := false
    let mut bi := blocks.size
    while bi > 0 do
      bi := bi - 1
      if !dirty[bi]! then continue
      dirty := dirty.set! bi false
      let blk := blocks[bi]!
      let mut grew := false
      let mut outSet := liveOut.getD blk.id {}
      for (s, args) in blk.term.edges do
        let sIn := liveIn.getD s {}
        let sPs := blkParams.getD s {}
        for v in sIn.toList do
          if !sPs.contains v && !outSet.contains v then
            outSet := outSet.insert v
            grew := true
        for a in args do
          if !outSet.contains a then
            outSet := outSet.insert a
            grew := true
      if grew then
        liveOut := liveOut.insert blk.id outSet

      let mut inSet := liveIn.getD blk.id {}
      let mut inGrew := false
      let bDef := blkDef.getD blk.id {}
      for v in outSet.toList do
        if !bDef.contains v && !inSet.contains v then
          inSet := inSet.insert v
          inGrew := true
      if inGrew then
        liveIn := liveIn.insert blk.id inSet
      if grew || inGrew then
        changed := true
        for i in preds.getD blk.id #[] do dirty := dirty.set! i true

  let inCert := blocks.toList.map fun blk => (blk.id, (liveIn.getD blk.id {}).toList)
  let outCert := blocks.toList.map fun blk => (blk.id, (liveOut.getD blk.id {}).toList)
  return (inCert, outCert)

/-- Validate `alloc` for `f` via the formally verified certificate checker `checkAllocCert`. -/
def validateFuncAlloc (f : Func) (alloc : AllocResult) : Except String Unit :=
  let (inCert, outCert) := computeLivenessCert f alloc.orderedBlocks
  if checkAllocCert f alloc inCert outCert then
    .ok ()
  else
    .error (s!"[lean-svm] translation validation failed for function '{f.name}' " ++
      "(CFG / liveness / register-allocation soundness violation)")

/-- Validate interprocedural `Program` CFG & call-graph invariants. -/
def validateProgramCFG (prog : Program) : Except String Unit :=
  if checkProgramCFG prog then
    .ok ()
  else
    .error (s!"[lean-svm] translation validation failed for program '{prog.entry.name}' " ++
      "(CFG / call-graph / immediate invariant violation)")

/-! ### 3. Formally Verified Post-Peephole Final sBPF Instruction-Stream Validator -/

/-- Valid sBPF register index (`r0..r10`). -/
def isValidSbpfReg (r : Reg) : Bool :=
  r.idx.toNat ≤ 10

/-- Writable sBPF register (`r0..r9`, NEVER read-only stack frame pointer `r10`). -/
def isWritableSbpfReg (r : Reg) : Bool :=
  r.idx.toNat ≤ 9

/-- Check stack-frame bounds for any `r10`-relative memory access: strictly inside `[-4096, -width]`. -/
def stackAccessLegal (base : Reg) (sz : MemSize) (off : Int16) : Bool :=
  if base == Reg.r10 then
    (-4096 : Int) ≤ off.toInt && off.toInt + memSizeBytes sz ≤ 0
  else true

/-- Check ALU immediate legality for strict sBPF v3: shift immediates in bounds, non-zero `div`/`mod`
    immediates, and `SUB64_IMM`/`SUB32_IMM` forbidden (defense-in-depth for V2/V3 invariance since
    Agave swaps `SUB_IMM` operands in V2 while V3 uses `dst - imm` — `CodeGen` always emits `ADD_IMM`). -/
def sbpfAluImmLegal (is64 : Bool) (op : AluOp) (imm : Int32) : Bool :=
  match op with
  | .lsh | .rsh | .arsh =>
    0 ≤ imm.toInt && imm.toInt < (if is64 then 64 else 32)
  | .sub => false
  | .div | .mod => imm.toInt ≠ 0
  | _ => true

/-- Pure, total Agave sBPF v3 instruction-level safety predicate checked on EVERY emitted
    instruction AFTER `SBPF.peepholeOptimize` and BEFORE `SBPF.emitElf`!
    Enforces `roOff.toNat < rodataSize` for `.lddwRodata` (rejecting `.lddwRodata` when `.rodata`
    is empty or the offset is out of bounds). -/
def checkSbpfInsn (labels : Std.HashSet String) (rodataSize : Nat := 0) : Insn → Bool
  | .label _ => true
  | .alu64Reg _ d s => isWritableSbpfReg d && isValidSbpfReg s
  | .alu64Imm op d imm => isWritableSbpfReg d && sbpfAluImmLegal true op imm
  | .alu32Reg _ d s => isWritableSbpfReg d && isValidSbpfReg s
  | .alu32Imm op d imm => isWritableSbpfReg d && sbpfAluImmLegal false op imm
  | .neg64 d => isWritableSbpfReg d
  | .lddw d _ => isWritableSbpfReg d
  | .lddwRodata d roOff => isWritableSbpfReg d && decide (roOff.toNat < rodataSize)
  | .ldx sz d base off =>
    isWritableSbpfReg d && isValidSbpfReg base && stackAccessLegal base sz off
  | .stx sz base src off =>
    isValidSbpfReg base && isValidSbpfReg src && stackAccessLegal base sz off
  | .stImm sz base off _ =>
    isValidSbpfReg base && stackAccessLegal base sz off
  | .ja tgt => labels.contains tgt
  -- Agave `solana-sbpf` & `Svm.verifyInstr`: `r10` is ONLY allowed as `dst` on stores
  -- (and SIMD-0166 `add64 r10, imm`), NEVER on `jcc`!
  | .jccReg _ d s tgt => isWritableSbpfReg d && isValidSbpfReg s && labels.contains tgt
  | .jccImm _ d _ tgt => isWritableSbpfReg d && labels.contains tgt
  | .callLocal tgt => labels.contains tgt
  | .callSyscall _ => true
  | .exit => true

/-- Extract the last non-label instruction in a list (verifying no fall-through past end of `.text`). -/
def lastNonLabel? : List Insn → Option Insn
  | [] => none
  | .label _ :: rest => lastNonLabel? rest
  | insn :: rest =>
    match lastNonLabel? rest with
    | some last => some last
    | none => some insn

/-- True iff the label `"entrypoint"` appears at PC 0 (before any non-label instruction), so
    ELF `e_entry = 0x100000000` (PC 0) is guaranteed to enter `"entrypoint"`. -/
def hasEntrypointAtPc0 : List Insn → Bool
  | [] => false
  | .label name :: rest => name == "entrypoint" || hasEntrypointAtPc0 rest
  | _ :: _ => false

/-- True iff no label appears after the final non-label instruction (every label is followed by
    at least one real instruction, preventing jumps/calls past the end of `.text`). -/
def noTrailingLabels : List Insn → Bool
  | [] => true
  | [.label _] => false
  | _ :: rest => noTrailingLabels rest

/-- Pure post-peephole sBPF stream certificate checker:
    1. Unique label definitions (no duplicate jump targets)
    2. `"entrypoint"` label appears at PC 0 (before any non-label instruction)
    3. No trailing labels (every label is followed by at least one non-label instruction)
    4. Every instruction satisfies `checkSbpfInsn` (valid regs, `r10` read-only, stack `[-4096, -width]`,
       `.lddwRodata` offset strictly `< rodataSize`, legal shift/div/mod/sub32/64 immediates,
       every jump/call target resolves to a defined label)
    5. Final non-label instruction is `.exit` or `.ja _` (zero fall-through past `.text`!). -/
def checkSbpfProgram (insns : List Insn) (rodataSize : Nat := 0) : Bool :=
  let (labels, uniqueOk) := insns.foldl
    (fun (acc : Std.HashSet String × Bool) insn =>
      match insn with
      | .label name =>
        if acc.1.contains name then (acc.1, false) else (acc.1.insert name, acc.2)
      | _ => acc)
    ({}, true)
  let endsCleanly :=
    match lastNonLabel? insns with
    | some .exit | some (.ja _) => true
    | _ => false
  uniqueOk && hasEntrypointAtPc0 insns && noTrailingLabels insns && endsCleanly &&
    insns.all (checkSbpfInsn labels rodataSize)

/-- Soundness theorem for post-peephole sBPF translation validation:
    whenever `checkSbpfProgram insns rodataSize = true`, EVERY emitted instruction in `insns`
    satisfies `checkSbpfInsn` against the exact unique label set and `rodataSize`, `"entrypoint"`
    is at PC 0, there are no trailing labels, AND the stream terminates cleanly! -/
theorem checkSbpfProgram_sound (insns : List Insn) (rodataSize : Nat := 0)
    (h : checkSbpfProgram insns rodataSize = true) :
    let labels := (insns.foldl
      (fun (acc : Std.HashSet String × Bool) insn =>
        match insn with
        | .label name =>
          if acc.1.contains name then (acc.1, false) else (acc.1.insert name, acc.2)
        | _ => acc)
      ({}, true)).1
    (∀ insn ∈ insns, checkSbpfInsn labels rodataSize insn = true) ∧
    (lastNonLabel? insns = some .exit ∨ ∃ tgt, lastNonLabel? insns = some (.ja tgt)) ∧
    hasEntrypointAtPc0 insns = true ∧
    noTrailingLabels insns = true := by
  unfold checkSbpfProgram at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun insn hmem => List.all_eq_true.mp h.2 insn hmem, ?_, h.1.1.1.2, h.1.1.2⟩
  have hend := h.1.2
  cases hl : lastNonLabel? insns with
  | none =>
    rw [hl] at hend
    cases hend
  | some i =>
    rw [hl] at hend
    cases i with
    | exit => exact Or.inl rfl
    | ja tgt => exact Or.inr ⟨tgt, rfl⟩
    | _ => cases hend

/-- Validate the final post-peephole sBPF instruction stream right before ELF emission. -/
def validateSbpfProgram (entryName : String) (insns : Array Insn) (rodataSize : Nat := 0) :
    Except String Unit :=
  if checkSbpfProgram insns.toList rodataSize then
    .ok ()
  else
    .error s!"[lean-svm] post-peephole sBPF translation validation failed for '{entryName}'"

/-! ### 4. Read-only `.rodata` table side certificate (lean-svm#47) -/

/-- A `.rodataLoad` is certified iff its `(roOff, nElems * stride, stride)` is a recorded table
    entry and its element count keeps the bounds-check immediate exact. Other statements pass. -/
def stmtRodataCertified (tables : List RodataTable) : Stmt → Bool
  | .rodataLoad sz _ _ roOff n =>
    decide (0 < n) && decide (n ≤ rodataMaxElems) &&
    tables.any (fun t =>
      t.roOff == roOff && t.align == rodataStride sz && t.byteLen == n * rodataStride sz)
  | _ => true

/-- Program-level `.rodata` certificate check: the pool stays inside the low 4 GiB window, every
    recorded table is well formed, and every `.rodataLoad` of every function is bound to one. -/
def checkRodataCert (prog : Program) (tables : Array RodataTable) : Bool :=
  decide (prog.rodata.size ≤ rodataMaxPoolBytes) &&
  tables.toList.all (checkRodataTable prog.rodata.size) &&
  (prog.entry :: prog.helpers.toList).all fun f =>
    f.blocks.toList.all fun blk => blk.stmts.toList.all (stmtRodataCertified tables.toList)

/-- **THEOREM (`checkRodataCert` Soundness)**: every `.rodataLoad sz _ _ roOff n` of a certified
    program reads a non-empty table of at most `rodataMaxElems` elements whose offset is
    `stride`-aligned and whose whole span `[roOff, roOff + n * stride)` lies inside `prog.rodata`,
    itself at most `rodataMaxPoolBytes` long. -/
theorem checkRodataCert_sound (prog : Program) (tables : Array RodataTable)
    (h : checkRodataCert prog tables = true) :
    prog.rodata.size ≤ rodataMaxPoolBytes ∧
    ∀ f ∈ prog.entry :: prog.helpers.toList, ∀ blk ∈ f.blocks.toList,
      ∀ sz d i roOff n, Stmt.rodataLoad sz d i roOff n ∈ blk.stmts.toList →
        0 < n ∧ n ≤ rodataMaxElems ∧ roOff.toNat % rodataStride sz = 0 ∧
        roOff.toNat + n * rodataStride sz ≤ prog.rodata.size := by
  unfold checkRodataCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hSize, hTables⟩, hFuncs⟩
  refine ⟨hSize, ?_⟩
  intro f hf blk hblk sz d i roOff n hs
  have hStmt := hFuncs f hf blk hblk _ hs
  simp only [stmtRodataCertified, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq] at hStmt
  rcases hStmt with ⟨⟨hPos, hMax⟩, t, ht, ⟨hOff, hAlign⟩, hLen⟩
  have hT := hTables t ht
  simp only [checkRodataTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hT
  rcases hT with ⟨⟨⟨⟨_, hMod⟩, _⟩, _⟩, hFit⟩
  rw [hOff, hAlign] at hMod
  rw [hOff, hLen] at hFit
  exact ⟨hPos, hMax, hMod, hFit⟩

/-- Fail-closed `Except` wrapper of `checkRodataCert` for the compiler drivers. -/
def validateRodataCert (entryName : String) (prog : Program) (tables : Array RodataTable) :
    Except String Unit :=
  if checkRodataCert prog tables then
    .ok ()
  else
    .error s!"[lean-svm] .rodata table certificate validation failed for '{entryName}'"


/-! A call and the helper's exits have to be of one kind, and only a helper ends with `retTagWord`. -/
namespace TagWordExits

def helper (term : Term) : Func :=
  { name := "h", labelPrefix := "h", isEntry := false, params := #[]
    blocks := #[⟨0, #[], #[.constImm 0 0, .constImm 1 0], term⟩] }

def program (call : Stmt) (helperTerm entryTerm : Term) : Program :=
  { entry := { name := "entry", params := #[], blocks := #[⟨0, #[], #[call], entryTerm⟩] }
    helpers := #[helper helperTerm], rodata := ByteArray.empty }

theorem plain_call_accepted :
    checkProgramCFG (program (.call (some 0) "h" #[]) (.ret 0) (.ret 0)) = true := by decide

theorem tagWord_call_accepted :
    checkProgramCFG (program (.callTagWord 0 1 "h" #[]) (.retTagWord 0 1) (.ret 0)) = true := by decide

theorem callTagWord_of_ret_refused :
    checkProgramCFG (program (.callTagWord 0 1 "h" #[]) (.ret 0) (.ret 0)) = false := by decide

theorem call_of_retTagWord_refused :
    checkProgramCFG (program (.call (some 0) "h" #[]) (.retTagWord 0 1) (.ret 0)) = false := by decide

theorem entry_retTagWord_refused :
    checkProgramCFG (program (.callTagWord 0 1 "h" #[]) (.retTagWord 0 1) (.retTagWord 0 1)) = false := by decide

/-- The tag and the word are two registers. -/
theorem same_tag_word_register_refused :
    checkProgramCFG (program (.callTagWord 0 0 "h" #[]) (.retTagWord 0 1) (.ret 0)) = false := by decide

end TagWordExits

end LeanSVM.Compiler
