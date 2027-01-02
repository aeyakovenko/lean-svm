/-
  LeanSVM.Compiler.AllocCheck (lean-svm#173): the static bound on the bytes `stackAlloc` takes.

  `checkAllocBound p maxDepth` computes, for every block of every function, the most bytes taken from that block to
  the function's return, callees included, and checks one inequality per block. An `alloc` behind a recursion, or on a
  loop, has no solution. For a loop with a counter that the program bounds (lean-svm#258) the certificate has one more
  number: a block of the loop also needs, for every turn still to come, the bytes of a turn. What one turn takes is then
  paid by the turn. `AllocBound` proves the bound.
-/
import LeanSVM.Compiler.ProgramRefinement
import Std.Data.HashMap

set_option autoImplicit false

namespace LeanSVM.Compiler.AllocBound

open LeanSVM.Compiler ProgramRefinement

/-! ## The check -/

/-- `lo ≤ reg ≤ hi` at the head of a block. -/
structure Range where
  reg : VReg
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A loop that the block is in, by the number of its head. `reg` counts its turns, `up` to `limit` or down to it, and
every turn still to come may take `bytes`. -/
structure Turns where
  loop : BlockId
  reg : VReg
  up : Bool
  limit : Nat
  bytes : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The turns still to come when the counter is `x`. -/
def Turns.left (t : Turns) (x : Nat) : Nat :=
  if t.up then t.limit - x else x - t.limit

/-- What the certificate says at the head of a block of a function with a loop that allocates. -/
structure AtBlock where
  ranges : List Range
  turns : List Turns
  deriving DecidableEq, Repr, Inhabited

/-- The blocks at which something is said. At block 0 of a helper it is about the parameters: every call is checked. -/
abbrev Loops := List (BlockId × AtBlock)

/-- `need[b]`: the most bytes taken from block `b` to the return of its function, callees included, besides what the
turns still to come of the loops around `b` take. -/
structure AllocCert where
  entry : Array Nat
  helpers : List (String × Array Nat)
  entryLoops : Loops := []
  helperLoops : List (String × Loops) := []
  deriving DecidableEq, Repr, Inhabited

def AllocCert.helper (cert : AllocCert) (lbl : String) : Array Nat :=
  (cert.helpers.lookup lbl).getD #[]

def AllocCert.loops (cert : AllocCert) (lbl : String) : Loops :=
  (cert.helperLoops.lookup lbl).getD []

def atBlock (loops : Loops) (b : BlockId) : AtBlock :=
  (loops.lookup b).getD ⟨[], []⟩

/-- The bytes a whole call of the helper `lbl` takes. -/
def AllocCert.whole (cert : AllocCert) (lbl : String) : Nat :=
  (cert.helper lbl).getD 0 0

def stmtBytes (cert : AllocCert) : Stmt → Nat
  | .alloc _ size => size.toInt.toNat
  | .call _ lbl _ => cert.whole lbl
  | .callTagWord _ _ lbl _ => cert.whole lbl
  | _ => 0

def stmtsBytes (cert : AllocCert) : List Stmt → Nat
  | [] => 0
  | s :: ss => stmtBytes cert s + stmtsBytes cert ss

def targets : Term → List BlockId
  | .jmp t _ => [t]
  | .br _ t _ e _ => [t, e]
  | .brCmp _ _ _ t _ e _ => [t, e]
  | .brCmpImm _ _ _ t _ e _ => [t, e]
  | .ret _ => []
  | .retTagWord _ _ => []
  | .unreach => []

/-- The largest need among the successors of a block. -/
def after (need : Array Nat) : List BlockId → Nat
  | [] => 0
  | t :: ts => max (need.getD t 0) (after need ts)

/-- `after` with the need of a block as a function. -/
def afterWith (need : BlockId → Nat) : List BlockId → Nat
  | [] => 0
  | t :: ts => max (need t) (afterWith need ts)

def blockNeed (cert : AllocCert) (need : Array Nat) (b : Block) : Nat :=
  stmtsBytes cert b.stmts.toList + after need (targets b.term)

def stmtOk (p : Program) : Stmt → Bool
  | .alloc _ size => decide (0 ≤ size.toInt)
  | .call _ lbl _ => (findHelper? p.helpers.toList lbl).isSome
  | .callTagWord _ _ lbl _ => (findHelper? p.helpers.toList lbl).isSome
  | _ => true

/- The kernel reads `need[b]` by walking the array as a list, for every block and every successor of it: for a
large function that was most of the time and memory of the check. It looks a block up in a table by its number. -/

def needTable (need : Array Nat) : OptimizeProofs.NatTrie Nat :=
  .ofList (·.2) (·.1) need.toList.zipIdx

def checkPlain (p : Program) (cert : AllocCert) (need : Array Nat) (f : Func) : Bool :=
  let table := needTable need
  let at_ : BlockId → Nat := fun b => (table.get b).getD 0
  f.blocks.toList.all fun b =>
    b.stmts.toList.all (stmtOk p) &&
      decide (stmtsBytes cert b.stmts.toList + afterWith at_ (targets b.term) ≤ at_ b.id)

/-! ### Registers in a block of a loop -/

/-- A number that is not looked into: a register at the head of the block, or what a statement has written. -/
inductive Sym where
  | head (r : VReg)
  | made (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A constant, or such a number and a constant. -/
inductive Word where
  | const (c : UInt64)
  | sym (s : Sym) (k : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- A word, or the 0/1 of a comparison of two. -/
inductive Val where
  | word (w : Word)
  | flag (op : CmpOp) (a b : Word)
  deriving DecidableEq, Repr, Inhabited

/-- What the block has written so far, the last first. -/
abbrev Regs := List (VReg × Val)

/-- Bounds of words. -/
abbrev Facts := List (Word × Nat × Nat)

/-- What is known at a point of a block. -/
structure Known where
  regs : Regs
  facts : Facts
  deriving Repr, Inhabited

def Regs.get : Regs → VReg → Val
  | [], r => .word (.sym (.head r) 0)
  | (d, v) :: rest, r => if d = r then v else Regs.get rest r

def Regs.word (regs : Regs) (r : VReg) : Option Word :=
  match regs.get r with
  | .word w => some w
  | .flag .. => none

def Word.add : Word → UInt64 → Word
  | .const c, k => .const (c + k)
  | .sym s j, k => .sym s (j + k)

/-- The value a statement writes, where it is made of values known. -/
def written (regs : Regs) : Stmt → Option Val
  | .constImm _ c => some (.word (.const c))
  | .mov _ a => some (regs.get a)
  | .binImm .add64 _ l imm => (regs.word l).map fun w => .word (w.add (Proofs.signExt32 imm))
  | .binImm .sub64 _ l imm => (regs.word l).map fun w => .word (w.add (0 - Proofs.signExt32 imm))
  | .binOp .add64 _ l r =>
    match regs.word l, regs.word r with
    | some w, some (.const c) => some (.word (w.add c))
    | some (.const c), some w => some (.word (w.add c))
    | _, _ => none
  | .binOp .sub64 _ l r =>
    match regs.word l, regs.word r with
    | some w, some (.const c) => some (.word (w.add (0 - c)))
    | _, _ => none
  | .cmp op _ l r =>
    match regs.word l, regs.word r with
    | some a, some b => some (.flag op a b)
    | _, _ => none
  | _ => none

/-- The largest value of a narrow load. -/
def loadMost : Stmt → Option Nat
  | .load .b1 _ _ _ => some 255
  | .load .b2 _ _ _ => some 65535
  | .load .b4 _ _ _ => some 4294967295
  | _ => none

/-- `d` gets a value that is not looked into. -/
def Known.make (k : Known) (most : Option Nat) (d : VReg) : Known :=
  let w := Word.sym (.made k.regs.length) 0
  ⟨(d, .word w) :: k.regs, match most with | some n => (w, 0, n) :: k.facts | none => k.facts⟩

def Known.step (k : Known) (s : Stmt) : Known :=
  match written k.regs s with
  | some v => { k with regs := s.defRegs.map (·, v) ++ k.regs }
  | none => s.defRegs.foldl (Known.make · (loadMost s)) k

def Known.run (k : Known) : List Stmt → Known
  | [] => k
  | s :: ss => Known.run (k.step s) ss

/-- At the head of a block. -/
def startOf (ranges : List Range) : Known :=
  ⟨[], ranges.map fun r => (.sym (.head r.reg) 0, r.lo, r.hi)⟩

def anyWord : Nat × Nat := (0, 2 ^ 64 - 1)

/-- The bounds after adding `k`, which may be a small negative number: nothing is known if the sum may wrap. -/
def shift (b : Nat × Nat) (k : UInt64) : Nat × Nat :=
  if b.2 + k.toNat < 2 ^ 64 then (b.1 + k.toNat, b.2 + k.toNat)
  else if 2 ^ 64 - k.toNat ≤ b.1 ∧ b.2 < 2 ^ 64 then (b.1 - (2 ^ 64 - k.toNat), b.2 - (2 ^ 64 - k.toNat))
  else anyWord

def Facts.bounds (facts : Facts) : Word → Nat × Nat
  | .const c => (c.toNat, c.toNat)
  | .sym s k =>
    match facts.lookup (.sym s k) with
    | some b => b
    | none =>
      match facts.lookup (.sym s 0) with
      | some b => shift b k
      | none => anyWord

/-- The bounds of `x` once `x op y` holds. -/
def meet : CmpOp → Nat × Nat → Nat × Nat → Nat × Nat
  | .ult, x, y => (x.1, min x.2 (y.2 - 1))
  | .ule, x, y => (x.1, min x.2 y.2)
  | .ugt, x, y => (max x.1 (y.1 + 1), x.2)
  | .uge, x, y => (max x.1 y.1, x.2)
  | .eq, x, y => (max x.1 y.1, min x.2 y.2)
  | .ne, x, y => if y.2 = 0 then (max x.1 1, x.2) else x
  | _, x, _ => x

/-- The comparison that holds when the terminator takes its first target (`first`) or its second. -/
def guard (regs : Regs) (first : Bool) : Term → Option (CmpOp × Word × Word)
  | .br c _ _ _ _ =>
    match regs.get c with
    | .flag op a b => some (if first then op else op.invert, a, b)
    | .word w => some (if first then .ne else .eq, w, .const 0)
  | .brCmp op l r _ _ _ _ =>
    match regs.word l, regs.word r with
    | some a, some b => some (if first then op else op.invert, a, b)
    | _, _ => none
  | .brCmpImm op l imm _ _ _ _ =>
    match regs.get l with
    | .word w => some (if first then op else op.invert, w, .const (Proofs.signExt32 imm))
    | .flag cmp a b =>
      if Proofs.signExt32 imm = 0 then
        match op with
        | .ne => some (if first then cmp else cmp.invert, a, b)
        | .eq => some (if first then cmp.invert else cmp, a, b)
        | _ => none
      else none
  | _ => none

def Facts.learn (facts : Facts) : Option (CmpOp × Word × Word) → Facts
  | none => facts
  | some (op, a, b) =>
    let x := facts.bounds a
    let y := facts.bounds b
    (a, meet op x y) :: (b, meet op.flip y x) :: facts

/-- The targets of a terminator with their arguments, and whether it is the first of two. -/
def edges : Term → List (BlockId × Array VReg × Bool)
  | .jmp t a => [(t, a, true)]
  | .br _ t a e b => [(t, a, true), (e, b, false)]
  | .brCmp _ _ _ t a e b => [(t, a, true), (e, b, false)]
  | .brCmpImm _ _ _ t a e b => [(t, a, true), (e, b, false)]
  | _ => []

/-- A register of the target of a jump, or of a helper, in the words of the block that jumps or calls. A register that
is no parameter keeps its number over a jump. -/
def passed (regs : Regs) (params args : List VReg) (r : VReg) : Option Word :=
  match (params.zip args).lookup r with
  | some a => regs.word a
  | none => if params.contains r then none else regs.word r

def boundsOf (facts : Facts) : Option Word → Nat × Nat
  | some w => facts.bounds w
  | none => anyWord

def rangesOk (facts : Facts) (at_ : VReg → Option Word) (ranges : List Range) : Bool :=
  ranges.all fun r =>
    let b := boundsOf facts (at_ r.reg)
    decide (r.lo ≤ b.1 ∧ b.2 ≤ r.hi)

/-- The loops a block is in, without `loop`. -/
def takeLoop (loop : BlockId) : List Turns → Option (Turns × List Turns)
  | [] => none
  | t :: ts => if t.loop = loop then some (t, ts) else (takeLoop loop ts).map fun (u, us) => (u, t :: us)

/-- From `u`, whose counter is `x`, to `t`, whose counter is `x + k`: how many turns more or fewer are still to come.
`none` if the counter goes the other way, or may wrap. -/
def moved (facts : Facts) (u t : Turns) (k : UInt64) : Option (Nat × Nat) :=
  let b := facts.bounds (.sym (.head u.reg) 0)
  if t.up then
    if b.2 + k.toNat < 2 ^ 64 then
      let limit := t.limit - k.toNat
      some (limit - u.limit, min (u.limit - limit) (u.limit - b.2))
    else none
  else
    let j := if k = 0 then 0 else 2 ^ 64 - k.toNat
    if j ≤ b.1 then some (u.limit - (t.limit + j), min (t.limit + j - u.limit) (b.1 - u.limit)) else none

/-- What a loop takes from its start, with the counter in these bounds. -/
def fresh (t : Turns) (b : Nat × Nat) : Nat :=
  t.left (if t.up then b.1 else b.2) * t.bytes

/-- The turns at the target of an edge, paid from the turns at its source: what is missing, and what is left over
because a turn is over. -/
def settle (facts : Facts) (at_ : VReg → Option Word) : List Turns → List Turns → Nat × Nat
  | _, [] => (0, 0)
  | have_, t :: ts =>
    let word := at_ t.reg
    let start := (have_, fresh t (boundsOf facts word), 0)
    let (rest, pay, gain) :=
      match word, takeLoop t.loop have_ with
      | some (.sym (.head r) k), some (u, rest) =>
        if u.reg = r ∧ u.up = t.up ∧ u.bytes = t.bytes then
          match moved facts u t k with
          | some (more, fewer) => (rest, more * t.bytes, fewer * t.bytes)
          | none => start
        else start
      | _, _ => start
    let (pays, gains) := settle facts at_ rest ts
    (pay + pays, gain + gains)

/-- What is missing and what is left over along one edge, `none` if the target asks more than is known. -/
def edge (loops : Loops) (blocks : List Block) (k : Known) (t : Term) (here : List Turns)
    (e : BlockId × Array VReg × Bool) : Option (Nat × Nat) :=
  let there := atBlock loops e.1
  if there = ⟨[], []⟩ then some (0, 0) else
  match findBlock? blocks e.1 with
  | none => some (0, 0)
  | some b =>
    let facts := k.facts.learn (guard k.regs e.2.2 t)
    let at_ := passed k.regs b.params.toList e.2.1.toList
    if listNoDup b.params.toList && rangesOk facts at_ there.ranges then some (settle facts at_ here there.turns)
    else none

/-- Every call passes what the helper asks of its parameters. -/
def callOk (p : Program) (cert : AllocCert) (k : Known) (lbl : String) (args : Array VReg) : Bool :=
  let asks := (atBlock (cert.loops lbl) 0).ranges
  asks.isEmpty ||
    match findHelper? p.helpers.toList lbl with
    | none => false
    | some h => listNoDup h.params.toList && asks.all (fun r => h.params.toList.contains r.reg) &&
        rangesOk k.facts (passed k.regs h.params.toList args.toList) asks

def callsOk (p : Program) (cert : AllocCert) (k : Known) : List Stmt → Bool
  | [] => true
  | s :: ss =>
    (match s with
      | .call _ lbl args => callOk p cert k lbl args
      | .callTagWord _ _ lbl args => callOk p cert k lbl args
      | _ => true) && callsOk p cert (k.step s) ss

def checkLoops (p : Program) (cert : AllocCert) (need : Array Nat) (loops : Loops) (f : Func) : Bool :=
  let table := needTable need
  let at_ : BlockId → Nat := fun b => (table.get b).getD 0
  (atBlock loops 0).turns.isEmpty &&
  f.blocks.toList.all fun b =>
    let here := atBlock loops b.id
    let start := startOf here.ranges
    let bytes := stmtsBytes cert b.stmts.toList
    b.stmts.toList.all (stmtOk p) && callsOk p cert start b.stmts.toList && decide (bytes ≤ at_ b.id) &&
      (edges b.term).all fun e =>
        match edge loops f.blocks.toList (start.run b.stmts.toList) b.term here.turns e with
        | some (pay, gain) => decide (bytes + at_ e.1 + pay ≤ at_ b.id + gain)
        | none => false

def checkFunc (p : Program) (cert : AllocCert) (need : Array Nat) (loops : Loops) (f : Func) : Bool :=
  if loops.isEmpty && cert.helperLoops.isEmpty then checkPlain p cert need f else checkLoops p cert need loops f

private theorem find_zipIdx (l : List Nat) (k i : Nat) :
    ((l.zipIdx k).find? fun p => p.2 == i).map (·.1) = if k ≤ i then l[i - k]? else none := by
  induction l generalizing k with
  | nil => simp only [List.zipIdx_nil, List.find?_nil, Option.map_none, List.getElem?_nil, ite_self]
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.find?_cons]
    by_cases h : i = k
    · subst h
      simp
    · rw [beq_false_of_ne (Ne.symm h)]
      dsimp only
      rw [ih]
      by_cases hk : k ≤ i
      · have : i - k = (i - (k + 1)) + 1 := by omega
        rw [ite_eq_left hk, ite_eq_left (show k + 1 ≤ i by omega), this, List.getElem?_cons_succ]
      · rw [ite_eq_right hk, ite_eq_right (by omega)]

theorem needTable_get (need : Array Nat) (i : Nat) : ((needTable need).get i).getD 0 = need.getD i 0 := by
  rw [needTable, OptimizeProofs.NatTrie.get_ofList, find_zipIdx, ite_eq_left (Nat.zero_le _), Nat.sub_zero,
    Array.getElem?_toList, Array.getD_eq_getD_getElem?]

/-- The check as its parts read it. -/
theorem checkPlain_eq (p : Program) (cert : AllocCert) (need : Array Nat) (f : Func) :
    checkPlain p cert need f = f.blocks.toList.all fun b =>
      b.stmts.toList.all (stmtOk p) && decide (blockNeed cert need b ≤ need.getD b.id 0) := by
  have after_ : ∀ ts, afterWith (fun b => need.getD b 0) ts = after need ts := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [afterWith, after, ih]
  unfold checkPlain
  simp only [after_, needTable_get, blockNeed]
  rfl


/-- The frames of calls of depth up to `maxDepth` end here. -/
def frameTop (maxDepth : Nat) : Nat := 0x200000000 + 4096 * (maxDepth + 1)

/-- Where `alloc` buffers start: above the frames of 32 calls in every program, so that a pointer into a buffer
holds no private byte at any depth. -/
def floorTop (maxDepth : Nat) : Nat := frameTop (max maxDepth 32)

/-- The bytes between the floor and the cell. -/
def room (maxDepth : Nat) : Nat := 0x20003FFF8 - floorTop maxDepth

/-- The inequalities, and nothing else: the theorem below depends only on them. -/
def verifyAllocCert (p : Program) (maxDepth : Nat) (cert : AllocCert) : Bool :=
  decide (floorTop maxDepth ≤ 0x20003FFF8) &&
  checkFunc p cert cert.entry cert.entryLoops p.entry &&
  (atBlock cert.entryLoops 0).ranges.isEmpty &&
  decide (cert.entry.getD 0 0 ≤ room maxDepth) &&
  p.helpers.toList.all fun h => checkFunc p cert (cert.helper h.labelPrefix) (cert.loops h.labelPrefix) h

/-! ### Computing the certificate

Nothing here is trusted: `verifyAllocCert` checks the result. -/

private def bump (need : Array Nat) (b : BlockId) (n : Nat) : Array Nat :=
  let need := need ++ Array.replicate (b + 1 - need.size) 0
  need.setIfInBounds b (max (need.getD b 0) n)

private def roundFunc (cert : AllocCert) (cap : Nat) (f : Func) (loops : Loops) (need : Array Nat) : Array Nat :=
  f.blocks.foldl (init := need) fun need b =>
    if loops.isEmpty then bump need b.id (min cap (blockNeed cert need b)) else
    let here := atBlock loops b.id
    let k := (startOf here.ranges).run b.stmts.toList
    let bytes := stmtsBytes cert b.stmts.toList
    let most := (edges b.term).foldl (init := bytes) fun most e =>
      let (pay, gain) := (edge loops f.blocks.toList k b.term here.turns e).getD (cap, 0)
      max most (bytes + need.getD e.1 0 + pay - gain)
    bump need b.id (min cap most)

def round (p : Program) (cap : Nat) (cert : AllocCert) : AllocCert :=
  { cert with
    entry := roundFunc cert cap p.entry cert.entryLoops cert.entry
    helpers := p.helpers.toList.map fun h =>
      (h.labelPrefix, roundFunc cert cap h (cert.loops h.labelPrefix) (cert.helper h.labelPrefix)) }

def rounds (p : Program) (cap : Nat) : Nat → AllocCert → AllocCert
  | 0, cert => cert
  | n + 1, cert =>
    let next := round p cap cert
    if next = cert then cert else rounds p cap n next

def blockCount (p : Program) : Nat :=
  p.helpers.foldl (init := p.entry.blocks.size) fun n h => n + h.blocks.size

/-! #### Without loops

A computation of its own, because proofs have the kernel decide `checkAllocBound`: in `rounds` it did not get through a
program of two functions. -/

private def plainRoundFunc (cert : AllocCert) (cap : Nat) (f : Func) (need : Array Nat) : Array Nat :=
  f.blocks.foldl (init := need) fun need b =>
    let need := need ++ Array.replicate (b.id + 1 - need.size) 0
    need.setIfInBounds b.id (min cap (max (need.getD b.id 0) (blockNeed cert need b)))

private def plainRounds (p : Program) (cap : Nat) : Nat → AllocCert → AllocCert
  | 0, cert => cert
  | n + 1, cert =>
    let next : AllocCert :=
      { entry := plainRoundFunc cert cap p.entry cert.entry
        helpers := p.helpers.toList.map fun h =>
          (h.labelPrefix, plainRoundFunc cert cap h (cert.helper h.labelPrefix))
        entryLoops := []
        helperLoops := [] }
    if next = cert then cert else plainRounds p cap n next

/-! #### The loops

Bounds of registers by running every function until nothing changes, then for each loop the counter with the fewest
turns. At the end only the bounds that the check of the turns asks for are kept. -/

/-- Bounds of registers, `none` for a block that no path has reached. -/
private abbrev Bounds := Option (List Range)

private def hull (a b : List Range) : List Range :=
  a.filterMap fun r => (b.find? (·.reg == r.reg)).bind fun q =>
    if min r.lo q.lo = 0 ∧ 2 ^ 64 - 1 ≤ max r.hi q.hi then none else some ⟨r.reg, min r.lo q.lo, max r.hi q.hi⟩

/-- A bound that still moves goes on to the next constant of the function, then it is given up. -/
private def widen (stops : List Nat) (old new : List Range) : List Range :=
  new.filterMap fun r => (old.find? (·.reg == r.reg)).bind fun q =>
    let lo := if r.lo < q.lo then (stops.filter (· ≤ r.lo)).foldl max 0 else r.lo
    let hi := if q.hi < r.hi then (stops.filter (r.hi ≤ ·)).foldl min (2 ^ 64 - 1) else r.hi
    if lo = 0 ∧ hi = 2 ^ 64 - 1 then none else some ⟨r.reg, lo, hi⟩

private structure Node where
  block : Block
  /-- What the statements write, and the bounds they know by themselves. -/
  known : Known
  calls : List (String × List (Option Word))

private def nodesOf (f : Func) : List Node :=
  f.blocks.toList.map fun b =>
    let (k, calls) := b.stmts.foldl (init := (startOf [], [])) fun (k, calls) s =>
      let call := match s with
        | .call _ lbl args => [(lbl, args.toList.map k.regs.word)]
        | .callTagWord _ _ lbl args => [(lbl, args.toList.map k.regs.word)]
        | _ => []
      (k.step s, call ++ calls)
    ⟨b, k, calls⟩

private def Node.facts (n : Node) (ranges : List Range) : Facts :=
  n.known.facts ++ (startOf ranges).facts

private def constsOf (nodes : List Node) : List Nat :=
  let near := fun (c : UInt64) => [c.toNat - 1, c.toNat, c.toNat + 1]
  (nodes.flatMap fun n =>
    (n.known.regs.flatMap fun | (_, .word (.const c)) => near c | _ => []) ++
    match n.block.term with
    | .brCmpImm _ _ imm _ _ _ _ => near (Proofs.signExt32 imm)
    | _ => []).eraseDups

/-- The bounds at the target of an edge: of its parameters, and of the registers whose bounds are known. -/
private def sendRanges (facts : Facts) (regs : Regs) (params args : List VReg) (known : List VReg) : List Range :=
  let at_ := passed regs params args
  (params ++ known.filter (!params.contains ·)).filterMap fun r =>
    let b := boundsOf facts (at_ r)
    if b.1 = 0 ∧ 2 ^ 64 - 1 ≤ b.2 then none else some ⟨r, b.1, b.2⟩

private def regsIn (facts : Facts) : List VReg :=
  (facts.filterMap fun | (.sym (.head r) _, _) => some r | _ => none).eraseDups

/-- What one pass over the function sends to each block. -/
private def boundsPass (nodes : List Node) (start : List Range) (known : Std.HashMap BlockId (List Range)) :
    Std.HashMap BlockId (List Range) :=
  nodes.foldl (init := ({} : Std.HashMap BlockId (List Range)).insert 0 start) fun out n =>
    match known.get? n.block.id with
    | none => out
    | some ranges => (edges n.block.term).foldl (init := out) fun out e =>
      match nodes.find? (·.block.id == e.1) with
      | none => out
      | some t =>
        let facts := (n.facts ranges).learn (guard n.known.regs e.2.2 n.block.term)
        -- A register written in the block is known by its word only.
        let sent := sendRanges facts n.known.regs t.block.params.toList e.2.1.toList
          (regsIn facts ++ n.known.regs.map (·.1)).eraseDups
        out.insert e.1 <| match out.get? e.1 with
          | none => sent
          | some old => hull old sent

private def boundsOfFunc (nodes : List Node) (start : List Range) : Std.HashMap BlockId (List Range) := Id.run do
  let stops := constsOf nodes ++ start.flatMap fun r => [r.lo, r.hi, r.hi - 1, r.hi + 1]
  let mut known : Std.HashMap BlockId (List Range) := ({} : Std.HashMap _ _).insert 0 start
  -- Up, giving up what keeps moving, until nothing changes.
  for i in List.range (4 * nodes.length + 16) do
    let sent := boundsPass nodes start known
    let mut next := known
    for (b, new) in sent.toList do
      match known.get? b with
      | none => next := next.insert b new
      | some old => next := next.insert b (if i < 2 then hull old new else widen stops old (hull old new))
    let same := next.size == known.size && next.toList.all fun (b, r) => known.get? b == some r
    known := next
    if same then break
  -- Down again: a guard gives back what was given up.
  for _ in List.range 3 do
    known := boundsPass nodes start known
  return known

/-- The heads of loops with the blocks of each: what reaches a jump back without passing the head. -/
private def loopsOf (nodes : List Node) : List (BlockId × List BlockId) := Id.run do
  let succ := fun (b : BlockId) => ((nodes.find? (·.block.id == b)).map fun n => targets n.block.term).getD []
  let mut backs : List (BlockId × BlockId) := []
  let mut done : List BlockId := []
  let mut path : List (BlockId × List BlockId) := [(0, succ 0)]
  for _ in List.range (4 * nodes.length + 4) do
    match path with
    | [] => break
    | (b, []) :: rest => done := b :: done; path := rest
    | (b, t :: ts) :: rest =>
      path := (b, ts) :: rest
      if path.any (·.1 == t) then backs := (b, t) :: backs
      else if !done.contains t then path := (t, succ t) :: path
  let mut out : List (BlockId × List BlockId) := []
  for head in (backs.map (·.2)).eraseDups do
    let mut body := (head :: (backs.filter (·.2 == head)).map (·.1)).eraseDups
    for _ in List.range nodes.length do
      let more := nodes.filterMap fun n =>
        if !body.contains n.block.id && (targets n.block.term).any (fun t => t != head && body.contains t)
        then some n.block.id else none
      if more.isEmpty then break
      body := body ++ more
    out := (head, body) :: out
  -- The innermost first.
  return out.toArray.qsort (fun a b => a.2.length < b.2.length) |>.toList

/-- The register that counts in each block of the loop, when `p` counts at its head: `p`, or the next count once it is
written and the jump back passes that register. -/
private def countIn (nodes : List Node) (head : BlockId) (body : List BlockId) (p : VReg) :
    List (BlockId × VReg) := Id.run do
  let inside := nodes.filter (body.contains ·.block.id)
  let headParams := ((nodes.find? (·.block.id == head)).map (·.block.params.toList)).getD []
  let mut count : List (BlockId × VReg) := body.map (·, p)
  for n in inside do
    for e in edges n.block.term do
      if e.1 == head then
        match passed n.known.regs headParams e.2.1.toList p with
        | some (.sym (.head r) _) =>
          if r != p then
            -- From the blocks where `r` is made of `p`, on.
            let mut after : List BlockId := []
            for m in inside do
              if m.known.regs.any (·.1 == r) then
                after := after ++ (targets m.block.term).filter fun t => t != head && body.contains t
              else if m.block.params.contains r then after := m.block.id :: after
            for _ in List.range body.length do
              let more := (inside.filter (after.contains ·.block.id)).flatMap fun m =>
                (targets m.block.term).filter fun t => t != head && body.contains t && !after.contains t
              if more.isEmpty then break
              after := (after ++ more).eraseDups
            count := count.map fun (b, q) => (b, if after.contains b then r else q)
        | _ => pure ()
  return count

/-- The bytes of the longest way from the head of a loop back to it, with the loops inside already counted. -/
private def turnBytes (cert : AllocCert) (cap : Nat) (f : Func) (inside : List Node) (loops : Loops) (head : BlockId) :
    Nat := Id.run do
  -- The last block first: most edges go forward.
  let steps := inside.reverse.map fun n =>
    let here := atBlock loops n.block.id
    let k : Known := ⟨n.known.regs, n.facts here.ranges⟩
    let bytes := stmtsBytes cert n.block.stmts.toList
    let next := (edges n.block.term).filter fun e => inside.any (·.block.id == e.1)
    (n.block.id, next.map fun e =>
      let (pay, gain) := (edge loops f.blocks.toList k n.block.term here.turns e).getD (cap, 0)
      (e.1, bytes + pay, gain))
  let mut need : Array Nat := #[]
  for _ in List.range (inside.length + 1) do
    let old := need
    for (b, next) in steps do
      for (t, pay, gain) in next do
        need := bump need b (min cap (pay + (if t == head then 0 else need.getD t 0) - gain))
    if need == old then break
  return need.getD head 0

/-- In a block where a turn has begun, by the bounds of the counter, that turn is no longer to come. -/
private def addTurns (loops : Loops) (count : List (BlockId × VReg)) (p : VReg) (t : Turns) : Loops :=
  loops.map fun (b, a) => match count.lookup b with
    | some r =>
      let begun := r == p && ((a.ranges.find? (·.reg == p)).any fun q =>
        if t.up then q.hi < t.limit else t.limit < q.lo)
      let limit := if !begun then t.limit else if t.up then t.limit - 1 else t.limit + 1
      (b, { a with turns := a.turns ++ [{ t with reg := r, limit }] })
    | none => (b, a)

/-- The turns of the loops of `f` that allocate. -/
private def turnsOf (cert : AllocCert) (cap : Nat) (f : Func) (nodes : List Node)
    (bounds : Std.HashMap BlockId (List Range)) : Loops := Id.run do
  let mut loops : Loops := nodes.map fun n => (n.block.id, ⟨(bounds.get? n.block.id).getD [], []⟩)
  for (head, body) in loopsOf nodes do
    let inside := nodes.filter (body.contains ·.block.id)
    let bytes := turnBytes cert cap f inside loops head
    if bytes == 0 then continue
    let atHead := (atBlock loops head).ranges
    let params := ((nodes.find? (·.block.id == head)).map (·.block.params.toList)).getD []
    let mut best : Option (Nat × Loops) := none
    for p in params do
      let bound := (atHead.find? (·.reg == p)).getD ⟨p, 0, 2 ^ 64 - 1⟩
      let count := countIn nodes head body p
      -- Up to the largest count with which a turn ends, and one more; or down to 0.
      let tops := inside.filterMap fun n =>
        (((bounds.get? n.block.id).getD []).find? (·.reg == p)).bind fun r =>
          if r.hi < 2 ^ 64 - 1 then some (r.hi + 1) else none
      for (up, limit) in (tops.eraseDups.map (true, ·)) ++ [(false, 0)] do
        let cost := if up then limit - bound.lo else bound.hi
        if (best.map (·.1)).any (· ≤ cost) then continue
        let tried := addTurns loops count p ⟨head, p, up, limit, bytes⟩
        -- Every way round the loop must have paid its turn.
        if turnBytes cert cap f inside tried head == 0 then best := some (cost, tried)
    if let some (_, next) := best then loops := next
  return loops

/-- Keep the bounds that the turns ask for, and those they come from. `asks` are the parameters, by place, that are
asked of each helper. -/
private def prune (nodes : List Node) (loops : Loops) (asks : List (String × List Nat)) : Loops := Id.run do
  let base : Option Word → List VReg := fun | some (.sym (.head r) _) => [r] | _ => []
  let mut want : Std.HashMap BlockId (List VReg) := ({} : Std.HashMap _ _)
  for n in nodes do
    let called := n.calls.flatMap fun (lbl, args) =>
      let params := ((asks.lookup lbl).getD [])
      (params.filterMap fun i => args[i]?).flatMap base
    want := want.insert n.block.id called
  for _ in List.range (nodes.length + 2) do
    let old := want
    for n in nodes do
      let mut more := (want.get? n.block.id).getD []
      for e in edges n.block.term do
        match nodes.find? (·.block.id == e.1) with
        | none => pure ()
        | some t =>
          let at_ := passed n.known.regs t.block.params.toList e.2.1.toList
          let asked := ((want.get? e.1).getD []).flatMap fun r => base (at_ r)
          let counts := (atBlock loops e.1).turns.flatMap fun u => base (at_ u.reg)
          let tested := match guard n.known.regs e.2.2 n.block.term with
            | some (_, a, b) =>
              let both := base (some a) ++ base (some b)
              if (asked ++ counts).any both.contains then both else []
            | none => []
          more := more ++ asked ++ counts ++ tested
      want := want.insert n.block.id more.eraseDups
    if want.toList.all fun (b, r) => ((old.get? b).map (·.length)) == some r.length then break
  return loops.filterMap fun (b, a) =>
    let keep := (want.get? b).getD []
    let a := { a with ranges := a.ranges.filter fun r => keep.contains r.reg }
    if a = ⟨[], []⟩ then none else some (b, a)

/-- The turns of all loops that allocate, and the bounds they need. -/
private def findLoops (p : Program) (cap : Nat) : AllocCert := Id.run do
  let funcs := p.entry :: p.helpers.toList
  let nodes := funcs.map nodesOf
  -- The bounds of the parameters of each helper: what all calls pass.
  let mut starts : List (String × Bounds) := p.helpers.toList.map fun h => (h.labelPrefix, none)
  let mut bounds := nodes.zipIdx.map fun (n, i) => if i = 0 then boundsOfFunc n [] else {}
  for _ in List.range (funcs.length + 1) do
    let mut next : List (String × Bounds) := p.helpers.toList.map fun h => (h.labelPrefix, none)
    for (ns, known) in nodes.zip bounds do
      for n in ns do
        if let some ranges := known.get? n.block.id then
          for (lbl, args) in n.calls do
            if let some h := p.helpers.toList.find? (·.labelPrefix == lbl) then
              let sent := (h.params.toList.zip args).filterMap fun (r, w) =>
                let b := boundsOf (n.facts ranges) w
                if b.1 = 0 ∧ 2 ^ 64 - 1 ≤ b.2 then none else some (Range.mk r b.1 b.2)
              next := next.map fun (l, old) => if l == lbl then (l, match old with
                | none => some sent
                | some old => some (hull old sent)) else (l, old)
    if next = starts then break
    starts := next
    bounds := (nodes.zip (none :: starts.map (·.2))).zipIdx.map fun ((n, s), i) =>
      if i = 0 then bounds.headD {} else match s with
        | some s => boundsOfFunc n s
        | none => {}
  -- What a turn takes includes the helpers it calls: as many passes as calls are deep.
  let mut cert : AllocCert := ⟨#[], [], [], []⟩
  for _ in List.range (funcs.length + 1) do
    let found := (funcs.zip (nodes.zip bounds)).map fun (f, n, b) => turnsOf cert cap f n b
    let next := rounds p cap (blockCount p + 1)
      ⟨#[], [], found.headD [], (p.helpers.toList.map (·.labelPrefix)).zip found.tail⟩
    if next = cert then break
    cert := next
  -- Keep what is asked.
  let mut asks : List (String × List Nat) := []
  let mut loops : List Loops := []
  for _ in List.range (funcs.length + 1) do
    loops := (funcs.zip (nodes.zip (cert.entryLoops :: cert.helperLoops.map (·.2)))).map fun (f, n, l) =>
      prune n l asks
    let next := (p.helpers.toList.zip loops.tail).filterMap fun (h, l) =>
      let params := ((atBlock l 0).ranges.map (·.reg)).filterMap fun r => h.params.toList.idxOf? r
      if params.isEmpty then none else some (h.labelPrefix, params)
    if next = asks then break
    asks := next
  return rounds p cap (blockCount p + 1)
    ⟨#[], [], loops.headD [], ((p.helpers.toList.map (·.labelPrefix)).zip loops.tail).filter (!·.2.isEmpty)⟩

/-- Without a loop or a recursion that allocates, a longest path visits each block at most once. Nearly always a few
rounds are enough, and `plainRounds` stops when one changes nothing. -/
def plainAllocCert (p : Program) (cap : Nat) : AllocCert :=
  plainRounds p cap (blockCount p + 1) ⟨#[], [], [], []⟩

def computeAllocCert (p : Program) (maxDepth : Nat) : AllocCert :=
  let cert := plainAllocCert p (room maxDepth + 1)
  if verifyAllocCert p maxDepth cert then cert else
  let counted := findLoops p (room maxDepth + 1)
  if verifyAllocCert p maxDepth counted then counted else cert

def checkAllocBound (p : Program) (maxDepth : Nat) : Bool :=
  verifyAllocCert p maxDepth (computeAllocCert p maxDepth)

/-- Why `checkAllocBound` refused. -/
def explainAllocBound (p : Program) (maxDepth : Nat) : Option String :=
  if checkAllocBound p maxDepth then none else
  let wide := 2 ^ 32
  let plain := plainAllocCert p wide
  let cert := if round p wide plain = plain && plain.entry.getD 0 0 < wide then plain else findLoops p wide
  let next := round p wide cert
  let most := fun (need : Array Nat) => need.foldl max 0
  let funcs := (p.entry.name, cert.entry, next.entry) ::
    p.helpers.toList.map fun h => (h.name, cert.helper h.labelPrefix, next.helper h.labelPrefix)
  match funcs.reverse.find? (fun f => f.2.1 != f.2.2 || wide ≤ most f.2.1) with
  | some f => some s!"`{f.1}` allocates on a loop with no known bound on the number of its turns: compare the \
      count with a constant before the loop"
  | none =>
    if floorTop maxDepth ≤ 0x20003FFF8 ∧ room maxDepth < cert.entry.getD 0 0 then
      some s!"`{p.entry.name}` may take {cert.entry.getD 0 0} bytes of stack buffers, {room maxDepth} are free: \
        buffers start above the frames of {max maxDepth 32} nested calls, so that a pointer into one reaches no frame"
    else some "an `alloc` of a negative size, a call of a missing function, or calls too deep for a buffer region"

/-- The longest chain of calls from any function, after `checkCallGraph` has found no cycle. It is the depth of
`ReplayLayout.inferFrame`. -/
def callDepth (p : Program) : Nat :=
  let funcs := #[p.entry] ++ p.helpers
  let step := fun (depth : Std.HashMap String Nat) (f : Func) => f.blocks.foldl (init := 0) fun d b =>
    b.stmts.foldl (init := d) fun d s => match s with
      | .call _ lbl _ => max d (depth.getD lbl 0 + 1)
      | .callTagWord _ _ lbl _ => max d (depth.getD lbl 0 + 1)
      | _ => d
  let rounds := (List.range funcs.size).foldl (init := ({} : Std.HashMap String Nat)) fun depth _ =>
    p.helpers.foldl (init := depth) fun depth h => depth.insert h.labelPrefix (step depth h)
  p.helpers.foldl (init := step rounds p.entry) fun d h => max d (step rounds h)

def usesAlloc (p : Program) : Bool :=
  (#[p.entry] ++ p.helpers).any fun f => f.blocks.any fun b => b.stmts.any fun
    | .alloc _ _ => true
    | _ => false

/-- The gate of `certify`: why a program that uses `stackAlloc` is refused. `depth` is taken from the lowered program,
also when `p` is the optimised one: dropping a call must not give more room. -/
def allocGate (p : Program) (depth : Nat := callDepth p) : Option String :=
  if usesAlloc p then explainAllocBound p depth else none

end LeanSVM.Compiler.AllocBound
