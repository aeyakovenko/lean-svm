/-
  A rewrite of the raw IR used only to check which addresses it touches (lean-svm#173).

  The spill check knows some patterns only in the form the optimizer leaves them: a constant operand
  in `binImm`, a constant added to a base inside the load's offset, a comparison inside the branch, no
  unreachable block. `normalize` puts a raw program in that form and `checkNormal` accepts the pair.
  Nothing compiles the result. `checkNormal` is what proofs are about: `normalize` may change freely.

  No statement is added or removed. Blocks may be dropped if no kept block jumps to them.
-/
import LeanSVM.Compiler.LowerProofs
import Std.Data.HashMap

namespace LeanSVM.Compiler.CellNormal

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler Proofs LowerProofs

/-- What the statements seen so far in one block say about registers. -/
structure Facts where
  /-- `r = k` -/
  consts : List (VReg × UInt64) := []
  /-- `r = b + k` -/
  adds : List (VReg × VReg × UInt64) := []
  /-- `r = (l op r')` as 0 or 1 -/
  cmps : List (VReg × CmpOp × VReg × VReg) := []

def Facts.const? (f : Facts) (r : VReg) : Option UInt64 := (f.consts.find? (·.1 == r)).map (·.2)
def Facts.add? (f : Facts) (r : VReg) : Option (VReg × UInt64) := (f.adds.find? (·.1 == r)).map (·.2)
def Facts.cmp? (f : Facts) (r : VReg) : Option (CmpOp × VReg × VReg) := (f.cmps.find? (·.1 == r)).map (·.2)

/-- Forget everything that mentions `d`. -/
def Facts.kill (f : Facts) (d : VReg) : Facts :=
  { consts := f.consts.filter fun e => e.1 != d
    adds := f.adds.filter fun e => e.1 != d && e.2.1 != d
    cmps := f.cmps.filter fun e => e.1 != d && e.2.2.1 != d && e.2.2.2 != d }

/-- `d = l + k`, stated over `l`'s own base if it has one. -/
def Facts.addBase (g : Facts) (d l : VReg) (k : UInt64) : Facts :=
  match g.add? l with
  | some (b, j) => if b != d then { g with adds := (d, b, j + k) :: g.adds } else g
  | none => { g with adds := (d, l, k) :: g.adds }

/-- Facts after a statement. -/
def Facts.step (f : Facts) (s : Stmt) : Facts :=
  match s.defRegs with
  | [] => f
  | d :: more =>
    let g := more.foldl Facts.kill (f.kill d)
    match s with
    | .constImm _ k => { g with consts := (d, k) :: g.consts }
    | .binOp .add64 _ l r =>
        match f.const? r with
        | some k => if l != d then g.addBase d l k else g
        | none =>
          match f.const? l with
          | some k => if r != d then g.addBase d r k else g
          | none => g
    | .binImm .add64 _ l i => if l != d then g.addBase d l (signExt32 i) else g
    | .cmp op _ l r => if l != d && r != d then { g with cmps := (d, op, l, r) :: g.cmps } else g
    | _ => g

/-- Everything `f` says, `g` says too. -/
def Facts.le (f g : Facts) : Bool :=
  f.consts.all (g.consts.contains ·) && f.adds.all (g.adds.contains ·) && f.cmps.all (g.cmps.contains ·)

/-- What is known on entry to each block of a function. A block that is not listed knows nothing. -/
abbrev FuncFacts := List (BlockId × Facts)

def FuncFacts.at (c : FuncFacts) (id : BlockId) : Facts := ((c.find? (·.1 == id)).map (·.2)).getD {}

/-- The 64-bit operations that cannot trap: a constant right operand can sit in the statement. -/
def immOp : BinOp → Bool
  | .add64 | .and64 | .mul64 | .or64 | .xor64 | .lsh64 | .rsh64 => true
  | _ => false

def negCmp : CmpOp → CmpOp
  | .eq => .ne | .ne => .eq | .ult => .uge | .uge => .ult | .ule => .ugt | .ugt => .ule
  | .slt => .sge | .sge => .slt | .sle => .sgt | .sgt => .sle

/-- The comparison with the operands swapped. -/
def swapCmp : CmpOp → CmpOp
  | .ult => .ugt | .ugt => .ult | .ule => .uge | .uge => .ule
  | .slt => .sgt | .sgt => .slt | .sle => .sge | .sge => .sle
  | .eq => .eq | .ne => .ne

/-- The operations among `immOp` whose operands may be swapped. -/
def commOp : BinOp → Bool
  | .add64 | .and64 | .mul64 | .or64 | .xor64 => true
  | _ => false

/-- `b' + o'` is the address `b + o`. -/
def checkAddr (f : Facts) (b : VReg) (o : Int16) (b' : VReg) (o' : Int16) : Bool :=
  (b == b' && o == o') ||
  match f.add? b with
  | some (b0, k) => b' == b0 && signExt16 o' == k + signExt16 o
  | none => false

/-- `t` does what `s` does where the facts hold. -/
def checkStmt (f : Facts) (s t : Stmt) : Bool :=
  decide (s = t) ||
  match s, t with
  | .binOp op d l r, .binImm op' d' x i =>
      d == d' &&
      ((x == l && match f.const? r with
          | some k =>
              (immOp op && op' == op && signExt32 i == k) ||
              (op == .sub64 && op' == .add64 && signExt32 i == 0 - k)
          | none => false) ||
       (x == r && commOp op && op' == op && f.const? l == some (signExt32 i)))
  | .load sz d b o, .load sz' d' b' o' => sz == sz' && d == d' && checkAddr f b o b' o'
  | .store sz b o v, .store sz' b' o' v' => sz == sz' && v == v' && checkAddr f b o b' o'
  | .storeImm sz b o v, .storeImm sz' b' o' v' => sz == sz' && v == v' && checkAddr f b o b' o'
  | _, _ => false

def checkStmts : Facts → List Stmt → List Stmt → Option Facts
  | f, [], [] => some f
  | f, s :: ss, t :: ts => if checkStmt f s t then checkStmts (f.step s) ss ts else none
  | _, _, _ => none

/-- `u` states the branch `(l op r)` (to `tB` if true) without the boolean register. -/
def checkFused (f : Facts) (op : CmpOp) (l r : VReg) (tB : BlockId) (tA : Array VReg) (eB : BlockId)
    (eA : Array VReg) : Term → Bool
  | .brCmp op' l' r' tB' tA' eB' eA' =>
      op' == op && l' == l && r' == r && tB' == tB && tA' == tA && eB' == eB && eA' == eA
  | .brCmpImm op' x i tB' tA' eB' eA' =>
      ((op' == op && x == l && f.const? r == some (signExt32 i)) ||
       (op' == swapCmp op && x == r && f.const? l == some (signExt32 i))) &&
      tB' == tB && tA' == tA && eB' == eB && eA' == eA
  | _ => false

def checkTerm (f : Facts) (t u : Term) : Bool :=
  decide (t = u) ||
  match t with
  | .brCmpImm bop c imm tB tA eB eA =>
      imm == 0 &&
      match f.cmp? c with
      | some (op, l, r) =>
          (bop == .eq && checkFused f (negCmp op) l r tB tA eB eA u) ||
          (bop == .ne && checkFused f op l r tB tA eB eA u)
      | none => false
  | _ => false

def succs : Term → List BlockId
  | .jmp t _ => [t]
  | .br _ t _ e _ | .brCmp _ _ _ t _ e _ | .brCmpImm _ _ _ t _ e _ => [t, e]
  | .ret _ | .retTagWord .. | .unreach => []

/-- What a jump keeps: the facts that do not mention a parameter of the target. -/
def Facts.enter (f : Facts) (ps : Array VReg) : Facts := ps.foldl Facts.kill f

/-- `b` rewrites `a` given the facts on entry, and leaves what `c` claims for the blocks it jumps to. -/
def checkBlock (c : FuncFacts) (blocks : List Block) (a b : Block) : Bool :=
  a.id == b.id && a.params == b.params &&
  match checkStmts (c.at b.id) a.stmts.toList b.stmts.toList with
  | some f =>
      checkTerm f a.term b.term &&
      (succs b.term).all fun t => match findBlock? blocks t with
        | some tb => (c.at t).le (f.enter tb.params)
        | none => false
  | none => false

/-- Every block of `g` rewrites the block of `f` with its id, and `g`'s blocks jump only to `g`'s blocks. -/
def checkFunc (c : FuncFacts) (f g : Func) : Bool :=
  f.name == g.name && f.labelPrefix == g.labelPrefix && f.isEntry == g.isEntry &&
  f.params == g.params && f.stackAllocBytes == g.stackAllocBytes &&
  (c.at 0).le {} && (findBlock? g.blocks.toList 0).isSome &&
  decide (g.blocks.toList.map (·.id)).Nodup &&
  g.blocks.toList.all fun b =>
    match findBlock? f.blocks.toList b.id with
    | some a => checkBlock c g.blocks.toList a b
    | none => false

def checkFuncs : List FuncFacts → List Func → List Func → Bool
  | _, [], [] => true
  | c :: cs, f :: fs, g :: gs => checkFunc c f g && checkFuncs cs fs gs
  | _, _, _ => false

/-- `norm` is `raw` as far as any run of `raw` can tell. `facts` lists the entry function first. -/
def checkNormal (facts : List FuncFacts) (raw norm : Program) : Bool :=
  (match facts with
   | c :: cs => checkFunc c raw.entry norm.entry && checkFuncs cs raw.helpers.toList norm.helpers.toList
   | [] => false) &&
  raw.rodata.data == norm.rodata.data

/-! ### The rewrite (unproved; `checkNormal` judges its result) -/

private def fits32 (k : UInt64) : Bool := signExt32 k.toUInt32.toInt32 == k

private def normAddr (f : Facts) (b : VReg) (o : Int16) : VReg × Int16 :=
  match f.add? b with
  | some (b0, k) =>
      let o' := (k + signExt16 o).toUInt16.toInt16
      if signExt16 o' == k + signExt16 o then (b0, o') else (b, o)
  | none => (b, o)

private def normStmt (f : Facts) (s : Stmt) : Stmt :=
  match s with
  | .binOp op d l r =>
      match f.const? r with
      | some k =>
          if immOp op && fits32 k then .binImm op d l k.toUInt32.toInt32
          else if op == .sub64 && fits32 (0 - k) then .binImm .add64 d l (0 - k).toUInt32.toInt32
          else s
      | none =>
          match f.const? l with
          | some k => if commOp op && fits32 k then .binImm op d r k.toUInt32.toInt32 else s
          | none => s
  | .load sz d b o => let (b', o') := normAddr f b o; .load sz d b' o'
  | .store sz b o v => let (b', o') := normAddr f b o; .store sz b' o' v
  | .storeImm sz b o v => let (b', o') := normAddr f b o; .storeImm sz b' o' v
  | s => s

private def fuse (f : Facts) (op : CmpOp) (l r : VReg) (tB : BlockId) (tA : Array VReg) (eB : BlockId)
    (eA : Array VReg) : Term :=
  match f.const? r with
  | some k =>
      if fits32 k then .brCmpImm op l k.toUInt32.toInt32 tB tA eB eA else .brCmp op l r tB tA eB eA
  | none =>
      match f.const? l with
      | some k =>
          if fits32 k then .brCmpImm (swapCmp op) r k.toUInt32.toInt32 tB tA eB eA
          else .brCmp op l r tB tA eB eA
      | none => .brCmp op l r tB tA eB eA

private def normTerm (f : Facts) (t : Term) : Term :=
  match t with
  | .brCmpImm bop c imm tB tA eB eA =>
      if imm != 0 then t else
      match f.cmp? c with
      | some (op, l, r) =>
          if bop == .eq then fuse f (negCmp op) l r tB tA eB eA
          else if bop == .ne then fuse f op l r tB tA eB eA
          else t
      | none => t
  | t => t

private def Facts.meet (f g : Facts) : Facts :=
  { consts := f.consts.filter (g.consts.contains ·), adds := f.adds.filter (g.adds.contains ·),
    cmps := f.cmps.filter (g.cmps.contains ·) }

/-- Entry facts of every block reached from block 0: what holds on all the ways in. -/
private def inferFacts (g : Func) : FuncFacts := Id.run do
  let mut known : Std.HashMap BlockId Facts := ({} : Std.HashMap BlockId Facts).insert 0 {}
  for _ in [:g.blocks.size + 2] do
    let mut changed := false
    for b in g.blocks do
      let some f := known[b.id]? | continue
      let out := b.stmts.foldl Facts.step f
      for t in succs b.term do
        let some tb := findBlock? g.blocks.toList t | continue
        if t != 0 then
          let into := out.enter tb.params
          match known[t]? with
          | none => known := known.insert t into; changed := true
          | some old =>
              let new := old.meet into
              unless old.le new do known := known.insert t new; changed := true
    unless changed do break
  return g.blocks.toList.filterMap fun b => (known[b.id]?).map (b.id, ·)

private def normBlock (c : FuncFacts) (b : Block) : Block :=
  let (f, out) := b.stmts.foldl (init := (c.at b.id, (#[] : Array Stmt)))
    fun (f, out) s => (f.step s, out.push (normStmt f s))
  { b with stmts := out, term := normTerm f b.term }

private def normFunc (g : Func) : Func × FuncFacts :=
  let c := inferFacts g
  -- the listed blocks are the ones a jump can reach
  ({ g with blocks := (g.blocks.filter fun b => c.any (·.1 == b.id)).map (normBlock c) }, c)

/-- The rewritten program and the facts `checkNormal` needs. -/
def normalize (p : Program) : Program × List FuncFacts :=
  let entry := normFunc p.entry
  let helpers := p.helpers.map normFunc
  ({ p with entry := entry.1, helpers := helpers.map (·.1) }, entry.2 :: helpers.toList.map (·.2))

end LeanSVM.Compiler.CellNormal
