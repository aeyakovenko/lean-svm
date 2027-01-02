/- Static call-graph and spill-write safety gates (lean-svm#58). -/
import LeanSVM.Compiler.IR
import Std.Data.HashMap
namespace LeanSVM.Compiler
def maxCallDepth : Nat := 64
def checkCallGraph (prog : Program) : Option String := Id.run do
  let funcs := #[prog.entry] ++ prog.helpers
  let n := funcs.size
  let mut labelToNode : Std.HashMap String Nat := {}
  for i in [1:n] do
    let lbl := funcs[i]!.labelPrefix
    if lbl.isEmpty || lbl == prog.entry.labelPrefix || labelToNode.contains lbl then
      return some s!"TraceSpillSafe violation: invalid or duplicate helper label '{lbl}'"
    labelToNode := labelToNode.insert lbl i
  let mut adj : Array (Array Nat) := Array.replicate n #[]
  let mut inDeg : Array Nat := Array.replicate n 0
  for u in [0:n] do
    for blk in funcs[u]!.blocks do for s in blk.stmts do
      match s with
      | .call _ lbl _ | .callTagWord _ _ lbl _ =>
        match labelToNode.get? lbl with
        | none => return some s!"TraceSpillSafe violation: call to unknown helper '{lbl}'"
        | some v =>
          adj := adj.modify u (·.push v)
          inDeg := inDeg.modify v (· + 1)
      | _ => pure ()
  let mut queue : Array Nat := #[]
  for i in [0:n] do if inDeg[i]! == 0 then queue := queue.push i
  let mut depth : Array (Option Nat) := (Array.replicate n none).set! 0 (some 0)
  let mut head : Nat := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    for v in adj[u]! do
      if let some d := depth[u]! then
        if d + 1 >= maxCallDepth then
          return some s!"TraceSpillSafe violation: static call depth >= {maxCallDepth} exceeds maxCallDepth"
        depth := depth.set! v (some (max (d + 1) (depth[v]!.getD 0)))
      inDeg := inDeg.modify v (· - 1)
      if inDeg[v]! == 0 then queue := queue.push v
  if head < n then return some "TraceSpillSafe violation: recursive call to outlined helper (cycle in call graph)"
  return none
private def spillRequire (o : Option α) (e : String) : Except String α := o.elim (.error e) .ok
inductive WalkKind where
  | any | inBounds | nonDup | dup | atEnd | atEndIx (minIx : Nat)
  | fixed (idx minIx : Nat) (nonDup : Bool := false)
  | someAcc (nonDup : Bool := false)
  | nonDupOr (idx : Nat)
  | progId | ixSpan (rem : Nat) | accRead (rem : Nat)
  deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

def WalkKind.maxOff : WalkKind → Int
  | .nonDup => 10336
  | .atEnd => 40
  | .atEndIx m => 40 + (m : Int)
  | .fixed _ m nd => if nd then max 10336 (40 + (m : Int)) else 40 + (m : Int)
  | .someAcc nd => if nd then 10336 else 8
  | .progId => 32
  | .ixSpan rem | .accRead rem => (rem : Int)
  | _ => 8

inductive Acc0Val where
  | dupByte | dataLen
  /-- Known of account `idx`, whatever the word is: it is a copy of an earlier one, or it is not. -/
  | state (idx : Nat) (isNonDup : Bool)
  /-- The bytes from account `idx` to the next one; without `aligned`, not yet rounded down to a multiple of eight. -/
  | stride (idx : Nat) (aligned : Bool)
  | fixedDup (idx : Nat)
  | fixedDataLen (idx minLen : Nat)
  | fixedDataBound (idx : Nat) (slack : Nat := 0) (below : Nat := 18446744073709551615)
  deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

/-- How a loop over the accounts counts, at account `k`: `down`, the accounts that are left, or `up`, the accounts
since `base`; the word of an `up` counter is at most `hi`. -/
inductive WalkDir where
  | down | up (base hi : Nat)
  deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

def WalkDir.le : WalkDir → WalkDir → Bool
  | .down, .down => true
  | .up b1 h1, .up b2 h2 => b1 == b2 && decide (h1 ≤ h2)
  | _, _ => false

inductive BoxZone where
  | any | hdrSafe | belowAcc
  deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

def BoxZone.le : BoxZone → BoxZone → Bool
  | .belowAcc, _ => true
  | .hdrSafe, .hdrSafe | .hdrSafe, .any => true
  | .any, .any => true
  | _, _ => false

def BoxZone.join : BoxZone → BoxZone → BoxZone
  | .belowAcc, .belowAcc => .belowAcc
  | .any, _ | _, .any => .any
  | _, _ => .hdrSafe

def BoxZone.preservesHdr : BoxZone → Bool
  | .any => false
  | .hdrSafe | .belowAcc => true

/-! ## The allocation region (lean-svm#173)

`stackAlloc` lowered to a count of bytes taken, kept in one word, the cell. Offsets, like those of `stackPtr`, are addresses
relative to the entry frame's `r10` (0x200001000): the region lies above the frames, so they are positive. -/

/-- The cell's address: the last word of the VM's stack region. -/
def regionCell : UInt64 := 0x20003FFF8

/-- The cell's offset: the end of the region. -/
def regionTop : Int := 0x3EFF8

inductive SpillVal where
  | bot | unknown | const (v : UInt64) | inputPtr (lo hi : Int) | rodataPtr
  | purePtrBox (bytes : Nat) | callerBox (clean : Bool) (bytes : Nat) (zone : BoxZone := .any)
  | range (lo hi : Int) | modRange (neg hi : Nat) | bits (lo hi : Int) (mask value : UInt64)
  | accOffset (ks : Array Nat) (lo hi : Int) | header (k : Nat) (length : Bool) (lo hi : Int)
  | accCursor (k : Nat) | accLength (k : Nat) | numAccs (lo hi : Nat) | numAccsSub (k : Nat) (lo hi : Int)
  | stride (k : Nat) (pad : Int) (aligned : Bool) (lo hi : Int)
  | stackPtr (boxLo boxHi lo hi : Int)
  /-- A pointer into the allocation `[boxLo, boxHi)`. -/
  | regionPtr (boxLo boxHi lo hi : Int)
  | accCount
  /-- The number of accounts, at least `minAccs`; the word is at most `hi`. -/
  | accCountGe (minAccs hi : Nat)
  /-- The number of accounts from `idx` on; the word is at most `hi`. -/
  | accRem (idx hi : Nat)
  | accIxLen | acc0 (v : Acc0Val)
  | ixBound (base stride : Nat) (lo hi : Int)
  | accWalk (next : Bool) (kind : WalkKind) | accWalkOff (kind : WalkKind) (off : Int)
  | accIdx (dir : WalkDir) (next inBounds : Bool) | accDupByte | accWalkDataLen | accWalkStride (aligned : Bool)
  /-- `room` bytes from here are in no frame: input, below the stack, or above `0x200001000 + floor`. -/
  | noFrame (floor : Int) (room : Nat)
  deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited
def spillAddr : SpillVal → SpillVal
  | .accOffset ks l h => .inputPtr (8 + ks.foldl min 255 * 8 + l)
      (8 + ks.foldl max 0 * 10500000 + h)
  | .accCursor k => .inputPtr (8 + k * 8) (8 + k * 10500000)
  | .accLength k => .inputPtr (88 + k * 8) (88 + k * 10500000) | v => v
def spillRange : SpillVal → Int × Int
  | .const v => (v.toNat, v.toNat)
  | .range l h | .bits l h .. | .header _ _ l h | .numAccsSub _ l h => (l, h)
  | .stride _ _ _ l h | .numAccs l h | .ixBound _ _ l h => (l, h)
  | .accCountGe _ h | .accRem _ h | .accIdx (.up _ h) _ _ => (0, h)
  | .accDupByte | .acc0 .dupByte | .acc0 (.fixedDup _) => (0, 255)
  | .acc0 (.fixedDataLen _ m) => (m, 18446744073709551615)
  | .acc0 (.fixedDataBound _ _ b) => (0, b)
  | _ => (0, 18446744073709551615)
private def spillScalar (v : SpillVal) : SpillVal := match v with
  | .header _ true l h | .stride _ _ _ l h => .range l h | _ => v
/-- The floor of every input address: `0x400000000 - 0x200001000`. -/
def inputFloor : Int := 0x1FFFFF000
/-- What a pointer value says about staying out of the frames. -/
def asNoFrame : SpillVal → Option (Int × Nat)
  | .noFrame f r => some (f, r)
  | .accWalk false _ | .accWalkOff .. => some (inputFloor, 4294967296)
  | .regionPtr bl bh _ h => if 0 ≤ bl && h ≤ bh && bh ≤ regionTop then some (bl, (bh - h).toNat) else none
  | v => match spillAddr v with
    -- Any address at or above the account region, read back and range-checked or not, says what a walk pointer does.
    | .inputPtr l h => if 0 ≤ l && l ≤ h then some (inputFloor, 4294967296) else none
    | _ => none
def spillCapacity : SpillVal → Nat
  | .stackPtr _ bh _ h | .regionPtr _ bh _ h => (bh - h).toNat | .purePtrBox n | .callerBox _ n _ => n | _ => 0
def SpillVal.join (a b : SpillVal) (widen : Bool := false) : SpillVal :=
  if a == .bot then b else if b == .bot || a == b then a else
  match a, b with
  | .accCursor k, .accCursor j => .accOffset #[k, j] 0 0
  | .accOffset ks l h, .accCursor j | .accCursor j, .accOffset ks l h =>
    .accOffset (if ks.contains j then ks else ks.push j) (min l 0) (max h 0)
  | .accOffset ks l h, .accOffset js x y =>
    -- A pointer that moves along an account gets a few bytes further each turn. Doubling gets to the end in a few turns.
    .accOffset (ks ++ js.filter fun k => !ks.contains k) (min l x)
      (if widen && l < h && h < y then y.toNat.nextPowerOfTwo else max h y)
  | .header k b l h, .header j c x y =>
    if k == j && b == c then .header k b (min l x) (max h y) else .range (min l x) (max h y)
  | _, _ => match spillAddr a, spillAddr b with
    | .numAccs l h, .numAccs x y => .numAccs (min l x) (max h y)
    | .numAccsSub k x y, .numAccsSub j l h => if k != j then .unknown else
      -- Both words are `numAccounts - k`; `a` is the older one, so a bound that moves is widened.
      .numAccsSub k (if widen && l < x then 0 else min x l)
        (if widen && h > y then 18446744073709551615 else max y h)
    | .inputPtr l h, .inputPtr x y =>
      if !widen || l == h then .inputPtr (min l x) (max h y)
      else if l ≤ x && y ≤ h then .inputPtr l h else .unknown
    | .stackPtr bl bh l h, .stackPtr cl ch x y =>
      if bl == cl && bh == ch then .stackPtr bl bh (min l x) (max h y)
      else .purePtrBox (min (spillCapacity a) (spillCapacity b))
    | .purePtrBox _, .stackPtr .. | .stackPtr .., .purePtrBox _ | .purePtrBox _, .purePtrBox _ =>
      .purePtrBox (min (spillCapacity a) (spillCapacity b))
    | .callerBox c1 m b1, .callerBox c2 n b2 => .callerBox (c1 && c2) (min m n) (b1.join b2)
    | .const _, .const _ | .range .., .const _ | .const _, .range .. | .range .., .range .. =>
      let ((x, y), (l, h)) := (spillRange a, spillRange b)
      .range (if widen && l < x then 0 else min x l)
        (if widen && h > y then 18446744073709551615 else max y h)
    | _, _ => .unknown
def spillInput (l h : Int) : Bool := 0x300000000 < 0x400000000 + l && 0x400000000 + h < 0x10000000000000000
private def SpillVal.shift (a : SpillVal) (d : Int) : SpillVal :=
  match a with
  | .accOffset k l h =>
    if -8 ≤ l + d && h + d < 10500000 then .accOffset k (l + d) (h + d) else .unknown
  | .accCursor k | .accLength k =>
    if d == 0 then a else if a == .accCursor k && d == 80 then .accLength k else
    let base : Int := if a == .accLength k then 88 else 8
    let (l, h) : Int × Int := (base + k * 8 + d, base + k * 10500000 + d)
    if spillInput l h then
      .accOffset #[k] (base - 8 + d) (base - 8 + d) else .unknown
  | .inputPtr 0 0 => if d == 8 then .accCursor 0 else
    if spillInput d d then .inputPtr d d else .unknown
  | .inputPtr l h =>
    if spillInput (l + d) (h + d) then .inputPtr (l + d) (h + d) else .unknown
  | .stackPtr bl bh l h => if bl ≤ l + d && h + d < bh then .stackPtr bl bh (l + d) (h + d) else .unknown
  | .regionPtr bl bh l h => if bl ≤ l + d && h + d < bh then .regionPtr bl bh (l + d) (h + d) else .unknown
  | .purePtrBox n => if 0 ≤ d && d < n then .purePtrBox (n - d.toNat) else .unknown
  | .callerBox clean n ba => if 0 ≤ d && d < n then .callerBox clean (n - d.toNat) ba else .unknown
  | .rodataPtr => .rodataPtr | _ => .unknown
def spillBin (op : BinOp) (a b : SpillVal) : SpillVal :=
  let ((l, h), (x, y)) := (spillRange b, spillRange a)
  let bounded (l h : Int) (m : UInt64 := 0) (v : UInt64 := 0) : SpillVal :=
    if 0 ≤ l && l ≤ h && h < 18446744073709551616 then
      if m == 0 then .range l h else .bits l h m v else .unknown
  let shift (p : SpillVal) (l h : Int) := match p.shift l, p.shift h with
    | .accOffset k x _, .accOffset _ _ y => SpillVal.accOffset k x y
    | a, b => match spillAddr a, spillAddr b with
      | .inputPtr x _, .inputPtr _ y => SpillVal.inputPtr x y
      | .stackPtr bl bh x _, .stackPtr _ _ _ y => .stackPtr bl bh x y
      | .regionPtr bl bh x _, .regionPtr _ _ _ y => .regionPtr bl bh x y
      | _, _ => .unknown
  match a, b with
  | .const x, .const y => (op.evalConst x y).map SpillVal.const |>.getD .unknown
  | _, .const c =>
    if op == .add64 then
      match a with
      | .range .. | .bits .. | .numAccs .. | .numAccsSub .. | .header .. =>
        bounded (x + l) (y + h)
      | _ => a.shift c.toInt64.toInt
    else if op == .sub64 then
      match a with
      | .numAccs .. => .numAccsSub c.toNat (if h ≤ x then x - h else 0)
          (if h ≤ x then y - l else 18446744073709551615)
      | .numAccsSub k .. => if h ≤ x then .numAccsSub (k + c.toNat) (x - h) (y - l) else .unknown
      | .range .. | .bits .. | .header .. => bounded (x - h) (y - l)
      | _ => a.shift (-c.toInt64.toInt)
    else if op == .mul64 then bounded (x * l) (y * h)
    else if op == .lsh64 && l < 64 then
      bounded (x * 2^l.toNat) (y * 2^l.toNat) ((2^l.toNat - 1 : Nat).toUInt64)
    else if op == .rsh64 && l < 64 then bounded (x / 2^l.toNat) (y / 2^l.toNat)
    else if op == .or64 then match a with
      | .bits _ _ m v => .bits 0 18446744073709551615 m (v ||| c)
      | _ => .unknown
    else if op == .and64 then match a with
      | .bits _ _ m v => if m &&& c == c then .const (v &&& c) else bounded 0 (min y h)
      | _ => bounded 0 (min y h)
    else .unknown
  | .inputPtr .., _ | .stackPtr .., _ | .regionPtr .., _ | .accCursor .., _ | .accOffset .., _ =>
    if op == .add64 then shift a l h else if op == .sub64 then shift a (-h) (-l) else .unknown
  | _, _ =>
    if op == .add64 then bounded (x + l) (y + h)
    else if op == .mul64 then bounded (x * l) (y * h) else .unknown
def spillCmp (op : CmpOp) (a b : SpillVal) : Option Bool :=
  let ((x, y), (l, h)) := (spillRange a, spillRange b)
  if x == y && l == h then some (op.evalU64 x.toNat.toUInt64 l.toNat.toUInt64) else
  match op with
  | .eq | .ne => if y < l || h < x then some (op == .ne) else none
  | .ult => if y < l then some true else if h ≤ x then some false else none
  | .ule => if y ≤ l then some true else if h < x then some false else none
  | .ugt => if h < x then some true else if y ≤ l then some false else none
  | .uge => if h ≤ x then some true else if y < l then some false else none | _ => none
private structure SpillState where
  regs : Std.HashMap VReg SpillVal := {}
  mem : Std.HashMap Int SpillVal := {}
  reachable : Bool := true
  layoutClean : Bool := true
  cpiTouched : Array Nat := #[] -- Prior writable CPI exposure, also invalidating the original stride.
  minAccounts : Nat := 0
  spans : Std.HashMap Nat Nat := {}
  top : Int := regionTop   -- the end of the free region, `regionTop` minus the cell's value
  floor : Int := regionTop -- the end of the deepest frame; nothing is allocated below it
  deriving Inhabited
private def SpillState.get (s : SpillState) (r : VReg) : SpillVal := s.regs.getD r .unknown
private def SpillState.put (s : SpillState) (r : VReg) (v : SpillVal) : SpillState :=
  let v := match v with | .range l h => if l == h && 0 ≤ l then .const l.toNat.toUInt64 else v | _ => v
  let regs := if v == .unknown then s.regs.erase r else s.regs.insert r v
  { s with regs }
private def SpillState.pruneRegs (s : SpillState) (live : Std.HashMap VReg Bool) : SpillState :=
  let regs := s.regs.fold (fun acc r v =>
    if live.contains r || (match v with | .header _ false _ _ => true | _ => false) then
      acc.insert r v
    else acc) ({} : Std.HashMap VReg SpillVal)
  { s with regs }
private def spillRefine (s : SpillState) (r : VReg) (op : CmpOp) (v : SpillVal) := Id.run do
  match spillAddr (s.get r) with | .inputPtr .. | .stackPtr .. | .regionPtr .. => return s | _ => pure ()
  let ((l, h), (x, y)) := (spillRange v, spillRange (s.get r))
  let lo := if op == .eq || op == .uge then max x l else
    if op == .ugt then max x (l + 1) else if op == .ne && l == h && x == l then x + 1 else x
  let hi := if op == .eq || op == .ule then min y h else
    if op == .ult then min y (h - 1) else if op == .ne && l == h && y == h then y - 1 else y
  if hi < lo then return { s with reachable := false }
  if let .numAccs .. := s.get r then
    return { (s.put r (.numAccs lo.toNat hi.toNat)) with minAccounts := max s.minAccounts lo.toNat }
  if let .numAccsSub k .. := s.get r then
    -- The word is at least `minAccounts - k` (`spillNumAccsSub_atLeast`). Without this, states with more accounts than
    -- a check of the word allows go on, and a loop after the check loses the word's upper bound (lean-svm#221).
    let lo := if k ≤ s.minAccounts then max lo (s.minAccounts - k : Nat) else lo
    if hi < lo then return { s with reachable := false }
    let n := if k ≤ s.minAccounts then k + lo.toNat else 0
    return { (s.put r (.numAccsSub k lo hi)) with minAccounts := max s.minAccounts n }
  if let .header k len .. := s.get r then
    let pad := if !s.cpiTouched.contains k then 10343 else 95
    let n := if len then ((lo.toNat + pad) / 8) * 8 else 10336
    let spans := if (!len && lo == 255 && hi == 255) || (len && (k == 0 || s.spans.getD k 0 > 0)) then
      s.spans.insert k (max n (s.spans.getD k 0)) else s.spans
    return { (s.put r (.header k len lo hi)) with spans }
  if op == .eq || op == .ult || op == .ule || op == .uge || op == .ugt || op == .ne then
    -- As `spillRefineVal`: between the input's start and near the top of the address space.
    return s.put r (if 0x400000000 ≤ lo && 2 ^ 63 ≤ hi && hi < 2 ^ 64 - 1 then
      .inputPtr (lo - 0x400000000) (hi - 0x400000000) else .range lo hi)
  return s
private def spillMerge [BEq κ] [Hashable κ] [BEq α] (a b : Std.HashMap κ α) (d : α)
    (join : α → α → α) : Std.HashMap κ α × Bool := Id.run do
  let mut out := a
  let mut changed := false
  for (k, v) in a do
    let w := join v (b.getD k d)
    if w != v then
      out := if w == d then out.erase k else out.insert k w
      changed := true
  return (out, changed)
private def spillJoin (a b : SpillState) (widen : Bool := false) : SpillState × Bool :=
  let (regs, rc) := spillMerge a.regs b.regs .unknown (fun x y => x.join y widen)
  let (mem, mc) := spillMerge a.mem b.mem .unknown (fun x y => x.join y widen)
  let (spans, sc) := spillMerge a.spans b.spans 0 min
  let s := { a with regs := regs, mem := mem, spans := spans,
                    minAccounts := min a.minAccounts b.minAccounts
                    layoutClean := a.layoutClean && b.layoutClean,
                    cpiTouched := a.cpiTouched ++ b.cpiTouched.filter (fun k => !a.cpiTouched.contains k) }
  (s, rc || mc || sc || (s.layoutClean, s.cpiTouched, s.minAccounts) !=
    (a.layoutClean, a.cpiTouched, a.minAccounts))
def spillWritable (p : SpillVal) (n : Nat) : Bool :=
  match spillAddr p with
  | .inputPtr l h => spillInput l (h + n)
  | .stackPtr bl bh l h | .regionPtr bl bh l h => bl ≤ l && l ≤ h && h + n ≤ bh
  | .purePtrBox k => n ≤ k
  | .noFrame f r => inputFloor ≤ f && n ≤ r
  | _ => n == 0
private def spillRead (s : SpillState) (p : SpillVal) (n : Nat) : SpillVal :=
  match p with
  | .accCursor k => if n == 1 then .header k false 0 255 else .unknown
  | .accLength k => if n == 8 && s.layoutClean && k < s.minAccounts &&
      (k == 0 || s.spans.getD k 0 > 0) then .header k true 0 10485760 else .unknown
  | .inputPtr 0 0 => if n == 8 && s.layoutClean then .numAccs s.minAccounts 255
    else if n < 8 then .range 0 (2^(8*n) - 1) else .unknown
  | .stackPtr _ _ l h | .regionPtr _ _ l h =>
    if l == h && n == 8 && spillWritable p n then s.mem.getD l .unknown else .unknown
  | _ => if n < 8 then .range 0 (2^(8*n) - 1) else .unknown
private def spillWrite (s : SpillState) (p : SpillVal) (n : Nat) (v : SpillVal) : SpillState := Id.run do
  let clean := match p with
    | .stackPtr .. | .regionPtr .. => true
    | .accOffset ks l h => 88 ≤ l && ks.all (fun k => h + n ≤ s.spans.getD k 0)
    | _ => n == 0
  let layout := clean || (match p with
    | .accOffset ks l h => (ks.all fun k => s.spans.getD k 0 > 0) && 72 ≤ l && h + n ≤ 80
    | _ => false)
  let mut mem := if let .purePtrBox _ := p then ({} : Std.HashMap Int SpillVal) else s.mem
  let bounds : Option (Int × Int) := match p with
    | .stackPtr _ _ l h | .regionPtr _ _ l h => some (l, h) | _ => none
  if let some (l, h) := bounds then
    for (k, _) in s.mem do
      if k < h + n && l < k + 8 then mem := mem.erase k
    if l == h && n == 8 then
      mem := if v == .unknown then mem.erase l else mem.insert l v
  return { s with mem := mem, layoutClean := s.layoutClean && layout }
private def spillEval (s : SpillState) (op : BinOp) (a b : SpillVal) : SpillVal :=
  let valid (k : Nat) := s.layoutClean && k < s.minAccounts
  match a, b with
  | .header k true l h, .const c =>
    if op == .add64 && c.toNat ≤ 10343 && valid k then
      .stride k c.toNat false (l + c.toNat) (h + c.toNat) else spillBin op a b
  | .stride k pad false l h, .const c =>
    if op == .add64 && pad + c.toNat ≤ 10343 then
      .stride k (pad + c.toNat) false (l + c.toNat) (h + c.toNat)
    else if op == .and64 && c == 0xfffffffffffffff8 && pad == 10343 then
      .stride k pad true (max 0 (l - 7)) h
    else spillBin op (spillScalar a) b
  | .accCursor k, .stride j 10343 true .. =>
    if op == .add64 && k == j && valid k then
      if !s.cpiTouched.contains k then .accCursor (k + 1) else .inputPtr 8 (256 * 10500000)
    else .unknown
  | .accCursor k, .const 8 =>
    if op == .add64 && valid k && !s.cpiTouched.contains k &&
        s.regs.fold (fun acc _ v => acc || match v with
          | .header j false _ h => j == k && h < 255 | _ => false) false then .accCursor (k + 1)
    else spillBin op a b
  | _, _ => spillBin op (spillScalar a) (spillScalar b)
private def spillCanonical (s : SpillState) (args : Array SpillVal) : Bool := Id.run do
  let a (i : Nat) := args[i]?.getD .unknown
  let count := (spillRange (a 2)).2.toNat
  if count > 255 || spillCapacity (a 0) < 40 || spillCapacity (a 1) < 56 * count then return false
  return (List.range count).all fun i =>
    let info := (a 1).shift (i * 56)
    match spillRead s (info.shift 8) 8 with
    | .accOffset ks 72 72 => ks.size == 1 && ks.all fun k =>
      k < s.minAccounts && (k == 0 || s.spans.getD k 0 > 0) &&
      spillRead s info 8 == .accOffset #[k] 8 8 &&
      spillRead s (info.shift 32) 8 == .accOffset #[k] 40 40 &&
      spillRead s (info.shift 24) 8 == .accOffset #[k] 88 88 &&
      (match spillRead s (info.shift 16) 8 with
        | .header j true .. => j == k | _ => false)
    | _ => false
private def spillBox (f : Func) (sp off : Int) : SpillVal :=
  if -(f.stackAllocBytes : Int) ≤ off && off < 0 && f.stackAllocBytes ≤ 4096 then
    .stackPtr (sp + off) sp (sp + off) (sp + off) else .unknown
private def spillSysWrites (s : SpillState) (sym : String) (args : Array SpillVal) : Option (Array (SpillVal × Nat)) :=
  let a (i : Nat) := args[i]?.getD .unknown
  let fixed (i n : Nat) := some #[(a i, n)]
  if sym == "sol_memcpy_" || sym == "sol_memmove_" || sym == "sol_memset_" then
    match a 2 with
    | .const n => fixed 0 n.toNat | .range _ h | .bits _ h .. => fixed 0 h.toNat
    | _ => none
  else if sym == "sol_memcmp_" then fixed 3 4
  else if sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" then fixed 2 32
  else if sym == "sol_secp256k1_recover" then fixed 3 64
  else if sym == "sol_get_clock_sysvar" then fixed 0 40 else if sym == "sol_get_rent_sysvar" then fixed 0 24
  else if sym == "sol_create_program_address" then fixed 3 32
  else if sym == "sol_try_find_program_address" then some #[(a 3, 32), (a 4, 1)]
  else if sym == "sol_get_return_data" then
    match a 1 with
    | .const n => some (if n == 0 then #[] else #[(a 0, n.toNat), (a 2, 32)])
    | .range _ h | .bits _ h .. => some (if h == 0 then #[] else #[(a 0, h.toNat), (a 2, 32)])
    | _ => none
  else if sym == "sol_invoke_signed_c" then do
    let count ← match a 2 with
      | .const n => some n.toNat | .range _ h => if h ≤ 255 then some h.toNat else none | _ => none
    if count > 255 then none
    if let .const n := spillRead s ((a 0).shift 16) 8 then
      let metas := spillRead s ((a 0).shift 8) 8
      if n.toNat ≤ 255 && (List.range n.toNat).all (fun i =>
        match spillRead s (metas.shift (i * 16 + 8)) 8 with
        | .const flags => flags &&& 255 == 0
        | _ => false) then return #[]
    let mut writes := #[]
    for i in [:count] do
      let info := (a 1).shift (i * 56)
      writes := writes ++ #[(info.shift 16, 8),
        (spillRead s (info.shift 8) 8, 16), (spillRead s (info.shift 32) 8, 32),
        (spillRead s (info.shift 24) 8, 10485760)]
    return writes
  else if sym == "sol_log_" || sym == "sol_log_64_" || sym == "sol_log_compute_units_" ||
      sym == "sol_set_return_data" then some #[]
  else none
private def spillEdges : Term → Array (BlockId × Array VReg)
  | .br _ t a e c | .brCmp _ _ _ t a e c | .brCmpImm _ _ _ t a e c => #[(t, a), (e, c)]
  | .jmp t a => #[(t, a)] | _ => #[]
private abbrev SpillMemo := Std.HashMap
  (Nat × String × Int × Array (VReg × SpillVal) × Array (Int × SpillVal) ×
    (Bool × Array Nat × Int) × Nat × Array (Nat × Nat)) (Array (SpillState × SpillVal × SpillVal))
private structure FuncCache where
  blocks : Std.HashMap BlockId Block
  first : Block
  sizes : Array VReg
  counts : Array (VReg × VReg)
  scc : Std.HashMap BlockId Nat
  sccCounters : Array (Array VReg)
  sccParams : Array (Array VReg) -- All block parameters of a loop: path partitioning by cursor and count.
  rpo : Std.HashMap BlockId Nat
  rpoSize : Nat
  liveIn : Std.HashMap BlockId (Std.HashMap VReg Bool)
  deriving Inhabited
private structure SpillCache where
  memo : SpillMemo := {}
  funcs : Std.HashMap String FuncCache := {}
  helpers : Std.HashMap String Func := {}
  wide : Std.HashMap String Unit := {}  -- callees that did something to the entries as a whole
/-- Whether these statements can write outside the frame, themselves or through a helper. Out of fuel counts.
    Only chooses the loops that get finer partition keys: a wrong answer costs time or a refusal, never accepts more. -/
private def spillMayWrite (helpers : Std.HashMap String Func) : Nat → Array Stmt → Bool
  | 0, _ => true
  | fuel + 1, stmts => stmts.any fun
    | .store .. | .storeImm .. | .syscall .. => true
    | .call _ label _ | .callTagWord _ _ label _ => match helpers.get? label with
      | some callee => callee.blocks.any fun b => spillMayWrite helpers fuel b.stmts
      | none => true
    | _ => false
private def buildFuncCache (helpers : Std.HashMap String Func) (f : Func) : Except String FuncCache := do
  unless f.stackAllocBytes ≤ 4096 && f.params.size ≤ 7 do throw "invalid function frame or arity"
  let blocks := f.blocks.foldr (fun b m => m.insert b.id b) ({} : Std.HashMap BlockId Block)
  let mut constants : Std.HashMap VReg UInt64 := {}
  let mut loadB8Defs : Std.HashMap VReg Bool := {}
  let mut defBase : Std.HashMap VReg VReg := {}
  let mut steps : Std.HashMap VReg (Array VReg) := {}
  let mut revAdj : Std.HashMap BlockId (Array BlockId) := {}
  for b in f.blocks do
    for t in b.term.succs do
      let _ ← spillRequire (blocks.get? t) "missing block"
      revAdj := revAdj.insert t ((revAdj.getD t #[]).push b.id)
    for st in b.stmts do
      for d in st.defRegs do
        if !defBase.contains d then
          defBase := defBase.insert d (match st with | .load _ _ p _ => p | _ => d)
      match st with
      | .constImm r v => constants := constants.insert r v
      | .load .b8 d .. => loadB8Defs := loadB8Defs.insert d true
      | .binOp op d a c => if op == .add64 || op == .sub64 then steps := steps.insert d #[a, c]
      | .binImm op d a _ => if op == .add64 || op == .sub64 then steps := steps.insert d #[a]
      | _ => pure ()
  let mut sizes : Array VReg := #[]
  for b in f.blocks do
    for st in b.stmts do
      if let .cmp .ule _ r c := st then
        if constants.get? c == some 8 || (constants.get? c == some 16 && loadB8Defs.contains r) then
          sizes := sizes.push r
  let counts := sizes.map fun r => (r, defBase.getD r r)
  let mut order : Array BlockId := #[]
  let mut vis : Std.HashMap BlockId Bool := {}
  for b in f.blocks do
    if !vis.contains b.id then
      let mut stk : Array (BlockId × Bool) := #[(b.id, false)]
      while !stk.isEmpty do
        let (u, expanded) := stk.back!
        stk := stk.pop
        if expanded then
          order := order.push u
        else if !vis.contains u then
          vis := vis.insert u true
          stk := stk.push (u, true)
          if let some nb := blocks.get? u then
            for t in nb.term.succs do
              if !vis.contains t then stk := stk.push (t, false)
  let mut scc : Std.HashMap BlockId Nat := {}
  let mut nextScc : Nat := 0
  for i in [:order.size] do
    let root := order[order.size - 1 - i]!
    if !scc.contains root then
      let cid := nextScc
      nextScc := nextScc + 1
      let mut stk : Array BlockId := #[root]
      scc := scc.insert root cid
      while !stk.isEmpty do
        let u := stk.back!
        stk := stk.pop
        for p in revAdj.getD u #[] do
          if !scc.contains p then
            scc := scc.insert p cid
            stk := stk.push p
  let counters := f.blocks.foldl (fun m b => (spillEdges b.term).foldl (fun m (t, args) =>
    let ps := (blocks.get? t).map (·.params) |>.getD #[]
    (ps.zip args).foldl (fun m (r, a) =>
      if (steps.getD a #[]).contains r then m.insert r true else m) m) m) ({} : Std.HashMap VReg Bool)
  let mut sccCounters : Array (Array VReg) := Array.replicate nextScc #[]
  for h in f.blocks do
    let cid := scc.getD h.id 0
    let cs := h.params.filter counters.contains
    if !cs.isEmpty then
      sccCounters := sccCounters.modify cid (· ++ cs)
  let mut sccSize : Array Nat := Array.replicate nextScc 0
  for b in f.blocks do sccSize := sccSize.modify (scc.getD b.id 0) (· + 1)
  -- Only loops that can write need their turns apart; a loop that only reads is merged as before.
  let mut sccWrites : Array Bool := Array.replicate nextScc false
  for b in f.blocks do
    if spillMayWrite helpers 16 b.stmts then
      sccWrites := sccWrites.set! (scc.getD b.id 0) true
  let mut sccParams : Array (Array VReg) := Array.replicate nextScc #[]
  for b in f.blocks do
    let cid := scc.getD b.id 0
    if sccSize[cid]?.getD 0 > 1 && sccWrites[cid]?.getD false then sccParams := sccParams.modify cid (· ++ b.params)
  let first ← spillRequire (blocks.get? 0) "missing entry block"
  let mut rpo : Std.HashMap BlockId Nat := {}
  let mut post : Array BlockId := #[]
  let mut dfsVis : Std.HashMap BlockId Bool := {}
  let mut dfsStk : Array (BlockId × Bool) := #[(0, false)]
  while !dfsStk.isEmpty do
    let (nid, expanded) := dfsStk.back!
    dfsStk := dfsStk.pop
    if expanded then
      post := post.push nid
    else if !dfsVis.contains nid then
      dfsVis := dfsVis.insert nid true
      dfsStk := dfsStk.push (nid, true)
      if let some nb := blocks.get? nid then
        for t in nb.term.succs do
          if !dfsVis.contains t then dfsStk := dfsStk.push (t, false)
  for i in [:post.size] do
    rpo := rpo.insert post[post.size - 1 - i]! i
  let mut liveIn : Std.HashMap BlockId (Std.HashMap VReg Bool) := {}
  let mut blockDef : Std.HashMap BlockId (Std.HashMap VReg Bool) := {}
  for bid in post do
    if let some b := blocks.get? bid then
      let mut u : Std.HashMap VReg Bool := {}
      let mut defs : Std.HashMap VReg Bool := {}
      for r in b.term.usedRegs do u := u.insert r true
      for (r, p) in counts do
        u := u.insert r true
        u := u.insert p true
      for idx in [:b.stmts.size] do
        let st := b.stmts[b.stmts.size - 1 - idx]!
        for d in st.defRegs do
          u := u.erase d
          defs := defs.insert d true
        for r in st.usedRegs do u := u.insert r true
      for r in sizes do u := u.insert r true
      for r in sccCounters[scc.getD bid 0]?.getD #[] do u := u.insert r true
      for r in b.params do u := u.insert r true
      liveIn := liveIn.insert bid u
      blockDef := blockDef.insert bid defs
  let mut livenessChanged := true
  while livenessChanged do
    livenessChanged := false
    for bid in post do
      if let some b := blocks.get? bid then
        let mut cur := liveIn.getD bid {}
        let defs := blockDef.getD bid {}
        let mut grew := false
        for t in b.term.succs do
          let tParams := (blocks.get? t).map (·.params) |>.getD #[]
          for (r, _) in liveIn.getD t {} do
            if !tParams.contains r && !defs.contains r && !cur.contains r then
              cur := cur.insert r true
              grew := true
        if grew then
          liveIn := liveIn.insert bid cur
          livenessChanged := true
  return { blocks, first, sizes, counts, scc, sccCounters, sccParams, rpo, rpoSize := post.size, liveIn }
/-- A marker put among the entries a callee is given. No program builds this header. -/
private def spillMark : SpillVal := .header 1000000 true 0 1
private def spillPointer : SpillVal → Bool
  | .stackPtr .. | .regionPtr .. | .purePtrBox _ | .callerBox .. => true
  | _ => false
/-- Which of the caller's stack entries a callee can reach through its pointer arguments. `none` unless every
    such argument is a bounded stack pointer and no reachable word holds another pointer. Sound only for a callee
    whose frame is at most 4096 bytes: a larger one could reach down into the caller's frame. -/
private def spillReach (mem : Std.HashMap Int SpillVal) (args : Array SpillVal) : Option (Int → Bool) :=
  if args.any (fun a => match a with | .purePtrBox _ | .callerBox .. => true | _ => false) then none else
  let boxes := args.filterMap fun a => match a with
    | .stackPtr lo hi _ _ | .regionPtr lo hi _ _ => some (lo, hi) | _ => none
  let near (k : Int) := boxes.any fun (lo, hi) => lo < k + 8 && k < hi
  if mem.fold (fun bad k v => bad || (near k && spillPointer v)) false then none else some near
private def spillFunc (prog : Program) : Nat → Func → Int → SpillState →
    StateT SpillCache (Except String) (Array (SpillState × SpillVal × SpillVal))
  | 0, _, _, _ => throw "analysis call-depth exhausted"
  | fuel + 1, f, sp, initial => do
    let ck := (fuel, f.labelPrefix, sp, initial.regs.toArray.qsort (·.1 < ·.1),
      initial.mem.toArray.qsort (·.1 < ·.1),
      (initial.layoutClean, initial.cpiTouched, initial.top), initial.minAccounts,
      initial.spans.toArray.qsort (·.1 < ·.1))
    if let some out := (← get).memo.get? ck then return out
    let fc ← match (← get).funcs.get? f.labelPrefix with
      | some fc => pure fc
      | none =>
        let fc ← buildFuncCache (← get).helpers f
        modify fun st => { st with funcs := st.funcs.insert f.labelPrefix fc }
        pure fc
    let blocks := fc.blocks
    let sizes := fc.sizes
    let counts := fc.counts
    let first := fc.first
    let helpers := (← get).helpers
    let key (b : Block) (s : SpillState) := (b.id, #[(f.nextVReg, s.minAccounts.toUInt64),
      (f.nextVReg, (regionTop - s.top).toNat.toUInt64)] ++
      (sizes.filterMap fun r => match s.get r with | .const n => some (r, n) | _ => none) ++
      (b.params.filterMap fun r => match s.get r with
        | .accCursor k => some (r, (k + 256).toUInt64)
        | .numAccsSub k .. => some (r, (k + 512).toUInt64) | _ => none) ++
      (b.params.filterMap fun r =>
        match s.get r with | .const n => if n ≤ 1 then some (r, n) else none | _ => none) ++
      ((fc.sccCounters[fc.scc.getD b.id 0]?.getD #[]).filterMap fun r => match s.get r with
        | .const n => if n.toNat ≤ 65536 then some (r, n) else none
        | _ => none) ++
      -- Cursor and count of every loop parameter, tagged past `nextVReg`: this only splits the keys above.
      (fc.sccParams[fc.scc.getD b.id 0]?.getD #[]).filterMap fun r => match s.get r with
        | .accCursor k => some (r + f.nextVReg + 1, (k + 256).toUInt64)
        | .numAccsSub k .. => some (r + f.nextVReg + 1, (k + 512).toUInt64)
        | _ => none)
    let k0 := key first initial
    let mut states := ({} : Std.HashMap (BlockId × Array (VReg × UInt64)) SpillState)
      |>.insert k0 initial
    let numBuckets := max fc.rpoSize 1
    let ord0 := min (fc.rpo.getD first.id 0) (numBuckets - 1)
    let mut buckets : Array (Array (BlockId × Array (VReg × UInt64))) :=
      (Array.replicate numBuckets #[]).set! ord0 #[k0]
    let mut pendingCount : Nat := 1
    let mut minOrd : Nat := ord0
    let mut queued := states.map fun _ _ => true
    let mut results : Array (SpillState × SpillVal × SpillVal) := #[]
    let mut visited := 0
    while pendingCount > 0 do
      if visited > 65538 * (f.blocks.size + 1) then throw "analysis partition budget exhausted"
      while minOrd < numBuckets && buckets[minOrd]!.isEmpty do
        minOrd := minOrd + 1
      let k := buckets[minOrd]!.back!
      buckets := buckets.modify minOrd Array.pop
      pendingCount := pendingCount - 1
      visited := visited + 1
      queued := queued.erase k
      let b ← spillRequire (blocks.get? k.1) "missing block"
      if let some start := states.get? k then
        let mut paths := #[start]
        for st in b.stmts do
          let mut next := #[]
          for path in paths do
            if !path.reachable then continue
            let mut s := path
            let get := s.get
            let mut value := SpillVal.unknown
            let mut write : Option (SpillVal × Nat × SpillVal) := none
            let mut calls := #[]
            let frame (off : Int16) := SpillVal.stackPtr (sp - f.stackAllocBytes) sp (sp + off.toInt) (sp + off.toInt)
            match st with
            | .constImm _ v => value := .const v | .constRodata .. => value := .rodataPtr
            | .mov _ r => value := get r
            | .cmp op _ l r =>
              value := (spillCmp op (get l) (get r)).map (fun b => .const (if b then 1 else 0))
                |>.getD (.range 0 1)
            | .binOp op _ a c => value := spillEval s op (get a) (get c)
            | .binImm op _ a im => value := spillEval s op (get a) (.const im.toInt64.toUInt64)
            | .stackAddr _ off => value := spillBox f sp off.toInt
            | .load sz _ r off => value := spillRead s ((get r).shift off.toInt) (rodataStride sz)
            | .loadStack sz _ off => value := spillRead s (frame off) (rodataStride sz)
            | .store sz r off v => write := some ((get r).shift off.toInt, rodataStride sz, get v)
            | .alloc _ size =>
              -- Nothing is given back, so the new buffer lies below every earlier one.
              let top := s.top - size.toInt
              unless 0 ≤ size.toInt && s.floor ≤ top do throw s!"allocation region exhausted: {formatStmt st}"
              value := .regionPtr top s.top top top
              s := { s with top := top }
            | .storeImm sz r off _ => write := some ((get r).shift off.toInt, rodataStride sz, .unknown)
            | .storeStack sz off v => write := some (frame off, rodataStride sz, get v)
            | .storeStackImm sz off _ => write := some (frame off, rodataStride sz, .unknown)
            | .syscall _ sym args =>
              let a := args.map get
              let clean := s.layoutClean && spillCanonical s a
              let mut restore := clean
              let layout := s.layoutClean
              let writes ← spillRequire (spillSysWrites s sym (args.map get)) s!"unsupported syscall {sym}"
              if sym == "sol_invoke_signed_c" && !writes.isEmpty then
                let ks := if clean then (List.range (spillRange (a[2]?.getD .unknown)).2.toNat).toArray else #[]
                let touched := if clean then ks.filterMap (fun (i : Nat) =>
                  match spillRead s ((a[1]?.getD SpillVal.unknown).shift ((i : Int) * 56 + 8)) 8 with
                  | .accOffset ks .. => ks[0]? | _ => none) else Array.range 256
                restore := clean && !touched.any s.cpiTouched.contains
                s := { s with layoutClean := false,
                              cpiTouched := s.cpiTouched ++ touched.filter (fun k => !s.cpiTouched.contains k) }
              for (p, n) in writes do
                unless spillWritable p n do throw s!"unsafe syscall {sym}: {repr p}, {n} bytes"
                s := spillWrite s p n .unknown
                if sym == "sol_memset_" then
                  if let .stackPtr .. := p then
                    if let (some (.const byte), some (.const count)) := (args[1]?.map get, args[2]?.map get) then
                      let word := byte.toUInt8.toUInt64 * 0x0101010101010101
                      for i in [:count.toNat / 8] do s := spillWrite s (p.shift (i * 8)) 8 (.const word)
              if sym == "sol_invoke_signed_c" && !writes.isEmpty then
                s := { s with layoutClean := layout && restore,
                              spans := s.spans.map (fun _ n => min n 10336),
                              regs := s.regs.map (fun _ v => spillScalar v),
                              mem := s.mem.map (fun _ v => spillScalar v) }
            | .call _ label args | .callTagWord _ _ label args =>
              let callee ← spillRequire (helpers.get? label) "unknown callee"
              unless args.size == callee.params.size do throw "call arity"
              let hasStackArg := args.any fun a => match get a with
                | .stackPtr .. | .regionPtr .. | .purePtrBox _ => true | _ => false
              let mut cs : SpillState :=
                { mem := if hasStackArg then s.mem else {}, layoutClean := s.layoutClean
                  minAccounts := s.minAccounts, spans := s.spans, cpiTouched := s.cpiTouched,
                  top := s.top, floor := s.floor }
              for i in [:callee.params.size] do
                cs := cs.put callee.params[i]! (args[i]?.map get |>.getD .unknown)
              let run (c : SpillState) : StateT SpillCache (Except String) (Array (SpillState × SpillVal × SpillVal)) :=
                fun cache => (spillFunc prog fuel callee (sp + 4096) c cache).mapError
                  (fun e => s!"{callee.name}: {e}")
              -- Give the callee only the entries it can reach, so that the others do not make each call differ.
              -- The mark comes back unchanged only if the callee did nothing to the entries as a whole.
              let reach := if hasStackArg && 32 ≤ s.mem.size && callee.stackAllocBytes ≤ 4096 &&
                  !(← getThe SpillCache).wide.contains label then
                spillReach s.mem (args.map get)
                else none
              let mark : Int := -4611686018427387904 - sp
              let outs ← match reach with
                | none => run cs
                | some near => do
                  let small ← run { cs with mem := (s.mem.filter fun k _ => near k).insert mark spillMark }
                  if small.all (fun (o, _) => o.mem.get? mark == some spillMark) then
                    let rest := s.mem.filter fun k _ => !near k
                    pure (small.map fun (o, rv) =>
                      ({ o with mem := (o.mem.erase mark).fold (fun m k v => m.insert k v) rest }, rv))
                  else
                    modify fun st => { st with wide := st.wide.insert label () }
                    run cs
              let live (v : SpillVal) := match v with
                | .stackPtr bl _ _ _ => if bl < sp then v else .unknown
                | .purePtrBox _ => .unknown
                | _ => v
              for (out, rv, word) in outs do
                let mem' :=
                  if hasStackArg then
                    out.mem.fold (fun acc k v =>
                      if k < sp || s.floor ≤ k then
                        let lv := live v
                        if lv == .unknown then acc else acc.insert k lv
                      else acc) ({} : Std.HashMap Int SpillVal)
                  else if out.cpiTouched.size != s.cpiTouched.size || !out.layoutClean then
                    s.mem.map fun _ v => spillScalar v
                  else s.mem
                let ns := { s with regs := s.regs.map (fun _ v => match v with
                                   | .header k true .. => if out.cpiTouched.contains k then spillScalar v else v
                                   | _ => v), mem := mem'
                                   layoutClean := out.layoutClean, top := out.top,
                                   minAccounts := out.minAccounts, spans := out.spans
                                   cpiTouched := out.cpiTouched }
                calls := calls.push <| match st with
                  | .callTagWord t w _ _ => (ns.put t (live rv)).put w (live word)
                  | _ => st.defRegs.foldl (fun ns d => ns.put d (live rv)) ns
            | _ => pure ()
            if let some (p, n, v) := write then
              unless spillWritable p n do throw s!"unsafe destination: {formatStmt st}, {repr p}"
              s := spillWrite s p n v
            for d in st.defRegs do s := s.put d value
            match st with
            | .call .. | .callTagWord .. => next := next ++ calls
            | _ => next := next.push s
          paths := next
        let mut branches := #[]
        for s in paths do
          let mut forks := #[s]
          if let .jmp _ args := b.term then
            for r in args do
              if s.get r != .range 0 1 then continue
              if let some (.cmp op _ a c) := b.stmts.find? (fun st => st.defRegs.contains r) then
                let relevant : Bool := match s.get a with
                  | .header .. | .numAccs .. | .numAccsSub .. => true
                  | _ => (op == .eq || op == .ne) && (spillRange (s.get c)).1 > 0
                if relevant then forks := forks.flatMap fun t =>
                  #[(spillRefine t a op (t.get c)).put r (.const 1),
                    (spillRefine t a op.invert (t.get c)).put r (.const 0)]
          branches := branches ++ forks
        for s in branches do
          if !s.reachable then continue
          let edges := spillEdges b.term
          let chosen : Option BlockId := match b.term with
            | .brCmp op l r t _ e _ => (spillCmp op (s.get l) (s.get r)).map (fun b => if b then t else e)
            | .brCmpImm op l im t _ e _ =>
              (spillCmp op (s.get l) (.const im.toInt64.toUInt64)).map (fun b => if b then t else e)
            | .br r t _ e _ => (spillCmp .ne (s.get r) (.const 0)).map (fun b => if b then t else e)
            | _ => none
          for (target, args) in edges do
            if chosen.isSome && chosen != some target then continue
            let dest ← spillRequire (blocks.get? target) "missing block"
            unless dest.params.size == args.size do throw "block arity"
            let mut ns := s
            let cond := match b.term with
              | .brCmp op l r t _ e _ => match s.get l with
                | .const x => some (op.flip, r, SpillVal.const x, t, e)
                | _ => some (op, l, s.get r, t, e)
              | .brCmpImm op l im t _ e _ => some (op, l, SpillVal.const im.toInt64.toUInt64, t, e)
              | _ => none
            if let some (op, l, v, t, e) := cond then if t != e then
                let op := if target == t then op else op.invert
                ns := spillRefine s l op v
                if v == .const 0 && (op == .eq || op == .ne) then
                  if let some (.cmp q _ a c) := b.stmts.toList.reverse.find? (fun st => st.defRegs.contains l) then
                    let q := if op == .eq then q.invert else q
                    match s.get a with
                    | .const x => ns := spillRefine s c q.flip (.const x)
                    | _ => ns := spillRefine s a q (s.get c)
            let forks := counts.foldl (fun paths (r, p) => paths.flatMap fun t =>
              let count := match t.get r, spillAddr (t.get p) with
                | .numAccsSub .., _ | _, .stackPtr .. | _, .regionPtr .. => true
                | _, .inputPtr _ h => 255 * 10500000 ≤ h | _, _ => false
              let (l, h) := spillRange (t.get r)
              if !count || l < 0 || (h != 8 && h != 16) || l == h then #[t] else
                (List.range (h.toNat + 1 - l.toNat)).toArray.map fun i =>
                  spillRefine t r .eq (.const (l.toNat + i).toUInt64)) #[ns]
            let destLive := fc.liveIn.getD dest.id {}
            let backEdge := target ≤ b.id && fc.scc.getD target 0 == fc.scc.getD b.id 1
            for state in forks do
              if !state.reachable then continue
              let mut fork := state
              let vals := args.map fork.get
              for i in [:args.size] do fork := fork.put dest.params[i]! vals[i]!
              fork := fork.pruneRegs destLive
              let k := key dest fork
              let (joined, diff) := (states.get? k).map (fun old =>
                spillJoin old fork backEdge) |>.getD (fork, true)
              states := states.insert k joined
              if diff && !queued.contains k then
                queued := queued.insert k true
                let ord := min (fc.rpo.getD k.1 0) (numBuckets - 1)
                buckets := buckets.modify ord (·.push k)
                pendingCount := pendingCount + 1
                if ord < minOrd then minOrd := ord
          -- The word travels with its tag: exits are kept apart by whether the tag is 0.
          let exit? : Option (SpillVal × SpillVal) := match b.term with
            | .ret r => some (s.get r, .unknown)
            | .retTagWord r w => some (s.get r, s.get w)
            | _ => none
          if let some (rv, word) := exit? then
            let retState := { s with regs := {} }
            let cls (v : SpillVal) := if v == .const 0 then 0 else if (spillRange v).1 > 0 then 1 else 2
            match results.findIdx? (fun p => cls p.2.1 == cls rv && p.1.top == retState.top) with
            | none => results := results.push (retState, rv, word)
            | some i =>
              results := results.set! i
                ((spillJoin results[i]!.1 retState).1, results[i]!.2.1.join rv, results[i]!.2.2.join word)
    modify (fun st => { st with memo := st.memo.insert ck results })
    return results
/-- The longest chain of calls from the entry: `n` rounds reach every chain, as `checkCallGraph` has refused
cycles. -/
private def longestCallChain (prog : Program) (helpers : Std.HashMap String Func) : Nat := Id.run do
  let mut level := #[prog.entry]
  let mut d := 0
  while d < prog.helpers.size && !level.isEmpty do
    let mut next : Std.HashMap String Func := {}
    for f in level do
      for b in f.blocks do
        for st in b.stmts do
          match st with
          | .call _ label _ | .callTagWord _ _ label _ =>
            if let some callee := helpers.get? label then next := next.insert label callee
          | _ => pure ()
    level := next.toArray.map (·.2)
    unless level.isEmpty do d := d + 1
  return d

def checkSpillSafety (prog : Program) : Option String := Id.run do
  if let some e := checkCallGraph prog then return some e
  let initial := prog.entry.params.foldl (fun s r => s.put r .unknown) ({} : SpillState)
  let initial := prog.entry.params[0]?.map (fun r => initial.put r (.inputPtr 0 0)) |>.getD initial
  let helpers := prog.helpers.foldl (fun m h => m.insert h.labelPrefix h) ({} : Std.HashMap String Func)
  -- The frame at depth `d` ends at `4096 * d`, so nothing below `4096 * depth` is free.
  let initial := { initial with floor := 4096 * (longestCallChain prog helpers : Int) }
  return match spillFunc prog 64 prog.entry 0 initial { helpers } with
  | .ok _ => none
  | .error e => some s!"TraceSpillSafe violation in '{prog.entry.name}': {e}"
def validateTraceSpillSafe (prog : Program) : Option String :=
  checkSpillSafety prog
end LeanSVM.Compiler
