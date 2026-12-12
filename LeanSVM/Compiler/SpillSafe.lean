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
      if let .call _ lbl _ := s then
        match labelToNode.get? lbl with
        | none => return some s!"TraceSpillSafe violation: call to unknown helper '{lbl}'"
        | some v =>
          adj := adj.modify u (·.push v)
          inDeg := inDeg.modify v (· + 1)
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
inductive SpillVal where
  | bot | unknown | const (v : UInt64) | inputPtr (lo hi : Int) | rodataPtr
  | purePtrBox (bytes : Nat) | range (lo hi : Int) | bits (lo hi : Int) (mask value : UInt64)
  | accOffset (ks : Array Nat) (lo hi : Int) | header (k : Nat) (length : Bool) (lo hi : Int)
  | accCursor (k : Nat) | accLength (k : Nat) | numAccs (lo hi : Nat) | numAccsSub (k : Nat) (lo hi : Int)
  | stride (k : Nat) (pad : Int) (aligned : Bool) (lo hi : Int)
  | stackPtr (boxLo boxHi lo hi : Int)
  deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited
def spillAddr : SpillVal → SpillVal
  | .accOffset ks l h => .inputPtr (8 + ks.foldl min 255 * 8 + l)
      (8 + ks.foldl max 0 * 10500000 + h)
  | .accCursor k => .inputPtr (8 + k * 8) (8 + k * 10500000)
  | .accLength k => .inputPtr (88 + k * 8) (88 + k * 10500000) | v => v
def spillRange : SpillVal → Int × Int
  | .const v => (v.toNat, v.toNat)
  | .range l h | .bits l h .. | .header _ _ l h | .numAccsSub _ l h => (l, h)
  | .stride _ _ _ l h | .numAccs l h => (l, h) | _ => (0, 18446744073709551615)
private def spillScalar (v : SpillVal) : SpillVal := match v with
  | .header _ true l h | .stride _ _ _ l h => .range l h | _ => v
def spillCapacity : SpillVal → Nat
  | .stackPtr _ bh _ h => (bh - h).toNat | .purePtrBox n => n | _ => 0
def SpillVal.join (a b : SpillVal) (widen : Bool := false) : SpillVal :=
  if a == .bot then b else if b == .bot || a == b then a else
  match a, b with
  | .accCursor k, .accCursor j => .accOffset #[k, j] 0 0
  | .accOffset ks l h, .accCursor j | .accCursor j, .accOffset ks l h =>
    .accOffset (if ks.contains j then ks else ks.push j) (min l 0) (max h 0)
  | .accOffset ks l h, .accOffset js x y =>
    .accOffset (ks ++ js.filter fun k => !ks.contains k) (min l x) (max h y)
  | .header k b l h, .header j c x y =>
    if k == j && b == c then .header k b (min l x) (max h y) else .range (min l x) (max h y)
  | _, _ => match spillAddr a, spillAddr b with
    | .numAccs l h, .numAccs x y => .numAccs (min l x) (max h y)
    | .inputPtr l h, .inputPtr x y =>
      if !widen || l == h then .inputPtr (min l x) (max h y)
      else if l ≤ x && y ≤ h then .inputPtr l h else .unknown
    | .stackPtr bl bh l h, .stackPtr cl ch x y =>
      if bl == cl && bh == ch then .stackPtr bl bh (min l x) (max h y)
      else .purePtrBox (min (spillCapacity a) (spillCapacity b))
    | .purePtrBox _, .stackPtr .. | .stackPtr .., .purePtrBox _ | .purePtrBox _, .purePtrBox _ =>
      .purePtrBox (min (spillCapacity a) (spillCapacity b))
    | .const _, .const _ | .range .., .const _ | .const _, .range .. | .range .., .range .. =>
      let ((x, y), (l, h)) := (spillRange a, spillRange b)
      .range (if widen && l < x then 0 else min x l)
        (if widen && h > y then 18446744073709551615 else max y h)
    | _, _ => .unknown
def spillInput (l h : Int) : Bool := 0x300000000 < 0x400000000 + l && 0x400000000 + h < 0xFFFFFFFF00000000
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
  | .purePtrBox n => if 0 ≤ d && d < n then .purePtrBox (n - d.toNat) else .unknown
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
  | .inputPtr .., _ | .stackPtr .., _ | .accCursor .., _ | .accOffset .., _ =>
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
  deriving Inhabited
private def SpillState.get (s : SpillState) (r : VReg) : SpillVal := s.regs.getD r .unknown
private def SpillState.put (s : SpillState) (r : VReg) (v : SpillVal) : SpillState :=
  let v := match v with | .range l h => if l == h && 0 ≤ l then .const l.toNat.toUInt64 else v | _ => v
  { s with regs := s.regs.insert r v }
private def spillRefine (s : SpillState) (r : VReg) (op : CmpOp) (v : SpillVal) := Id.run do
  match spillAddr (s.get r) with | .inputPtr .. | .stackPtr .. => return s | _ => pure ()
  let ((l, h), (x, y)) := (spillRange v, spillRange (s.get r))
  let lo := if op == .eq || op == .uge then max x l else
    if op == .ugt then max x (l + 1) else if op == .ne && l == h && x == l then x + 1 else x
  let hi := if op == .eq || op == .ule then min y h else
    if op == .ult then min y (h - 1) else if op == .ne && l == h && y == h then y - 1 else y
  if hi < lo then return { s with reachable := false }
  if let .numAccs .. := s.get r then
    return { (s.put r (.numAccs lo.toNat hi.toNat)) with minAccounts := max s.minAccounts lo.toNat }
  if let .numAccsSub k .. := s.get r then
    let n := if k ≤ s.minAccounts then k + lo.toNat else 0
    return { (s.put r (.numAccsSub k lo hi)) with minAccounts := max s.minAccounts n }
  if let .header k len .. := s.get r then
    let pad := if !s.cpiTouched.contains k then 10343 else 95
    let n := if len then ((lo.toNat + pad) / 8) * 8 else 10336
    let spans := if (!len && lo == 255 && hi == 255) || (len && (k == 0 || s.spans.getD k 0 > 0)) then
      s.spans.insert k (max n (s.spans.getD k 0)) else s.spans
    return { (s.put r (.header k len lo hi)) with spans }
  if op == .eq || op == .ult || op == .ule || op == .uge || op == .ugt || op == .ne then return s.put r (.range lo hi)
  return s
private def spillMerge [BEq κ] [Hashable κ] [BEq α] (a b : Std.HashMap κ α) (d : α)
    (join : α → α → α) : Std.HashMap κ α × Bool := Id.run do
  let mut out := a
  let mut changed := false
  for (k, v) in a do
    let w := join v (b.getD k d)
    if w != v then
      out := out.insert k w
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
  | .stackPtr bl bh l h => bl ≤ l && l ≤ h && h + n ≤ bh
  | .purePtrBox k => n ≤ k | _ => n == 0
private def spillRead (s : SpillState) (p : SpillVal) (n : Nat) : SpillVal :=
  match p with
  | .accCursor k => if n == 1 then .header k false 0 255 else .unknown
  | .accLength k => if n == 8 && s.layoutClean && k < s.minAccounts &&
      (k == 0 || s.spans.getD k 0 > 0) then .header k true 0 10485760 else .unknown
  | .inputPtr 0 0 => if n == 8 && s.layoutClean then .numAccs s.minAccounts 255
    else if n < 8 then .range 0 (2^(8*n) - 1) else .unknown
  | .stackPtr _ _ l h =>
    if l == h && n == 8 && spillWritable p n then s.mem.getD l .unknown else .unknown
  | _ => if n < 8 then .range 0 (2^(8*n) - 1) else .unknown
private def spillWrite (s : SpillState) (p : SpillVal) (n : Nat) (v : SpillVal) : SpillState := Id.run do
  let clean := match p with
    | .stackPtr .. => true
    | .accOffset ks l h => 88 ≤ l && ks.all (fun k => h + n ≤ s.spans.getD k 0)
    | _ => n == 0
  let layout := clean || (match p with
    | .accOffset ks l h => (ks.all fun k => s.spans.getD k 0 > 0) && 72 ≤ l && h + n ≤ 80
    | _ => false)
  let mut mem := if let .purePtrBox _ := p then s.mem.map (fun _ _ => .unknown) else s.mem
  if let .stackPtr _ _ l h := p then
    for (k, _) in s.mem do
      if k < h + n && l < k + 8 then mem := mem.insert k .unknown
    if l == h && n == 8 then mem := mem.insert l v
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
        s.regs.toArray.any (fun (_, v) => match v with
          | .header j false _ h => j == k && h < 255 | _ => false) then .accCursor (k + 1)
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
private def spillBox (f : Func) (s : SpillState) (sp off : Int) : SpillVal := Id.run do
  let mut hi : Int := 0
  for (_, v) in s.regs do
    if let .stackPtr bl bh _ _ := v then if sp + off < bl && bh ≤ sp then hi := min hi (bl - sp)
  return if -(f.stackAllocBytes : Int) ≤ off && off < hi && f.stackAllocBytes ≤ 4096 then
    .stackPtr (sp + off) (sp + hi) (sp + off) (sp + off) else .unknown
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
    (Bool × Array Nat) × Nat × Array (Nat × Nat)) (Array (SpillState × SpillVal))
private def spillFunc (prog : Program) : Nat → Func → Int → SpillState →
    StateT SpillMemo (Except String) (Array (SpillState × SpillVal))
  | 0, _, _, _ => throw "analysis call-depth exhausted"
  | fuel + 1, f, sp, initial => do
    let ck := (fuel, f.labelPrefix, sp, (initial.regs.toArray.filter fun p => p.2 != .unknown).qsort (·.1 < ·.1),
      (initial.mem.toArray.filter fun p => p.2 != .unknown).qsort (·.1 < ·.1),
      (initial.layoutClean, initial.cpiTouched), initial.minAccounts,
      initial.spans.toArray.qsort (·.1 < ·.1))
    if let some out := (← get).get? ck then return out
    unless f.stackAllocBytes ≤ 4096 && f.params.size ≤ 5 do throw "invalid function frame or arity"
    let stmts := f.blocks.flatMap (·.stmts)
    let constants := stmts.foldl (fun m st => match st with
      | .constImm r v => m.insert r v | _ => m) ({} : Std.HashMap VReg UInt64)
    let sizes := stmts.filterMap fun st => match st with
      | .cmp .ule _ r c => if constants.get? c == some 8 || (constants.get? c == some 16 &&
          stmts.any (fun st => match st with | .load .b8 d .. => d == r | _ => false)) then some r else none
      | _ => none
    let counts := sizes.map fun r => (r, (stmts.find? fun st => st.defReg? == some r).map
      (fun st => match st with | .load _ _ p _ => p | _ => r) |>.getD r)
    let blocks := f.blocks.foldr (fun b m => m.insert b.id b) ({} : Std.HashMap BlockId Block)
    let mut reach : Std.HashMap BlockId (Std.HashMap BlockId Bool) := {}
    for b in f.blocks do
      let mut todo := #[b.id]
      let mut seen := ({} : Std.HashMap BlockId Bool).insert b.id true
      let mut i := 0
      while i < todo.size do
        let node ← spillRequire (blocks.get? todo[i]!) "missing block"
        i := i + 1
        for t in node.term.succs do
          if !seen.contains t then
            seen := seen.insert t true
            todo := todo.push t
      reach := reach.insert b.id seen
    let loops : Std.HashMap BlockId (Array Block) := f.blocks.foldl (fun m b =>
      m.insert b.id (f.blocks.filter fun h =>
        (reach.getD b.id {}).contains h.id && (reach.getD h.id {}).contains b.id)) {}
    let steps := f.blocks.foldl (fun m b => b.stmts.foldl (fun m st => match st with
      | .binOp op d a c => if op == .add64 || op == .sub64 then m.insert d #[a, c] else m
      | .binImm op d a _ => if op == .add64 || op == .sub64 then m.insert d #[a] else m
      | _ => m) m) ({} : Std.HashMap VReg (Array VReg))
    let counters := f.blocks.foldl (fun m b => (spillEdges b.term).foldl (fun m (t, args) =>
      let ps := (blocks.get? t).map (·.params) |>.getD #[]
      (ps.zip args).foldl (fun m (r, a) =>
        if (steps.getD a #[]).contains r then m.insert r true else m) m) m) ({} : Std.HashMap VReg Bool)
    let key (b : Block) (s : SpillState) := (b.id, #[(f.nextVReg, s.minAccounts.toUInt64)] ++
      (sizes.filterMap fun r => match s.get r with | .const n => some (r, n) | _ => none) ++
      (b.params.filterMap fun r => match s.get r with
        | .accCursor k => some (r, (k + 256).toUInt64)
        | .numAccsSub k .. => some (r, (k + 512).toUInt64) | _ => none) ++
      (b.params.filterMap fun r =>
      match s.get r with | .const n => if n ≤ 1 then some (r, n) else none | _ => none) ++
      (loops.getD b.id #[]).flatMap fun h =>
      h.params.filterMap fun r => if !counters.contains r then none else match s.get r with
        | .const n => if n.toNat ≤ 65536 then some (r, n) else none
        | _ => none)
    let first ← spillRequire (blocks.get? 0) "missing entry block"
    let mut states := ({} : Std.HashMap (BlockId × Array (VReg × UInt64)) SpillState)
      |>.insert (key first initial) initial
    let mut pending := #[key first initial]
    let mut queued := states.map fun _ _ => true
    let mut results : Array (SpillState × SpillVal) := #[]
    let mut head := 0
    while head < pending.size do
      if head > 65538 * (f.blocks.size + 1) then throw "analysis partition budget exhausted"
      let k := pending[head]!
      head := head + 1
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
            | .stackAddr _ off => value := spillBox f s sp off.toInt
            | .load sz _ r off => value := spillRead s ((get r).shift off.toInt) (rodataStride sz)
            | .loadStack sz _ off => value := spillRead s (frame off) (rodataStride sz)
            | .store sz r off v => write := some ((get r).shift off.toInt, rodataStride sz, get v)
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
            | .call _ label args =>
              let callee ← spillRequire (prog.helpers.find? (·.labelPrefix == label)) "unknown callee"
              unless args.size == callee.params.size do throw "call arity"
              let mut cs : SpillState :=
                { mem := s.mem, layoutClean := s.layoutClean
                  minAccounts := s.minAccounts, spans := s.spans, cpiTouched := s.cpiTouched }
              for i in [:callee.params.size] do
                cs := cs.put callee.params[i]! (args[i]?.map get |>.getD .unknown)
              let outs ← fun memo => (spillFunc prog fuel callee (sp + 4096) cs memo).mapError
                (fun e => s!"{callee.name}: {e}")
              let live (v : SpillVal) := match v with
                | .stackPtr bl _ _ _ => if bl < sp then v else .unknown
                | .purePtrBox _ => .unknown
                | _ => v
              for (out, rv) in outs do
                let ns := { s with regs := s.regs.map (fun _ v => match v with
                                   | .header k true .. => if out.cpiTouched.contains k then spillScalar v else v
                                   | _ => v), mem := (out.mem.filter fun k _ => k < sp).map fun _ v => live v
                                   layoutClean := out.layoutClean,
                                   minAccounts := out.minAccounts, spans := out.spans
                                   cpiTouched := out.cpiTouched }
                calls := calls.push (st.defReg?.map (fun d => ns.put d (live rv)) |>.getD ns)
            | _ => pure ()
            if let some (p, n, v) := write then
              unless spillWritable p n do throw s!"unsafe destination: {formatStmt st}, {repr p}"
              s := spillWrite s p n v
            if let some d := st.defReg? then s := s.put d value
            match st with | .call .. => next := next ++ calls | _ => next := next.push s
          paths := next
        let mut branches := #[]
        for s in paths do
          let mut forks := #[s]
          if let .jmp _ args := b.term then
            for r in args do
              if s.get r != .range 0 1 then continue
              if let some (.cmp op _ a c) := b.stmts.find? (fun st => st.defReg? == some r) then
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
                  if let some (.cmp q _ a c) := b.stmts.toList.reverse.find? (fun st => st.defReg? == some l) then
                    let q := if op == .eq then q.invert else q
                    match s.get a with
                    | .const x => ns := spillRefine s c q.flip (.const x)
                    | _ => ns := spillRefine s a q (s.get c)
            let forks := counts.foldl (fun paths (r, p) => paths.flatMap fun t =>
              let count := match t.get r, spillAddr (t.get p) with
                | .numAccsSub .., _ | _, .stackPtr .. => true
                | _, .inputPtr _ h => 255 * 10500000 ≤ h | _, _ => false
              let (l, h) := spillRange (t.get r)
              if !count || l < 0 || (h != 8 && h != 16) || l == h then #[t] else
                (List.range (h.toNat + 1 - l.toNat)).toArray.map fun i =>
                  spillRefine t r .eq (.const (l.toNat + i).toUInt64)) #[ns]
            for state in forks do
              if !state.reachable then continue
              let mut fork := state
              let vals := args.map fork.get
              for i in [:args.size] do fork := fork.put dest.params[i]! vals[i]!
              let k := key dest fork
              let (joined, diff) := (states.get? k).map (fun old =>
                spillJoin old fork (target ≤ b.id && (reach.getD target {}).contains b.id)) |>.getD (fork, true)
              states := states.insert k joined
              if diff && !queued.contains k then
                queued := queued.insert k true
                pending := pending.push k
          if let .ret r := b.term then
            let rv := s.get r
            let cls (v : SpillVal) := if v == .const 0 then 0 else if (spillRange v).1 > 0 then 1 else 2
            match results.findIdx? (fun p => cls p.2 == cls rv) with
            | none => results := results.push (s, rv)
            | some i => results := results.set! i ((spillJoin results[i]!.1 s).1, results[i]!.2.join rv)
    modify (fun memo => memo.insert ck results)
    return results
def checkSpillSafety (prog : Program) : Option String := Id.run do
  if let some e := checkCallGraph prog then return some e
  let initial := prog.entry.params.foldl (fun s r => s.put r .unknown) ({} : SpillState)
  let initial := prog.entry.params[0]?.map (fun r => initial.put r (.inputPtr 0 0)) |>.getD initial
  return match spillFunc prog 64 prog.entry 0 initial {} with
  | .ok _ => none
  | .error e => some s!"TraceSpillSafe violation in '{prog.entry.name}': {e}"
def validateTraceSpillSafe (prog : Program) : Option String :=
  checkSpillSafety prog
end LeanSVM.Compiler
