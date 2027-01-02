/- LeanSVM.Compiler.SpillCertSynth (`#110` / `#169`): untrusted fixed-point witness synthesizer for
   `SpillProgCert`, checked by the kernel-proved sound `checkSpillProgFrame` / `checkSpillProg`. -/
import Std.Data.HashMap
import Std.Data.HashSet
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
    | .fixed i1 m1 nd1, .fixed i2 m2 nd2 =>
        if i1 == i2 then some (.fixed i1 (min m1 m2) (nd1 && nd2))
        else if nd1 && nd2 then some (.someAcc true)
        else if nd1 then some (.nonDupOr i2)
        else if nd2 then some (.nonDupOr i1)
        else none
    | .nonDupOr i1, .nonDupOr i2 => if i1 == i2 then some (.nonDupOr i1) else none
    | .fixed i1 _ false, .nonDupOr i2 | .nonDupOr i2, .fixed i1 _ false =>
        if i1 == i2 then some (.nonDupOr i2) else none
    | .fixed _ _ true, .nonDupOr i | .nonDupOr i, .fixed _ _ true
    | .nonDup, .nonDupOr i | .nonDupOr i, .nonDup
    | .someAcc true, .nonDupOr i | .nonDupOr i, .someAcc true => some (.nonDupOr i)
    | .someAcc nd1, .someAcc nd2 => some (.someAcc (nd1 && nd2))
    | .fixed _ _ true, .someAcc nd | .someAcc nd, .fixed _ _ true
    | .nonDup, .someAcc nd | .someAcc nd, .nonDup => some (.someAcc nd)
    | .inBounds, .someAcc _ | .someAcc _, .inBounds
    | .dup, .someAcc _ | .someAcc _, .dup => some (.someAcc false)
    | .ixSpan r1, .ixSpan r2 => some (.ixSpan (min r1 r2))
    | .atEnd, _ | _, .atEnd | .atEndIx _, _ | _, .atEndIx _
    | .fixed _ _ _, _ | _, .fixed _ _ _ | .someAcc _, _ | _, .someAcc _ | .nonDupOr _, _ | _, .nonDupOr _
    | .ixSpan _, _ | _, .ixSpan _
    | .progId, _ | _, .progId | .accRead _, _ | _, .accRead _ => none
    | .nonDup, .dup | .dup, .nonDup | .inBounds, .nonDup
    | .nonDup, .inBounds | .inBounds, .dup | .dup, .inBounds => some .inBounds
    | _, _ => some .any

private def accReadRem : SpillVal → Option Nat
  | .accWalk false kind => some kind.maxOff.toNat
  | .accWalkOff kind off =>
      if 0 ≤ off && off < kind.maxOff then some (kind.maxOff - off).toNat else none
  | v => match spillAddr v with
      | .inputPtr l h =>
          if 0 ≤ l && l ≤ h && 0x400000000 + h < 0xFFFFFFFFFFFFFFFF then
            some (min 1048576 (0xFFFFFFFFFFFFFFFF - (0x400000000 + h)).toNat)
          else none
      | _ => none

private def accReadJoin (a b : SpillVal) (widen : Bool := false) : SpillVal :=
  match accReadRem a, accReadRem b with
  | some r1, some r2 =>
      let r := min r1 r2
      if 0 < r && (!widen || r1 ≤ r2) then .accWalk false (.accRead r) else .unknown
  | _, _ => .unknown

/-- The join of two values that both stay out of the frames. -/
private def noFrameJoin (a b : SpillVal) (widen : Bool) : SpillVal :=
  match asNoFrame a, asNoFrame b with
  | some (f1, r1), some (f2, r2) =>
      if widen && r2 < r1 then .unknown else .noFrame (min f1 f2) (min r1 r2)
  | _, _ => .unknown
/-- The join of two upper bounds of a count. A bound that moves around a loop is given up. -/
private def countMaxJoin (h1 h2 : Nat) (widen : Bool) : Nat :=
  if widen && h1 < h2 then 18446744073709551615 else max h1 h2
/-- The join of two counts of the accounts. -/
private def countJoin (a b : SpillVal) (widen : Bool) : Option SpillVal :=
  match a, b with
  | .accCountGe m1 h1, .accCountGe m2 h2 => some (.accCountGe (min m1 m2) (countMaxJoin h1 h2 widen))
  | .accCountGe .., .accCount | .accCount, .accCountGe .. => some .accCount
  | .accRem i1 h1, .accRem i2 h2 => if i1 == i2 then some (.accRem i1 (countMaxJoin h1 h2 widen)) else none
  | _, _ => none
private def synthValJoinCore (a b : SpillVal) (widen : Bool := false) : SpillVal :=
  if a == .bot then b else if b == .bot || a == b then a else
  let base := match a, b with
    | .accWalk false (.accRead r1), .accWalk false (.accRead r2) =>
        if widen && r2 < r1 then .unknown else .accWalk false (.accRead (min r1 r2))
    | .accWalk false k1, .accWalk false k2 => (walkKindJoin k1 k2).map (.accWalk false) |>.getD .unknown
    | .accWalkOff (.accRead r1) o1, .accWalkOff (.accRead r2) o2 =>
        if o1 == o2 && (!widen || r1 ≤ r2) && o1 < (min r1 r2 : Int) then
          .accWalkOff (.accRead (min r1 r2)) o1
        else .unknown
    | .accWalkOff k1 o1, .accWalkOff k2 o2 =>
        if o1 == o2 then
          (walkKindJoin k1 k2).bind (fun k => if o1 < k.maxOff then some (.accWalkOff k o1) else none) |>.getD .unknown
        else .unknown
    | .accIdx .down false b1, .accIdx .down false b2 => .accIdx .down false (b1 && b2)
    | .accIdx (.up base1 h1) false b1, .accIdx (.up base2 h2) false b2 =>
        if base1 == base2 then .accIdx (.up base1 (countMaxJoin h1 h2 widen)) false (b1 && b2) else .unknown
    | .acc0 (.fixedDataLen i1 m1), .acc0 (.fixedDataLen i2 m2) =>
        if i1 == i2 then .acc0 (.fixedDataLen i1 (min m1 m2)) else .unknown
    | .acc0 (.fixedDataBound i1 s1 b1), .acc0 (.fixedDataBound i2 s2 b2) =>
        if i1 == i2 && (!widen || b2 ≤ b1) then .acc0 (.fixedDataBound i1 (min s1 s2) (max b1 b2)) else .unknown
    | .modRange n1 h1, .modRange n2 h2 =>
        if !widen && max n1 n2 + max h1 h2 < 2 ^ 64 then .modRange (max n1 n2) (max h1 h2) else .unknown
    | .modRange n1 h1, .range l h | .range l h, .modRange n1 h1 =>
        if !widen && 0 ≤ l && l ≤ h && n1 + max h1 h.toNat < 2 ^ 64 then .modRange n1 (max h1 h.toNat) else .unknown
    | .modRange n1 h1, .const c | .const c, .modRange n1 h1 =>
        if !widen && n1 + max h1 c.toNat < 2 ^ 64 then .modRange n1 (max h1 c.toNat) else .unknown
    | .ixBound b1 s1 l1 h1, .ixBound b2 s2 l2 h2 =>
        let lo := if widen && l2 < l1 then 0 else min l1 l2
        let hi := if widen && h1 < h2 then 2 ^ 64 - 1 else max h1 h2
        if 0 ≤ lo && lo ≤ hi then .ixBound (min b1 b2) (min s1 s2) lo hi else .unknown
    | .ixBound _ _ l h, .range x y | .range x y, .ixBound _ _ l h =>
        spillValJoin (.range l h) (.range x y) widen
    | .ixBound _ _ l h, .const c | .const c, .ixBound _ _ l h =>
        spillValJoin (.range l h) (.const c) widen
    | .accDupByte, .range l h | .range l h, .accDupByte
    | .acc0 .dupByte, .range l h | .range l h, .acc0 .dupByte
    | .acc0 (.fixedDup _), .range l h | .range l h, .acc0 (.fixedDup _) => .range (min 0 l) (max 255 h)
    | .accDupByte, .const c | .const c, .accDupByte
    | .acc0 .dupByte, .const c | .const c, .acc0 .dupByte
    | .acc0 (.fixedDup _), .const c | .const c, .acc0 (.fixedDup _) =>
        .range (min 0 (c.toNat : Int)) (max 255 (c.toNat : Int))
    | _, _ => (countJoin a b widen).getD (spillValJoin a b widen)
  if base == .unknown then accReadJoin a b widen else base
private def synthValJoin (a b : SpillVal) (widen : Bool := false) : SpillVal :=
  match synthValJoinCore a b widen with
  | .unknown => noFrameJoin a b widen
  | v => v

private def isFixedNonDup (maxAcc : Nat) : SpillVal → Bool
  | .accWalk false (.fixed idx _ true) => idx < maxAcc
  | .accWalk false .nonDup | .accWalk false (.someAcc true) => true
  | _ => false

private def isFixedInBounds (maxAcc : Nat) : SpillVal → Bool
  | .inputPtr 8 8 => 0 < maxAcc
  | .accWalk false (.fixed idx _ _) => idx < maxAcc
  | .accWalk false .inBounds | .accWalk false .nonDup | .accWalk false .dup
  | .accWalk false (.someAcc _) => true
  | _ => false

private def isFixedWalkPtr : SpillVal → Bool
  | .inputPtr 8 8 | .accWalk false (.fixed _ _ _) | .accWalk false .any
  | .accWalk false .inBounds | .accWalk false .nonDup | .accWalk false .dup
  | .accWalk false (.someAcc _) => true
  | _ => false

private def isRemOrCount : SpillVal → Bool
  | .accCount | .accCountGe .. | .accRem .. | .accIdx .down false false => true
  | _ => false

private def cleanWrittenLen (w : List (Int × Int)) (start : Int) (cap : Nat) : Nat :=
  let rec go : Nat → Int → Int
    | 0, cur => cur
    | n + 1, cur =>
        match w.find? fun iv => iv.1 ≤ cur && cur < iv.2 with
        | some iv => go n iv.2
        | none => cur
  min cap (go w.length start - start).toNat

private def acc0BodyCap? (l h : Int) (minBytes : Nat) : Option Nat :=
  if isAcc0BodySpan l h minBytes then
    let lim : Int := if h < 88 then 88 else 10344
    some (lim - h).toNat
  else none

private def nonDupBodyCap? (kind : WalkKind) (off : Int) (minBytes : Nat) : Option Nat :=
  if isNonDupBodySpan kind off minBytes then
    let lim : Int := if off < 80 then 80 else 10336
    some (lim - off).toNat
  else none

private def callerBoxCap (needClean acc0Nd : Bool) (maxW : Nat) (w : List (Int × Int)) :
    SpillVal → Option (Bool × Nat × BoxZone)
  | .callerBox cl n z => some (cl, n, z)
  | .stackPtr bl bh l h =>
      if bl ≤ l && l ≤ h && h < bh && bh ≤ -4096 then
        let cap := (bh - h).toNat
        let n := if needClean && l == h then
            let cw := cleanWrittenLen w l cap
            if 0 < cw then min cap (max cw maxW) else cap
          else cap
        some (needClean, n, .belowAcc)
      else none
  | .regionPtr bl bh l h =>
      if 0x20000 ≤ bl && bl ≤ l && l ≤ h && h < bh && bh ≤ regionTop then some (needClean, (bh - h).toNat, .belowAcc)
      else none
  | .accWalk false kind => some (true, kind.maxOff.toNat, .any)
  | .accWalkOff kind off =>
      match nonDupBodyCap? kind off 1 with
      | some cap => some (true, cap, .hdrSafe)
      | none =>
          if 0 ≤ off && off < kind.maxOff then some (true, (kind.maxOff - off).toNat, .any)
          else none
  | v => match spillAddr v with
      | .inputPtr l h =>
          match if acc0Nd then acc0BodyCap? l h 1 else none with
          | some cap => some (true, cap, .hdrSafe)
          | none =>
              if 0 ≤ l && l ≤ h && 0x400000000 + h < 0xFFFFFFFFFFFFFFFF then
                some (true, min 1048576 (0xFFFFFFFFFFFFFFFF - (0x400000000 + h)).toNat, .any)
              else none
      | _ => none

private def addEdgeTaint (blocks : List Block) (ts : List VReg) (tgt : BlockId) (args : Array VReg) : List VReg :=
  match findBlock? blocks tgt with
  | none => ts
  | some tb => (tb.params.toList.zip args.toList).foldl
      (fun acc (tp, a) => if a ∈ acc && !(tp ∈ acc) then tp :: acc else acc) ts

private def propagateTermTaint (blocks : List Block) (ts : List VReg) : Term → List VReg
  | .jmp tgt args => addEdgeTaint blocks ts tgt args
  | .br _ tB tA eB eA | .brCmp _ _ _ tB tA eB eA | .brCmpImm _ _ _ tB tA eB eA =>
      addEdgeTaint blocks (addEdgeTaint blocks ts tB tA) eB eA
  | _ => ts

private def stepAddrTaint (ts : List VReg) : Stmt → List VReg
  | .mov dst src => if src ∈ ts && !(dst ∈ ts) then dst :: ts else ts
  | .binOp .add64 dst l r => if (l ∈ ts || r ∈ ts) && !(dst ∈ ts) then dst :: ts else ts
  | .binImm .add64 dst l _ => if l ∈ ts && !(dst ∈ ts) then dst :: ts else ts
  | _ => ts

private def paramTaint (f : Func) (p : VReg) (onExhaust : Bool)
    (stepStmt : List VReg → Bool → Stmt → List VReg × Bool) : Bool :=
  let blks := f.blocks.toList
  let step (ts : List VReg) : List VReg × Bool :=
    blks.foldl (fun (ts, hit) b =>
      let (ts1, h1) := b.stmts.toList.foldl (fun (ts, hit) s => stepStmt ts hit s) (ts, hit)
      (propagateTermTaint blks ts1 b.term, h1)) (ts, false)
  let rec go : Nat → List VReg → Bool
    | 0, _ => onExhaust
    | n + 1, ts =>
        let (ts', hit) := step ts
        if hit then true else if ts'.length == ts.length then false else go n ts'
  go (f.blocks.size + 2) [p]

private def paramNeedsClean (f : Func) (p : VReg) : Bool :=
  paramTaint f p true fun ts dirty s =>
    match s with
    | .load _ _ base _ => (ts, dirty || base ∈ ts)
    | .syscall _ _ args | .call _ _ args | .callTagWord _ _ _ args => (ts, dirty || args.any (· ∈ ts))
    | _ => (stepAddrTaint ts s, dirty)

private def paramReadsDupByte (f : Func) (p : VReg) : Bool :=
  paramTaint f p false fun ts hit s =>
    match s with
    | .mov dst src => if src ∈ ts && !(dst ∈ ts) then (dst :: ts, hit) else (ts, hit)
    | .load .b1 _ base 0 => (ts, hit || base ∈ ts)
    | _ => (ts, hit)

private def paramLoadsPast8 (f : Func) (p : VReg) : Bool :=
  paramTaint f p false fun ts hit s =>
    match s with
    | .mov dst src => if src ∈ ts && !(dst ∈ ts) then (dst :: ts, hit) else (ts, hit)
    | .load sz _ base off => (ts, hit || (base ∈ ts && 8 < off.toInt + (rodataStride sz : Int)))
    | _ => (ts, hit)

private def paramDerivedRegs (f : Func) (p : VReg) : Option (List VReg) :=
  let blks := f.blocks.toList
  let step (ts : List VReg) : List VReg :=
    blks.foldl (fun ts b =>
      propagateTermTaint blks (b.stmts.toList.foldl stepAddrTaint ts) b.term) ts
  let rec go : Nat → List VReg → Option (List VReg)
    | 0, _ => none
    | n + 1, ts =>
        let ts' := step ts
        if ts'.length == ts.length then some ts' else go n ts'
  go (f.blocks.size + 2) [p]

private def paramMaxWriteOff (f : Func) (p : VReg) : Nat :=
  let ts? := paramDerivedRegs f p
  f.blocks.toList.foldl (fun acc b =>
    b.stmts.toList.foldl (fun m s =>
      match s with
      | .store sz base off _ | .storeImm sz base off _ =>
          let hits := match ts? with
            | none => true
            | some ts => base ∈ ts
          if hits then
            max m (if 0 ≤ off.toInt then off.toInt.toNat + rodataStride sz else rodataStride sz)
          else m
      | _ => m) acc) 0

private def callSiteValJoinCore (maxA maxB : Nat) (acc0A acc0B : Bool) (wA wB : List (Int × Int))
    (maxW : Nat) (needClean useSomeAcc needAccRead : Bool) (a b : SpillVal) : SpillVal :=
  if a == .bot then b else if b == .bot || a == b then a else
  let base := match a, b with
    | .const c, .accIdx (.up base h) false false =>
        if base + c.toNat ≤ maxA then .accIdx (.up base (max h c.toNat)) false false else .unknown
    | .accIdx (.up base h) false false, .const c =>
        if base + c.toNat ≤ maxB then .accIdx (.up base (max h c.toNat)) false false else .unknown
    | .accWalk false (.fixed i1 m1 nd1), .accWalk false (.fixed i2 m2 nd2) =>
        if i1 == i2 then .accWalk false (.fixed i1 (min m1 m2) (nd1 && nd2))
        else if i1 < maxA && i2 < maxB then
          .accWalk false (if nd1 && nd2 then .someAcc true else if useSomeAcc then .someAcc false else .inBounds)
        else if nd1 && nd2 then .accWalk false (.someAcc true)
        else if useSomeAcc && needAccRead then synthValJoin a b false
        else .accWalk false .any
    | _, _ =>
        if let some v := countJoin a b false then v
        else if isFixedWalkPtr a && isFixedWalkPtr b then
          if isFixedNonDup maxA a && isFixedNonDup maxB b then .accWalk false (.someAcc true)
          else if useSomeAcc && needAccRead then synthValJoin a b false
          else if isFixedInBounds maxA a && isFixedInBounds maxB b then
            .accWalk false (if useSomeAcc then .someAcc false else .inBounds)
          else .accWalk false .any
        else if isRemOrCount a && isRemOrCount b then .accIdx .down false false
        else synthValJoin a b false
  let isAccRead : SpillVal → Bool
    | .accWalk false (.accRead _) | .accWalkOff (.accRead _) _ => true
    | _ => false
  let isNoFrame : SpillVal → Bool
    | .noFrame .. => true
    | _ => false
  let other := if isNoFrame base then base else .unknown
  if base != .unknown && !(0 < maxW && isAccRead base) && !isNoFrame base then base
  else match callerBoxCap needClean acc0A maxW wA a, callerBoxCap needClean acc0B maxW wB b with
    | some (c1, n1, z1), some (c2, n2, z2) =>
        let n := min n1 n2
        if 0 < n then .callerBox (c1 && c2) n (z1.join z2) else other
    | _, _ => other
private def callSiteValJoin (maxA maxB : Nat) (acc0A acc0B : Bool) (wA wB : List (Int × Int))
    (maxW : Nat) (needClean useSomeAcc needAccRead : Bool) (a b : SpillVal) : SpillVal :=
  match callSiteValJoinCore maxA maxB acc0A acc0B wA wB maxW needClean useSomeAcc needAccRead a b with
  | .unknown => noFrameJoin a b false
  | v => v

-- Environments have thousands of registers in large helpers: a set, not a list, and tail calls.
private def normEntriesGo : List (VReg × SpillVal) → Std.HashSet VReg → List (VReg × SpillVal) →
    List (VReg × SpillVal)
  | [], _, out => out.reverse
  | (r, v) :: rest, seen, out =>
      if seen.contains r then normEntriesGo rest seen out
      else normEntriesGo rest (seen.insert r) (if v == .unknown then out else (r, v) :: out)

private def normEntries (entries : List (VReg × SpillVal)) : List (VReg × SpillVal) :=
  normEntriesGo entries ∅ []

/-- `SpillEnv.get` as a table, for the joins that read every register. -/
private def entryMap (entries : List (VReg × SpillVal)) : Std.HashMap VReg SpillVal :=
  entries.foldl (fun m p => m.insertIfNew p.1 p.2) ∅

private def dedupList {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => if xs.contains x then dedupList xs else x :: dedupList xs

private def normSlots : List (Int × SpillVal) → List Int → List (Int × SpillVal)
  | [], _ => []
  | (off, v) :: rest, seen =>
      if off ∈ seen then normSlots rest seen
      else
        let tail := normSlots rest (off :: seen)
        if v == .unknown || !v.isWalkIdxFree || v.isCallerBox then tail else (off, v) :: tail

private def normBoxSlots : List (VReg × Int × SpillVal) → List (VReg × Int) → List (VReg × Int × SpillVal)
  | [], _ => []
  | (r, off, v) :: rest, seen =>
      if (r, off) ∈ seen then normBoxSlots rest seen
      else
        let tail := normBoxSlots rest ((r, off) :: seen)
        if off < (0 : Int) || v == .unknown || !v.isWalkIdxFree || v.isCallerBox then tail else (r, off, v) :: tail

private def normEnv (e : SpillEnv) : SpillEnv :=
  ⟨normEntries e.entries, dedupList e.affRels, normSlots e.stackSlots [], normBoxSlots e.boxSlots []⟩

/-- `normEnv` but for the registers, whose list is long. Between the statements of a block it is enough: `get` reads the
first entry of a register, and `stepSynthStmts` cleans the list once, after the last statement. -/
private def normRest (e : SpillEnv) : SpillEnv :=
  ⟨e.entries, dedupList e.affRels, normSlots e.stackSlots [], normBoxSlots e.boxSlots []⟩

private def joinAffRels (a b : SpillEnv) : List AffRel :=
  dedupList (a.affRels ++ b.affRels) |>.filter fun rel => affRelImplied a rel && affRelImplied b rel

private def joinSlots (a b : SpillEnv) (widen : Bool := false) : List (Int × SpillVal) :=
  normSlots (a.stackSlots.filterMap fun sl =>
    match b.stackSlots.find? (·.1 == sl.1) with
    | none => none
    | some sl2 =>
        let v := synthValJoin sl.2 sl2.2 widen
        if v == .unknown || !v.isWalkIdxFree || v.isCallerBox then none else some (sl.1, v)) []

private def joinBoxSlots (a b : SpillEnv) (widen : Bool := false) : List (VReg × Int × SpillVal) :=
  normBoxSlots (a.boxSlots.filterMap fun bs =>
    match b.boxSlots.find? (fun b2 => b2.1 == bs.1 && b2.2.1 == bs.2.1) with
    | none => none
    | some bs2 =>
        let v := synthValJoin bs.2.2 bs2.2.2 widen
        if bs.2.1 < (0 : Int) || v == .unknown || !v.isWalkIdxFree || v.isCallerBox then none
        else some (bs.1, bs.2.1, v)) []

private def joinEnv (a b : SpillEnv) (widen : Bool := false) : SpillEnv :=
  let as := entryMap a.entries
  let bs := entryMap b.entries
  normEnv ⟨a.entries.filterMap fun p =>
    let v := synthValJoin (as.getD p.1 .unknown) (bs.getD p.1 .unknown) widen
    if v == .unknown then none else some (p.1, v),
    joinAffRels a b, joinSlots a b widen, joinBoxSlots a b widen⟩

private def joinOptEnv (a? : Option SpillEnv) (b : SpillEnv) (widen : Bool := false) : SpillEnv :=
  a?.elim (normEnv b) (joinEnv · b widen)

private def joinCallEnv (maxA maxB : Nat) (acc0A acc0B : Bool) (wA wB : List (Int × Int))
    (cleanParams readParams : List VReg) (writeOffs : List (VReg × Nat)) (dupParam? : Option VReg)
    (a b : SpillEnv) : SpillEnv :=
  let as := entryMap a.entries
  let bs := entryMap b.entries
  normEnv ⟨a.entries.filterMap fun p =>
    let maxW := (writeOffs.find? (·.1 == p.1)).map Prod.snd |>.getD 0
    let v := callSiteValJoin maxA maxB acc0A acc0B wA wB maxW (p.1 ∈ cleanParams) (dupParam? != some p.1)
      (p.1 ∈ readParams) (as.getD p.1 .unknown) (bs.getD p.1 .unknown)
    if v == .unknown then none else some (p.1, v),
    joinAffRels a b, joinSlots a b false, joinBoxSlots a b false⟩

private def writtenInter (a b : List (Int × Int)) : List (Int × Int) :=
  a.foldl (fun acc x => b.foldl (fun acc2 y =>
    let lo := max x.1 y.1
    let hi := min x.2 y.2
    if lo < hi then writtenInsert (lo, hi) acc2 else acc2) acc) []

private def joinOptWritten (a? : Option (List (Int × Int))) (b : List (Int × Int)) : List (Int × Int) :=
  a?.elim b (writtenInter · b)

private def boxWrittenInter (a b : List BoxWrite) : List BoxWrite :=
  a.foldl (fun acc x => b.foldl (fun acc2 y =>
    if x.1 == y.1 then
      let lo := max x.2.1 y.2.1
      let hi := min x.2.2 y.2.2
      if lo < hi then boxWrittenInsert (x.1, lo, hi) acc2 else acc2
    else acc2) acc) []

private def joinOptBoxWritten (a? : Option (List BoxWrite)) (b : List BoxWrite) : List BoxWrite :=
  a?.elim b (boxWrittenInter · b)

private def termSuccs : Term → List BlockId
  | .jmp tgt _ => [tgt]
  | .br _ tB _ eB _ | .brCmp _ _ _ tB _ eB _ | .brCmpImm _ _ _ tB _ eB _ => [tB, eB]
  | _ => []

private def canReach (blocks : List Block) (target : BlockId) (starts : List BlockId) : Bool :=
  let rec bfs (fuel : Nat) (work vis : List BlockId) : Bool :=
    match fuel, work with
    | 0, _ | _, [] => false
    | fuel' + 1, b :: rest =>
        if b == target then true
        else if b ∈ vis then bfs fuel' rest vis
        else
          let vis' := b :: vis
          let succs := (findBlock? blocks b).map (termSuccs ·.term) |>.getD []
          let next := succs.foldl (fun acc s => if s ∈ vis' then acc else s :: acc) rest
          bfs fuel' next vis'
  bfs (blocks.length * 2 + starts.length + 1) starts []

private def computeLoopHeaders (f : Func) : List BlockId :=
  let blks := f.blocks.toList
  let backTargets := dedupList <| blks.flatMap fun p => (termSuccs p.term).filter (p.id ≥ ·)
  blks.filterMap fun b =>
    if b.id ∈ backTargets && canReach blks b.id (termSuccs b.term) then some b.id else none

/-- Depth-first search from the entry; a block is put in front of `out` when it is finished,
    so `out` ends up in reverse postorder. -/
private def reversePostorderGo (succs : Std.HashMap BlockId (List BlockId)) :
    Nat → List (BlockId × List BlockId) → Std.HashSet BlockId → List BlockId → List BlockId
  | 0, _, _, out => out
  | _ + 1, [], _, out => out
  | n + 1, (b, []) :: stack, seen, out => reversePostorderGo succs n stack seen (b :: out)
  | n + 1, (b, t :: ts) :: stack, seen, out =>
      if seen.contains t then reversePostorderGo succs n ((b, ts) :: stack) seen out
      else reversePostorderGo succs n ((t, succs.getD t []) :: (b, ts) :: stack) (seen.insert t) out

/-- The blocks the entry reaches, each before its successors except along back edges. -/
private def reversePostorder (blks : List Block) : List Block :=
  let succs : Std.HashMap BlockId (List BlockId) :=
    blks.foldl (fun m b => m.insert b.id (termSuccs b.term)) ∅
  let byId : Std.HashMap BlockId Block := blks.foldl (fun m b => m.insert b.id b) ∅
  -- one step per block finished and per edge looked at
  let order := reversePostorderGo succs (3 * blks.length + 8) [(0, succs.getD 0 [])]
    ((∅ : Std.HashSet BlockId).insert 0) []
  order.filterMap (byId[·]?)

private def stripWalkStep (e : SpillEnv) : SpillEnv :=
  let m := entryMap e.entries
  normEnv ⟨e.entries.filter fun p => (m.getD p.1 .unknown).isWalkIdxFree, [], [], []⟩

private def isWalkHeaderEnv (params : Array VReg) (env : SpillEnv) : Bool :=
  params.any fun p => match env.get p with | .accWalk false .any | .accIdx _ false false => true | _ => false

/-- An `up` counter from `base` on, at the head of its loop: no bound but the word's. -/
private def upFrom (base : Nat) : SpillVal := .accIdx (.up base 18446744073709551615) false false

/-- The environment of a loop header that starts a walk or goes on with one. `kept` are the parameters that some jump
passes on unchanged: a loop that keeps the number of accounts left counts up. -/
private def promoteWalkEdge (params : Array VReg) (kept : VReg → Bool) (prev? : Option SpillEnv) (bound : SpillEnv) :
    Option SpillEnv :=
  let hasInitWalk := params.any fun p => bound.get p == .inputPtr 8 8
  let hasInitIdx := params.any fun p => bound.get p == .const 0 || bound.get p == .accCount
  let hasStepWalk := params.any fun p =>
    match bound.get p with | .accWalk true .any | .accIdx _ true false => true | _ => false
  let remIdx? := params.findSome? fun p => match bound.get p with
    | .accRem idx _ => if kept p then none else some idx
    | _ => none
  let startsAt (idx : Nat) := fun p => match bound.get p with
    | .accWalk false (.fixed i _ _) => i == idx
    | _ => false
  let upBase? : Option Nat := if remIdx?.isSome || !params.any (bound.get · == .const 0) then none else
    bound.entries.findSome? fun e => match bound.get e.1 with
      | .accRem idx _ => if params.any (startsAt idx) then some idx else none
      | _ => none
  if let some idx := upBase? then
    some <| normEnv <| params.foldl (fun acc p =>
      if startsAt idx p then acc.set p (.accWalk false .any)
      else if bound.get p == .const 0 then acc.set p (upFrom idx)
      else acc) (stripWalkStep bound)
  else if let some idx := remIdx?.filter fun idx => params.any (startsAt idx) then
    some <| normEnv <| params.foldl (fun acc p =>
      if startsAt idx p then acc.set p (.accWalk false .any)
      else match bound.get p with
        | .accRem i _ => if i == idx then acc.set p (.accIdx .down false false) else acc
        | _ => acc) (stripWalkStep bound)
  else if hasInitWalk && hasInitIdx then
    some <| normEnv <| params.foldl (fun acc p =>
      match bound.get p with
      | .inputPtr 8 8 => acc.set p (.accWalk false .any)
      | .const 0 => acc.set p (upFrom 0)
      | .accCount => acc.set p (.accIdx .down false false)
      | _ => acc) (stripWalkStep bound)
  else if hasStepWalk && (prev?.map (isWalkHeaderEnv params) |>.getD false) then
    some <| normEnv <| params.foldl (fun acc p =>
      match bound.get p with
      | .accWalk true .any => acc.set p (.accWalk false .any)
      | .accIdx (.up base _) true false => acc.set p (upFrom base)
      | .accIdx .down true false => acc.set p (.accIdx .down false false)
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
  maxAcc : Nat := 0
  acc0Nd : Bool := false
  reached : Bool := false
  deriving BEq, Inhabited

private structure HelperSummary where
  summary : SpillCallSummary
  writesEq0 : List (Int × Int)
  writesNe0 : List (Int × Int)
  nonDupEq0 : List Nat
  acc0NonDupEq0 : Bool
  boxWrites : List BoxWrite
  boxWritesEq0 : List BoxWrite
  boxWritesNe0 : List BoxWrite
  deriving BEq, Inhabited

private structure HelperMeta where
  params : Array VReg
  cleanParams : List VReg
  readParams : List VReg
  writeOffs : List (VReg × Nat)
  dupParam? : Option VReg
  summary? : Option HelperSummary
  deriving BEq, Inhabited

private abbrev HelperTable := List (String × HelperMeta)

private def lookupAssoc {α β : Type} [BEq α] (xs : List (α × β)) (k : α) (d : β) : β :=
  (xs.find? (·.1 == k)).map Prod.snd |>.getD d

private def setAssoc {α β : Type} [BEq α] (xs : List (α × β)) (k : α) (v : β) : List (α × β) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: setAssoc rest k v

private def synthValLeCall (maxAcc : Nat) (acc0Nd : Bool) (a b : SpillVal) : Bool :=
  SpillVal.le a b || fitSomeAcc maxAcc a b || fitHdrSafeBox acc0Nd a b ||
  match spillAddr a, b with
  | .stackPtr bl bh l h, .callerBox _ n _ => decide (0 < n ∧ bl ≤ l ∧ l ≤ h ∧ h + (n : Int) ≤ bh ∧ bh ≤ -4096)
  | _, _ => false

private def promoteHdrSafeBodyEntry (acc0Nd : Bool) (writeOffs : List (VReg × Nat)) (e : SpillEnv) : SpillEnv :=
  { e with entries := e.entries.map fun (r, v) =>
    let maxW := (writeOffs.find? (·.1 == r)).map Prod.snd |>.getD 0
    if 0 < maxW then
      match v with
      | .accWalkOff kind off =>
          if 88 ≤ off && kind.maxOff ≤ 10336 then
            match nonDupBodyCap? kind off maxW with
            | some cap => (r, .callerBox true cap .hdrSafe)
            | none => (r, v)
          else (r, v)
      | _ =>
          if !acc0Nd then (r, v)
          else match spillAddr v with
            | .inputPtr l h =>
                match acc0BodyCap? l h maxW with
                | some cap => (r, .callerBox true cap .hdrSafe)
                | none => (r, v)
            | _ => (r, v)
    else (r, v) }

private def recordCallSite (calls : List (String × CallSiteIn)) (fnLabel : String)
    (hm : HelperMeta) (args : Array VReg) (callerEnv : SpillEnv)
    (callerW : List (Int × Int)) (callerClean useWalk optimistic : Bool) : List (String × CallSiteIn) :=
  let prev := lookupAssoc calls fnLabel {}
  if optimistic && useWalk && prev.reached && prev.clean && !callerClean then calls
  else
  let curAcc0 := useWalk && callerEnv.hasAcc0NonDup
  let ce0 := normEnv (callEntryEnv callerEnv hm.params args (-4096) useWalk)
  let curMax := callerEnv.maxAccCountGe
  let ce1 := promoteHdrSafeBodyEntry curAcc0 hm.writeOffs ce0
  -- A helper that reads the duplicate byte of a parameter is analysed for a cursor in bounds; `input + 8` and a
  -- fixed account are such cursors. A call that does not pass one does not weaken that: the check refuses that
  -- call alone, and not, through its unknown result, every other one.
  let ce := match hm.dupParam? with
    | some q => if isFixedInBounds curMax (ce1.get q) then ce1.set q (.accWalk false .inBounds) else ce1
    | none => ce1
  let cursor (e : SpillEnv) : Bool := hm.dupParam?.any fun q => e.get q == .accWalk false .inBounds
  let prevCursor := prev.env?.any cursor
  if useWalk && prevCursor && !cursor ce then calls
  else
  -- the first call with a cursor replaces what the earlier ones gave
  let prev : CallSiteIn := if useWalk && !prevCursor && cursor ce then {} else prev
  let shifted := callerW.filterMap fun iv => if iv.2 ≤ 0 then some (iv.1 - 4096, iv.2 - 4096) else none
  if optimistic && useWalk && prev.reached && !prev.clean && callerClean then
    setAssoc calls fnLabel ⟨some ce, some shifted, true, curMax, curAcc0, true⟩
  else
  let nextClean := if useWalk then prev.clean && callerClean else false
  let nextMax := if prev.reached then min prev.maxAcc curMax else curMax
  let nextAcc0 := if prev.reached then prev.acc0Nd && curAcc0 else curAcc0
  let env1 := prev.env?.elim ce
    (joinCallEnv prev.maxAcc curMax prev.acc0Nd curAcc0 (prev.init?.getD []) shifted
      hm.cleanParams hm.readParams hm.writeOffs hm.dupParam? · ce)
  setAssoc calls fnLabel ⟨some env1, some (joinOptWritten prev.init? shifted), nextClean, nextMax, nextAcc0, true⟩

/-- What a call leaves in the second result register of a `callTagWord`. -/
private def synthWordVal (helpers : HelperTable) (useWalk : Bool) (fnLabel : String) (eq0 : Bool) : SpillVal :=
  match (lookupKey helpers fnLabel).bind (·.summary?) with
  | some hs => callSiteWordVal useWalk
      (if eq0 then hs.summary.calleeRetWordEq0 else hs.summary.calleeRetWord) 4096
  | none => .unknown

private def stepSynthStmts (allocLo : Option Int) (helpers : HelperTable) (frameLo spLo spHi : Int)
    (stackAllocBytes : Nat) (useWalk collectCalls optimistic : Bool) (st : SpillEnv × List (Int × Int) × Bool)
    (calls : List (String × CallSiteIn)) :
    List Stmt → Option (SpillEnv × List (Int × Int) × Bool) × List (String × CallSiteIn)
  | [] => (some (⟨normEntries st.1.entries, st.1.affRels, st.1.stackSlots, st.1.boxSlots⟩, st.2), calls)
  | s :: rest => match s with
    | .syscall dst? _ _ =>
        let base := dst?.elim st.1 (st.1.set · .unknown)
        let e' := normRest (if useWalk then ⟨base.entries, base.affRels, [], []⟩ else base)
        let w' := writtenAfterStmt spLo spHi frameLo stackAllocBytes st.1 st.2.1 s
        stepSynthStmts allocLo helpers frameLo spLo spHi stackAllocBytes useWalk collectCalls optimistic
          (e', w', if useWalk then spillStmtClean spLo spHi st.1 s st.2.2 else st.2.2) calls rest
    | .call dst? fnLabel args => match lookupKey helpers fnLabel with
        | none => (none, calls)
        | some hm =>
            let calls1 := if collectCalls then
                recordCallSite calls fnLabel hm args st.1 st.2.1 st.2.2 useWalk optimistic
              else calls
            match hm.summary? with
            | none => (none, calls1)
            | some hs =>
                let sum := hs.summary
                let pres := useWalk && sum.preservesAccClean
                let postE := normRest (callPostEnv useWalk st.1 dst? sum args
                  (synthValLeCall (if useWalk then st.1.maxAccCountGe else 0) (useWalk && st.1.hasAcc0NonDup)))
                let postW := writtenInsertList (instBoxWrites spLo spHi st.1 args dst? hs.boxWrites)
                  (writtenAfterCall sum.calleeWrites st.2.1)
                stepSynthStmts allocLo helpers frameLo spLo spHi stackAllocBytes useWalk collectCalls optimistic
                  (postE, postW, if useWalk && !pres then false else st.2.2) calls1 rest
    | .callTagWord t w fnLabel args => match lookupKey helpers fnLabel with
        | none => (none, calls)
        | some hm =>
            let calls1 := if collectCalls then
                recordCallSite calls fnLabel hm args st.1 st.2.1 st.2.2 useWalk optimistic
              else calls
            match hm.summary? with
            | none => (none, calls1)
            | some hs =>
                let sum := hs.summary
                let pres := useWalk && sum.preservesAccClean
                let postT := normRest (callPostEnv useWalk st.1 (some t) sum args
                  (synthValLeCall (if useWalk then st.1.maxAccCountGe else 0) (useWalk && st.1.hasAcc0NonDup)))
                let postE := normRest (postT.set w (synthWordVal helpers useWalk fnLabel false))
                let postW := writtenInsertList (instBoxWrites spLo spHi st.1 args (some t) hs.boxWrites)
                  (writtenAfterCall sum.calleeWrites st.2.1)
                stepSynthStmts allocLo helpers frameLo spLo spHi stackAllocBytes useWalk collectCalls optimistic
                  (postE, postW, if useWalk && !pres then false else st.2.2) calls1 rest
    | _ =>
        let postE := normRest (spillStmtEnvRange spLo spHi frameLo stackAllocBytes st.1 s useWalk st.2.2 allocLo)
        let postW := writtenAfterStmt spLo spHi frameLo stackAllocBytes st.1 st.2.1 s
        stepSynthStmts allocLo helpers frameLo spLo spHi stackAllocBytes useWalk collectCalls optimistic
          (postE, postW, spillStmtClean spLo spHi st.1 s st.2.2) calls rest

private def inferLoopSums (params : Array VReg) (prevEnv cand : SpillEnv) : List AffRel :=
  params.toList.flatMap fun p1 =>
    params.toList.filterMap fun p2 =>
      if p1 == p2 then none
      else match prevEnv.get p1, prevEnv.get p2, cand.get p1, cand.get p2 with
        | .const c1, .const c2, .const c1', .const c2' =>
            if c1.toNat < c1'.toNat && c2'.toNat + 1 == c2.toNat then
              let sc := c1'.toNat - c1.toNat
              some (.sum p1 p2 sc (c1.toNat + c2.toNat * sc))
            else none
        | .const c1, .range l2 h2, .const c1', .range _ h2' =>
            if 0 ≤ l2 && l2 ≤ h2 && c1.toNat < c1'.toNat && h2' + 1 == h2 then
              let sc := c1'.toNat - c1.toNat
              some (.sum p1 p2 sc (c1.toNat + h2.toNat * sc))
            else none
        -- the same with a start offset that is a range: it is shifted by the step, the count falls by one
        | .range l1 h1, .range _ h2, .range l1' h1', .range _ h2' =>
            -- only once: the range stays a range after the join, so this arm would match again, with a larger total
            if 0 ≤ l1 && l1 < l1' && h1' - h1 == l1' - l1 && h2' + 1 == h2 &&
                !prevEnv.affRels.any (fun | .sum a b _ _ => a == p1 && b == p2 | _ => false) then
              let sc := (l1' - l1).toNat
              some (.sum p1 p2 sc (h1.toNat + h2.toNat * sc))
            else none
        | _, _, _, _ => none

private def updateEdge (loopHeaders : List BlockId) (blocks : List Block) (useWalk widen : Bool)
    (st : List (BlockId × BlockAcc) × Bool) (srcEnv : SpillEnv) (srcW : List (Int × Int))
    (srcClean : Bool) (tgt : BlockId) (args : Array VReg) : List (BlockId × BlockAcc) × Bool :=
  match findBlock? blocks tgt with
  | none => st
  | some tb =>
      let prev := lookupAssoc st.1 tgt {}
      let bound := bindSpillParams srcEnv tb.params args
      let nextClean := if useWalk then prev.clean && srcClean else true
      let isHdr := tgt ∈ loopHeaders
      let cand := if useWalk && nextClean && isHdr then
          let kept (p : VReg) : Bool := blocks.any fun b => b.term.edges.any fun e =>
            e.1 == tgt && (tb.params.zip e.2).any fun q => q.1 == p && q.2 == p
          (promoteWalkEdge tb.params kept prev.env? bound).getD (normEnv bound)
        else normEnv bound
      let effWiden := widen && isHdr
      let joined0 := joinOptEnv prev.env? cand effWiden
      let extraSums := if useWalk && isHdr then
          prev.env?.elim [] (inferLoopSums tb.params · cand)
        else []
      let finalEnv := if extraSums.isEmpty then joined0
        else normEnv { joined0 with affRels := joined0.affRels ++ extraSums }
      let nextAcc : BlockAcc := ⟨some finalEnv, some (joinOptWritten prev.written? srcW), nextClean⟩
      if nextAcc == prev then st
      else (setAssoc st.1 tgt nextAcc, true)

private def synthCondWrites (helpers : HelperTable) (spLo spHi : Int) (exitEnv : SpillEnv)
    (ss : List Stmt) : CondWrites :=
  match ss.getLast? with
  | some (.call (some d) fnLabel args) =>
      match lookupKey helpers fnLabel with
      | some hm => match hm.summary? with
          | some hs => some (d,
              callCallerWrites spLo spHi exitEnv args (some d) hs.writesEq0 hs.boxWritesEq0,
              callCallerWrites spLo spHi exitEnv args (some d) hs.writesNe0 hs.boxWritesNe0)
          | none => none
      | none => none
  | _ => none

private def synthCondNonDup (helpers : HelperTable) (ss : List Stmt) : CondNonDup :=
  match ss.getLast? with
  | some (.call (some d) fnLabel args) =>
      match lookupKey helpers fnLabel with
      | some hm => match hm.summary? with
          | some hs => mkCondNonDup d args hs.nonDupEq0 hs.acc0NonDupEq0
          | none => none
      | none => none
  | _ => none

private def synthCondWord (helpers : HelperTable) (useWalk : Bool) (ss : List Stmt) : CondWord :=
  match ss.getLast? with
  | some (.callTagWord t w fnLabel _) =>
      let v := synthWordVal helpers useWalk fnLabel true
      if t == w || v == .unknown then none else some (t, w, v)
  | _ => none

private def synthBoxWrittenBlocks (f : Func) (normEntry : SpillEnv)
    (stMap : List (BlockId × BlockAcc)) : List (BlockId × List BoxWrite) :=
  let blks := f.blocks.toList
  let order := reversePostorder blks
  let pres := funcPreservesVReg f
  -- a guard only: in this order the sweeps stop changing long before
  let total := f.blocks.size * 4 + 256
  let rec go (n : Nat) (bwMap : List (BlockId × Option (List BoxWrite))) :
      List (BlockId × Option (List BoxWrite)) :=
    match n with
    | 0 => bwMap
    | n' + 1 =>
        let (nextMap, changed) := order.foldl (fun (acc : List (BlockId × Option (List BoxWrite)) × Bool) b =>
          match (lookupAssoc stMap b.id {}).env?, lookupAssoc acc.1 b.id none with
          | some _, some bw0 =>
              let exitBW := boxWrittenAfterStmts f.params normEntry pres bw0 b.stmts.toList
              (termSuccs b.term).foldl (fun acc2 tgt =>
                let prev := lookupAssoc acc2.1 tgt none
                let joined := joinOptBoxWritten prev exitBW
                if prev == some joined then acc2 else (setAssoc acc2.1 tgt (some joined), true)) acc
          | _, _ => acc) (bwMap, false)
        if !changed then nextMap else go n' nextMap
  let finalBW := go total [(0, some [])]
  blks.filterMap fun b =>
    if b.id == 0 then none
    else match lookupAssoc finalBW b.id none with
      | some bw => if bw.isEmpty then none else some (b.id, bw)
      | none => none

private def synthFunc (allocLo : Option Int) (helpers : HelperTable) (frameLo spLo spHi : Int) (useWalk isEntry optimistic : Bool)
    (entryEnv : SpillEnv) (entryInit : List (Int × Int)) (entryClean : Bool)
    (callsIn : List (String × CallSiteIn)) (f : Func) : SpillFuncCert × Bool × List (String × CallSiteIn) :=
  let loopHeaders := computeLoopHeaders f
  let blks := f.blocks.toList
  let initMap : List (BlockId × BlockAcc) :=
    [(0, ⟨some (normEnv entryEnv), some entryInit, !useWalk || isEntry || entryClean⟩)]
  let order := reversePostorder blks
  -- a loop header is widened once its entry has changed this often
  let early := min (f.blocks.size * 6 + 8) 96
  let widenAfter := early - early / 3
  -- the blocks whose entry changed since they were last visited, and the changes per block
  let edge (st : List (BlockId × BlockAcc) × Std.HashSet BlockId × Std.HashMap BlockId Nat)
      (srcEnv : SpillEnv) (srcW : List (Int × Int)) (srcClean : Bool) (tgt : BlockId) (args : Array VReg) :
      List (BlockId × BlockAcc) × Std.HashSet BlockId × Std.HashMap BlockId Nat :=
    let widen := widenAfter ≤ st.2.2.getD tgt 0
    let (nextMap, changed) := updateEdge loopHeaders blks useWalk widen (st.1, false) srcEnv srcW srcClean tgt args
    if changed then (nextMap, st.2.1.insert tgt, st.2.2.insert tgt (st.2.2.getD tgt 0 + 1))
    else st
  let visit (st : List (BlockId × BlockAcc) × Std.HashSet BlockId × Std.HashMap BlockId Nat) (b : Block) :
      List (BlockId × BlockAcc) × Std.HashSet BlockId × Std.HashMap BlockId Nat :=
    if !st.2.1.contains b.id then st else
    let st := (st.1, st.2.1.erase b.id, st.2.2)
    let ba := lookupAssoc st.1 b.id {}
    match ba.env? with
    | none => st
    | some e => match (stepSynthStmts allocLo helpers frameLo spLo spHi f.stackAllocBytes useWalk false false
          (e, ba.written?.getD [], ba.clean) [] b.stmts.toList).1 with
      | none => st
      | some exitSt =>
        let condW := synthCondWrites helpers spLo spHi exitSt.1 b.stmts.toList
        let condND := synthCondNonDup helpers b.stmts.toList
        let condWord := synthCondWord helpers useWalk b.stmts.toList
        match b.term with
        | .jmp tgt args =>
            edge st exitSt.1 exitSt.2.1 exitSt.2.2 tgt args
        | .br _ tB tA eB eA | .brCmp _ _ _ tB tA eB eA | .brCmpImm _ _ _ tB tA eB eA =>
            let eT := applyCondWord (applyCondNonDup (spillRefineBranch exitSt.1 b.term true useWalk)
              condND b.term true useWalk) condWord b.term true
            let eF := applyCondWord (applyCondNonDup (spillRefineBranch exitSt.1 b.term false useWalk)
              condND b.term false useWalk) condWord b.term false
            let wT := applyCondWrites exitSt.2.1 condW b.term true
            let wF := applyCondWrites exitSt.2.1 condW b.term false
            let st1 := edge st eT wT exitSt.2.2 tB tA
            edge st1 eF wF exitSt.2.2 eB eA
        | .ret _ | .retTagWord _ _ | .unreach => st
  -- Sweeps in reverse postorder over the blocks that changed, until none is left. Widening ends
  -- the loops; the bound on the sweeps is a guard, and reaching it is reported.
  let rec go (n : Nat) (st : List (BlockId × BlockAcc) × Std.HashSet BlockId × Std.HashMap BlockId Nat) :
      List (BlockId × BlockAcc) :=
    if st.2.1.isEmpty then st.1 else
    match n with
    | 0 => dbgTrace s!"synthSpillProgCert: no fixpoint in {f.name}" fun _ => st.1
    | n' + 1 => go n' (order.foldl visit st)
  let finalMap := go (f.blocks.size * 4 + 256) (initMap, (∅ : Std.HashSet BlockId).insert 0, ∅)
  let normEntry := normEnv entryEnv
  let canBoxW := !isEntry && listNodup f.params.toList
  let boxWrittenBlocks := if canBoxW then synthBoxWrittenBlocks f normEntry finalMap else []
  let (retVal?, retW?, retW0?, retW1?, retNd0?, retAcc0Nd0?, retBW?, retBW0?, retBW1?, allRetsClean, callsOut) :=
    blks.foldl
      (fun (acc : Option SpillVal × Option (List (Int × Int)) × Option (List (Int × Int)) ×
          Option (List (Int × Int)) × Option (List Nat) × Option Bool × Option (List BoxWrite) ×
          Option (List BoxWrite) × Option (List BoxWrite) × Bool × List (String × CallSiteIn)) b =>
        let ba := lookupAssoc finalMap b.id {}
        match ba.env? with
        | none => acc
        | some e =>
            let (exitSt?, calls1) := stepSynthStmts allocLo helpers frameLo spLo spHi f.stackAllocBytes useWalk true optimistic
              (e, ba.written?.getD [], ba.clean) acc.2.2.2.2.2.2.2.2.2.2 b.stmts.toList
            -- a `retTagWord` returns its tag as a `ret` returns its value
            let retReg? := match b.term with
              | .ret v | .retTagWord v _ => some v
              | _ => none
            match exitSt?, retReg? with
            | some exitSt, some v =>
                let vAbs := exitSt.1.get v
                let rv := acc.1.elim vAbs (synthValJoin · vAbs false)
                let cw := exitSt.2.1.filter fun iv => decide (iv.2 ≤ -4096)
                let mayBe0 := (spillRange vAbs).1 ≤ 0 && 0 ≤ (spillRange vAbs).2
                let w0' := if mayBe0 then some (joinOptWritten acc.2.2.1 cw) else acc.2.2.1
                let w1' := if vAbs != .const 0 then
                    some (joinOptWritten acc.2.2.2.1 cw) else acc.2.2.2.1
                let nd0' := if useWalk && mayBe0 then
                    let curNd := (List.range f.params.size).filter fun i =>
                      match f.params[i]? with
                      | some p => (exitSt.1.get p).isNonDupAcc
                      | none => false
                    some (acc.2.2.2.2.1.elim curNd fun prev => prev.filter (· ∈ curNd))
                  else acc.2.2.2.2.1
                let acc0Nd0' := if useWalk && mayBe0 then
                    let curA0 := exitSt.1.hasAcc0NonDup
                    some (acc.2.2.2.2.2.1.elim curA0 (· && curA0))
                  else acc.2.2.2.2.2.1
                let exitBW := if canBoxW then
                    boxWrittenAfterStmts f.params normEntry (funcPreservesVReg f)
                      ((lookupKey boxWrittenBlocks b.id).getD []) b.stmts.toList
                  else []
                let bw' := some (joinOptBoxWritten acc.2.2.2.2.2.2.1 exitBW)
                let bw0' := if mayBe0 then some (joinOptBoxWritten acc.2.2.2.2.2.2.2.1 exitBW) else acc.2.2.2.2.2.2.2.1
                let bw1' := if vAbs != .const 0 then
                    some (joinOptBoxWritten acc.2.2.2.2.2.2.2.2.1 exitBW) else acc.2.2.2.2.2.2.2.2.1
                (some rv, some (joinOptWritten acc.2.1 cw), w0', w1', nd0', acc0Nd0', bw', bw0', bw1',
                  acc.2.2.2.2.2.2.2.2.2.1 && exitSt.2.2, calls1)
            | _, _ => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1,
                acc.2.2.2.2.2.2.1, acc.2.2.2.2.2.2.2.1, acc.2.2.2.2.2.2.2.2.1, acc.2.2.2.2.2.2.2.2.2.1, calls1))
      (none, none, none, none, none, none, none, none, none, true, callsIn)
  -- the second result: over all returns, and over those whose tag may be 0
  let (retWord?, retWord0?) := blks.foldl (fun (acc : Option SpillVal × Option SpillVal) b =>
      let ba := lookupAssoc finalMap b.id {}
      match ba.env?, b.term with
      | some e, .retTagWord t w =>
          match (stepSynthStmts allocLo helpers frameLo spLo spHi f.stackAllocBytes useWalk false false
              (e, ba.written?.getD [], ba.clean) [] b.stmts.toList).1 with
          | none => acc
          | some exitSt =>
              let vW := exitSt.1.get w
              let tag := spillRange (exitSt.1.get t)
              (some (acc.1.elim vW (synthValJoin · vW false)),
               if tag.1 ≤ 0 && 0 ≤ tag.2 then some (acc.2.elim vW (synthValJoin · vW false)) else acc.2)
      | _, _ => acc) (none, none)
  let blockEnvs := blks.map fun b => (b.id, (lookupAssoc finalMap b.id {}).env?.getD { entries := [] })
  let writtenBlocks := blks.filterMap fun b =>
    let w := (lookupAssoc finalMap b.id {}).written?.getD []
    if w.isEmpty || (b.id == 0 && w == entryInit) then none else some (b.id, w)
  let allBlocksPresClean := blks.all fun b =>
    let ba := lookupAssoc finalMap b.id {}
    let e0 := ba.env?.getD { entries := [] }
    let rec goC (e : SpillEnv) : List Stmt → Bool
      | [] => true
      | s@(.syscall dst? _ _) :: rest =>
          spillStmtClean spLo spHi e s true &&
          let base := dst?.elim e (e.set · .unknown)
          goC (normRest (if useWalk then ⟨base.entries, base.affRels, [], []⟩ else base)) rest
      | .call dst? fnLabel args :: rest =>
          match lookupKey helpers fnLabel with
          | some hm => match hm.summary? with
              | some hs =>
                  hs.summary.preservesAccClean &&
                  goC (normRest (callPostEnv useWalk e dst? hs.summary args
                    (synthValLeCall (if useWalk then e.maxAccCountGe else 0) (useWalk && e.hasAcc0NonDup)))) rest
              | none => false
          | none => false
      | .callTagWord t w fnLabel args :: rest =>
          match lookupKey helpers fnLabel with
          | some hm => match hm.summary? with
              | some hs =>
                  let postT := normRest (callPostEnv useWalk e (some t) hs.summary args
                    (synthValLeCall (if useWalk then e.maxAccCountGe else 0) (useWalk && e.hasAcc0NonDup)))
                  hs.summary.preservesAccClean &&
                  goC (normRest (postT.set w (synthWordVal helpers useWalk fnLabel false))) rest
              | none => false
          | none => false
      | s :: rest =>
          spillStmtClean spLo spHi e s true &&
          goC (normRest (spillStmtEnvRange spLo spHi frameLo f.stackAllocBytes e s useWalk false allocLo)) rest
    goC e0 b.stmts.toList
  let ndEq0 := if useWalk && !isEntry && listNodup f.params.toList then
      (retNd0?.getD []).filter fun i =>
        match f.params[i]? with | some p => funcPreservesVReg f p | none => false
    else []
  let acc0NdEq0 := useWalk && !isEntry && retAcc0Nd0?.getD false
  let sum : SpillCallSummary :=
    ⟨f.params, normEntry, retVal?.getD .unknown, entryInit, retW?.getD [],
     !isEntry && useWalk && entryClean,
     !isEntry && useWalk && ((entryClean && allRetsClean) || allBlocksPresClean),
     retWord?.getD .unknown, retWord0?.getD .unknown⟩
  (⟨blockEnvs, sum, writtenBlocks, retW0?.getD [], retW1?.getD [], ndEq0, acc0NdEq0,
    boxWrittenBlocks, retBW?.getD [], retBW0?.getD [], retBW1?.getD []⟩, retVal?.isSome, callsOut)

private def mergeCallSiteIn (cleanParams readParams : List VReg) (writeOffs : List (VReg × Nat))
    (dupParam? : Option VReg) (a b : CallSiteIn) : CallSiteIn :=
  if !a.reached then b else if !b.reached then a
  else
    let nextClean := a.clean && b.clean
    let env := match a.env?, b.env? with
      | some ea, some eb =>
          some (joinCallEnv a.maxAcc b.maxAcc a.acc0Nd b.acc0Nd (a.init?.getD []) (b.init?.getD [])
            cleanParams readParams writeOffs dupParam? ea eb)
      | some ea, none => some ea
      | none, some eb => some eb
      | none, none => none
    let init := match a.init?, b.init? with
      | some ia, some ib => some (writtenInter ia ib)
      | some ia, none => some ia
      | none, some ib => some ib
      | none, none => none
    ⟨env, init, nextClean, min a.maxAcc b.maxAcc, a.acc0Nd && b.acc0Nd, true⟩

/-- `depthsOfNode` of every function, from one walk over the call graph. -/
private def nodeDepths (p : Program) (maxDepth : Nat) : Array (List Nat) :=
  let callees := (Array.range (p.helpers.size + 1)).map (directCalleesNode p)
  let rec levels : Nat → List Nat → List (List Nat)
    | 0, level => [level]
    | n + 1, level => level :: levels n (dedupList (level.flatMap (callees.getD · [])))
  let reached := (levels maxDepth [0]).zipIdx
  (Array.range (p.helpers.size + 1)).map fun u => reached.filterMap fun (level, d) =>
    if level.contains u then some d else none

private def sortByDepth (depths : Array (List Nat)) : List Nat → List Nat :=
  let keys := depths.map maxNatList
  let key (i : Nat) := keys.getD (i + 1) 0
  let rec ins (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys => if key x ≤ key y then x :: y :: ys else y :: ins x ys
  List.foldr ins []

private def chooseCallSiteIn (usePrev : Bool) (hm : HelperMeta) (cur prev : CallSiteIn) : CallSiteIn :=
  if usePrev then mergeCallSiteIn hm.cleanParams hm.readParams hm.writeOffs hm.dupParam? cur prev
  else if cur.reached then cur else prev

/-- The last analysis of a function: what it was given and what came out. -/
private structure FuncRun where
  optimistic : Bool
  entry : CallSiteIn
  /-- The summaries of the functions it calls, and what the calls before it say about them. -/
  callees : List (Option HelperMeta × CallSiteIn)
  result : SpillFuncCert × Bool × List (String × CallSiteIn)

/-- `synthFunc`, or its last result when it would be given the same: most functions do not change from one pass to the
next. The result of a run depends on the calls recorded before it only at the functions it calls. -/
private def synthFuncAgain (labels : List String) (allocLo : Option Int) (helpers : HelperTable)
    (frameLo spLo spHi : Int) (useWalk isEntry optimistic : Bool) (entry : CallSiteIn)
    (callsIn : List (String × CallSiteIn)) (f : Func) (last? : Option FuncRun) : FuncRun :=
  let callees := labels.map fun l => (lookupKey helpers l, lookupAssoc callsIn l {})
  let run (_ : Unit) : FuncRun := ⟨optimistic, entry, callees,
    synthFunc allocLo helpers frameLo spLo spHi useWalk isEntry optimistic (entry.env?.getD { entries := [] })
      (entry.init?.getD []) entry.clean callsIn f⟩
  match last? with
  | none => run ()
  | some last =>
    if last.optimistic == optimistic && last.entry == entry && last.callees == callees then
      let calls := last.result.2.2.foldl (init := callsIn) fun calls c =>
        if labels.contains c.1 then setAssoc calls c.1 c.2 else calls
      { last with result := (last.result.1, last.result.2.1, calls) }
    else run ()

/-- The names of the functions that `f` calls. -/
private def calleeLabels (f : Func) : List String :=
  dedupList <| f.blocks.toList.flatMap fun b => b.stmts.toList.filterMap fun
    | .call _ l _ | .callTagWord _ _ l _ => some l
    | _ => none

private structure PassState where
  table : HelperTable
  calls : List (String × CallSiteIn) := []
  /-- The last runs: of the entry function first, then by index of the helper. -/
  runs : Array (Option FuncRun)

private def outerPass (p : Program) (initStackSp : Int) (useAccWalk : Bool) (depths : Array (List Nat))
    (labels : Array (List String)) (allocLo : Option Int) (frameLo : Int) (entryEnv : SpillEnv)
    (helperOrder : List Nat) (usePrev : Bool) (st : PassState) : SpillProgCert × PassState :=
  let again (u : Nat) := synthFuncAgain (labels.getD u []) allocLo
  let (eLo, eHi) := nodeSpBounds initStackSp (depths.getD 0 [])
  let eRun := again 0 st.table frameLo eLo eHi useAccWalk true (!usePrev) { env? := some entryEnv, init? := some [] }
    [] p.entry (st.runs.getD 0 none)
  let (helperCerts, next) := helperOrder.foldl
    (fun (acc : List (String × SpillFuncCert) × PassState) i =>
      match p.helpers[i]? with
      | none => acc
      | some hf =>
          let ds := depths.getD (i + 1) []
          if ds.isEmpty then acc
          else
            let hm := (lookupKey acc.2.table hf.labelPrefix).getD ⟨hf.params, [], [], [], none, none⟩
            let cur := lookupAssoc acc.2.calls hf.labelPrefix {}
            let ci := chooseCallSiteIn usePrev hm cur (lookupAssoc st.calls hf.labelPrefix {})
            let (hLo, hHi) := nodeSpBounds initStackSp ds
            if ci.reached then
              let run := again (i + 1) acc.2.table frameLo hLo hHi useAccWalk false (!usePrev) ci acc.2.calls hf
                (acc.2.runs.getD (i + 1) none)
              let (hFc, hasRet, hCalls) := run.result
              let table := if hasRet then
                  let hs' : HelperSummary := ⟨hFc.summary, hFc.calleeWritesEq0, hFc.calleeWritesNe0,
                    hFc.nonDupParamsEq0, hFc.acc0NonDupEq0, hFc.calleeBoxWrites, hFc.calleeBoxWritesEq0,
                    hFc.calleeBoxWritesNe0⟩
                  setAssoc acc.2.table hf.labelPrefix { hm with summary? := some hs' }
                else acc.2.table
              (acc.1 ++ [(hf.labelPrefix, hFc)], ⟨table, hCalls, acc.2.runs.setIfInBounds (i + 1) (some run)⟩)
            else
              let none' : SpillFuncCert := ⟨hf.blocks.toList.map (·.id, { entries := [] }),
                ⟨hf.params, { entries := [] }, .unknown, [], [], false, false, .unknown, .unknown⟩,
                [], [], [], [], false, [], [], [], []⟩
              (acc.1 ++ [(hf.labelPrefix, none')], acc.2))
    ([], ⟨st.table, eRun.result.2.2, st.runs.setIfInBounds 0 (some eRun)⟩)
  (⟨frameLo, eRun.result.1, helperCerts, useAccWalk, allocLo, ⟨#[], [], [], []⟩⟩, next)

/-- Fixed-point whole-program `SpillProgCert` witness synthesizer. Untrusted: callers validate the
    result with the kernel-proved sound `checkSpillProgFrame` or `checkSpillProg`. -/
def synthSpillProgCert (p : Program) (initStackSp : Int := 0x200001000)
    (maxDepth : Nat) (useAccWalk : Bool := true) : SpillProgCert :=
  let frameLo : Int := 0x200000000
  let entryEnv : SpillEnv := p.entry.params[0]?.elim { entries := [] } fun r0 => { entries := [(r0, .inputPtr 0 0)] }
  let initTable : HelperTable := p.helpers.toList.map fun h =>
    (h.labelPrefix, ⟨h.params, h.params.toList.filter (paramNeedsClean h),
      h.params.toList.filter (paramLoadsPast8 h),
      h.params.toList.map (fun p => (p, paramMaxWriteOff h p)),
      h.params.toList.find? (paramReadsDupByte h), none⟩)
  let depths := nodeDepths p maxDepth
  let allocLo : Option Int :=
    if p.allocates then some ((AllocBound.floorTop maxDepth : Int) - 0x200001000) else none
  let pass := outerPass p initStackSp useAccWalk depths ((#[p.entry] ++ p.helpers).map calleeLabels) allocLo frameLo
    entryEnv (sortByDepth depths (List.range p.helpers.size))
  let same (a b : PassState) := a.table == b.table && a.calls == b.calls
  let rec warm (n : Nat) (st : PassState) : PassState :=
    match n with
    | 0 => st
    | n' + 1 =>
        let next := (pass false st).2
        if same next st then next else warm n' next
  let rec outer (n : Nat) (st : PassState) : SpillProgCert :=
    let (cert, next) := pass true st
    match n with
    | 0 => cert
    | n' + 1 => if same next st then cert else outer n' next
  let cert := outer (p.helpers.size * 2 + 4)
    { warm (maxDepth + 3) { table := initTable, runs := Array.replicate (p.helpers.size + 1) none } with calls := [] }
  { cert with
    -- as the analysis has it; written here, the theorem below need not look into the passes
    entry := { cert.entry with summary := { cert.entry.summary with calleeEntry := normEnv entryEnv } }
    need := if p.allocates then AllocBound.computeAllocCert p maxDepth else ⟨#[], [], [], []⟩ }

/-- For any single-parameter entrypoint, `synthSpillProgCert` always sets
    `entry.summary.calleeEntry = { entries := [(p0, .inputPtr 0 0)] }` (zero-reduction structural fact). -/
theorem synthSpillProgCert_entry_calleeEntry (p : Program) (p0 : VReg)
    (hParams : p.entry.params = #[p0]) (initStackSp : Int) (maxDepth : Nat) (useAccWalk : Bool) :
    (synthSpillProgCert p initStackSp maxDepth useAccWalk).entry.summary.calleeEntry =
      { entries := [(p0, .inputPtr 0 0)] } := by
  unfold synthSpillProgCert
  dsimp only
  rw [hParams]
  have one : ∀ v : SpillVal, (v == .unknown) = false → normEnv { entries := [(p0, v)] } = { entries := [(p0, v)] } := by
    intro v hv
    simp [normEnv, normEntries, normEntriesGo, hv, dedupList, normSlots, normBoxSlots]
  exact one _ rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillCertSynth."

end LeanSVM.Compiler.SpillCertSynth
