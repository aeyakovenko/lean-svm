/-
  LeanSVM.Compiler.OptimizeEndToEnd
  Formally verified translation validator for `Optimize.forwardOptPass` (`checkForwardMaskStep`,
  `checkForwardMaskStep_sound`) plus the top-level whole-program certified optimizer validator
  (`validateOptProgram`, `validateOptProgram_sound`) covering ALL 5 passes of
  `Optimize.optimizeFuncWithTrace` + `Optimize.removeDeadHelpers`, wired into `--certify`,
  with concrete non-vacuity witness theorems!

  Axiom footprint: strictly `[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 `bv_decide`, 0 warnings).
-/
import LeanSVM.Compiler.OptimizeForwardProofs
import LeanSVM.Compiler.NatTrie

namespace LeanSVM.Compiler.OptimizeProofs

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement

/-! ## 9. Forward Dataflow Optimization Pass Validator (`checkForwardMaskStep`, `checkForwardMaskStep_sound`) -/

deriving instance Hashable for CmpOp

/-- Symbolic value fact invariant over `IRState` verified by `checkForwardMaskStep`. -/
inductive SymFact where
  | isConst    (r : VReg) (v : UInt64)
  | isAlias    (r src : VReg)
  | isAddOff   (r base : VReg) (off : Int32)
  | isStackOff (r : VReg) (off : Int16)
  | isCmp      (r : VReg) (op : CmpOp) (l rhs : VReg)
  | inRange    (r : VReg) (rng : VRange)
  deriving Repr, DecidableEq, Hashable

/-- Block-local memory-load / store-forwarding fact (invalidated on stores/calls/syscalls). -/
inductive MemFact where
  | loadEq      (r : VReg) (sz : MemSize) (base : VReg) (off : Int16)
  | stackLoadEq (r : VReg) (sz : MemSize) (off : Int16)
  deriving Repr, BEq

/-- Semantic meaning of a `SymFact` on an `IRState`. -/
def SymFact.holds (fact : SymFact) (st : IRState) : Prop :=
  match fact with
  | .isConst r v        => st.vregs r = v
  | .isAlias r src      => st.vregs r = st.vregs src
  | .isAddOff r base o  => st.vregs r = st.vregs base + signExt32 o
  | .isStackOff r o     => st.vregs r = st.stackPtr + signExt16 o
  | .isCmp r op l rhs   => st.vregs r = if op.evalU64 (st.vregs l) (st.vregs rhs) then 1 else 0
  | .inRange r rng      => rng.contains (st.vregs r)

/-- Semantic meaning of a `MemFact` on an `IRState`. -/
def MemFact.holds (mf : MemFact) (st : IRState) : Prop :=
  match mf with
  | .loadEq r sz base o   => st.vregs r = loadBytes st.mem (st.vregs base + signExt16 o) sz
  | .stackLoadEq r sz o   => st.vregs r = loadBytes st.mem (st.stackPtr + signExt16 o) sz

/-- State satisfies every symbolic fact in `facts`. -/
def StSatisfiesSym (facts : List SymFact) (st : IRState) : Prop :=
  ∀ f ∈ facts, f.holds st

/-- State satisfies every memory fact in `mFacts`. -/
def StSatisfiesMem (mFacts : List MemFact) (st : IRState) : Prop :=
  ∀ m ∈ mFacts, m.holds st

/-- Does `fact` mention register `d`? -/
def SymFact.mentions (d : VReg) : SymFact → Bool
  | .isConst r _       => r == d
  | .isAlias r s       => r == d || s == d
  | .isAddOff r b _    => r == d || b == d
  | .isStackOff r _    => r == d
  | .isCmp r _ l rhs   => r == d || l == d || rhs == d
  | .inRange r _       => r == d

/-- Does `mf` mention register `d`? -/
def MemFact.mentions (d : VReg) : MemFact → Bool
  | .loadEq r _ b _    => r == d || b == d
  | .stackLoadEq r _ _ => r == d

/-- Kill all symbolic facts mentioning `d`. -/
def killSymReg (d : VReg) (facts : List SymFact) : List SymFact :=
  facts.filter (fun f => !f.mentions d)

/-- Kill all memory facts mentioning `d`. -/
def killMemReg (d : VReg) (mFacts : List MemFact) : List MemFact :=
  mFacts.filter (fun m => !m.mentions d)

/-- Resolve `r` through up to `fuel` `isAlias` hops in `facts`. -/
def resolveFactAlias (facts : List SymFact) : Nat → VReg → VReg
  | 0, r => r
  | n + 1, r =>
    match facts.find? (fun f => match f with | .isAlias x _ => x == r | _ => false) with
    | some (.isAlias _ src) => resolveFactAlias facts n src
    | _ => r

/-- Check whether `facts` entails `st.vregs a = st.vregs b`. -/
def factsEq (facts : List SymFact) (a b : VReg) : Bool :=
  a == b || resolveFactAlias facts 16 a == resolveFactAlias facts 16 b

/-- Check pairwise `factsEq` on two argument arrays. -/
def factsArgsEq (facts : List SymFact) (a1 a2 : Array VReg) : Bool :=
  (a1.size == a2.size) &&
  (List.zip a1.toList a2.toList).all fun (x, y) => factsEq facts x y

/-- Lookup constant value of `r` (or its alias root) in `facts`. -/
def factsConst? (facts : List SymFact) (r : VReg) : Option UInt64 :=
  let r' := resolveFactAlias facts 16 r
  match facts.find? (fun f => match f with | .isConst x _ => x == r || x == r' | _ => false) with
  | some (.isConst _ v) => some v
  | _ => none

/-- Intersect `acc` with EVERY `.inRange x rng` fact in `fs` whose `x` is `r` or `r'`
    (sound interval meet `⟨max lo, min hi⟩`; facts on other registers are skipped). -/
def meetInRangeFacts (r r' : VReg) : List SymFact → VRange → VRange
  | [], acc => acc
  | f :: rest, acc =>
    let acc' : VRange :=
      match f with
      | .inRange x rng => if x == r || x == r' then ⟨max acc.lo rng.lo, min acc.hi rng.hi⟩ else acc
      | _ => acc
    meetInRangeFacts r r' rest acc'

/-- Lookup tightest known `VRange` of `r` (or its alias root) in `facts`: `exact c` for a known
    constant, else the intersection of EVERY `inRange` fact on `r` or its alias root (`top` if none).
    E.g. after `m := d &&& 3; t := m <<< 64` is rewritten to `t := m`, `facts` holds both
    `isAlias t m` and `inRange t top`, and the meet with `inRange m [0, 3]` recovers `t ∈ [0, 3]`. -/
def factsRange (facts : List SymFact) (r : VReg) : VRange :=
  match factsConst? facts r with
  | some c => VRange.exact c
  | none => meetInRangeFacts r (resolveFactAlias facts 16 r) facts VRange.top

/-- Lookup `isAddOff` of `r` (or its alias root) in `facts`. -/
def factsAddOff? (facts : List SymFact) (r : VReg) : Option (VReg × Int32) :=
  let r' := resolveFactAlias facts 16 r
  match facts.find? (fun f => match f with | .isAddOff x _ _ => x == r || x == r' | _ => false) with
  | some (.isAddOff _ b o) => some (b, o)
  | _ => none

/-- Lookup `isStackOff` of `r` (or its alias root) in `facts`. -/
def factsStackOff? (facts : List SymFact) (r : VReg) : Option Int16 :=
  let r' := resolveFactAlias facts 16 r
  match facts.find? (fun f => match f with | .isStackOff x _ => x == r || x == r' | _ => false) with
  | some (.isStackOff _ o) => some o
  | _ => none

/-- Lookup `isCmp` of `r` (or its alias root) in `facts`. -/
def factsCmp? (facts : List SymFact) (r : VReg) : Option (CmpOp × VReg × VReg) :=
  let r' := resolveFactAlias facts 16 r
  match facts.find? (fun f => match f with | .isCmp x _ _ _ => x == r || x == r' | _ => false) with
  | some (.isCmp _ op l rhs) => some (op, l, rhs)
  | _ => none

/-- Check whether `st.vregs b1 + signExt16 o1 = st.vregs b2 + signExt16 o2`. -/
def factsAddrEq (facts : List SymFact) (b1 : VReg) (o1 : Int16) (b2 : VReg) (o2 : Int16) : Bool :=
  (factsEq facts b1 b2 && o1 == o2) ||
  match factsAddOff? facts b1 with
  | some (b0, k) => factsEq facts b0 b2 && (signExt32 k + signExt16 o1 == signExt16 o2)
  | none => false

/-- Check whether `st.vregs b + signExt16 o = st.stackPtr + signExt16 sOff`. -/
def factsStackAddrEq (facts : List SymFact) (b : VReg) (o : Int16) (sOff : Int16) : Bool :=
  match factsStackOff? facts b with
  | some so => signExt16 so + signExt16 o == signExt16 sOff
  | none => false

/-- Check whether a `binOp op d l r` can be rewritten to `s'` under `facts`. -/
def checkForwardBinOp (facts : List SymFact) (op : BinOp) (d l r : VReg) (s' : Stmt) : Bool :=
  let rl := factsRange facts l
  match s' with
  | .constImm d' cv =>
    d' == d &&
    (match factsConst? facts l, factsConst? facts r with
     | some cl, some cr => op.evalConst cl cr == some cv
     | _, some cr =>
       (cv == 0) && (
         (decide (op = .mul64) || decide (op = .and64)) && cr == 0 ||
         decide (op = .and32) && cr.toUInt32 == 0 ||
         decide (op = .mod64) && cr == 1)
     | _, none =>
       (cv == 0) && factsEq facts l r &&
         (decide (op = .sub64) || decide (op = .xor64) || decide (op = .sub32) || decide (op = .xor32)))
  | .mov d' l' =>
    d' == d && factsEq facts l' l &&
    match factsConst? facts r with
    | some cr =>
      ((decide (op = .add64) || decide (op = .sub64) || decide (op = .or64) || decide (op = .xor64)) && cr == 0) ||
      ((decide (op = .mul64) || decide (op = .div64)) && cr == 1) ||
      (decide (op = .and64) && (cr == 0xFFFFFFFFFFFFFFFF || (VRange.isLowBitMask cr && rl.hi ≤ cr.toNat))) ||
      (decide (op = .and32) && (VRange.isLowBitMask cr.toUInt32.toUInt64 && rl.hi ≤ cr.toUInt32.toNat)) ||
      ((decide (op = .lsh64) || decide (op = .rsh64) || decide (op = .arsh64)) && (cr &&& 63) == 0)
    | none => false
  | .stackAddr d' s16 =>
    d' == d && decide (op = .add64) &&
    match factsStackOff? facts l, factsConst? facts r with
    | some so, some cr => signExt16 so + cr == signExt16 s16
    | _, _ => false
  | .binImm op' d' base imm =>
    d' == d &&
    match factsConst? facts r with
    | some cr =>
      (decide (op = .add64) && decide (op' = .add64) &&
        match factsAddOff? facts l with
        | some (b0, off1) => factsEq facts base b0 && (signExt32 off1 + cr == signExt32 imm)
        | none => false) ||
      (decide (op = .sub64) && decide (op' = .add64) && factsEq facts base l && (signExt32 imm == 0 - cr)) ||
      (decide (op = .sub32) && decide (op' = .add32) && factsEq facts base l && (imm.toUInt32 == 0 - cr.toUInt32)) ||
      (decide (op = .mul64) && decide (op' = .lsh64) && factsEq facts base l &&
        match log2IfPow2 cr with | some k => decide (k < 64) && imm == Int32.ofInt k | none => false) ||
      (decide (op = .div64) && decide (op' = .rsh64) && factsEq facts base l &&
        match log2IfPow2 cr with | some k => decide (k < 64) && imm == Int32.ofInt k | none => false) ||
      (decide (op = .mod64) && decide (op' = .and64) && factsEq facts base l &&
        (log2IfPow2 cr).isSome && (signExt32 imm == cr - 1)) ||
      ((decide (op = .lsh64) || decide (op = .rsh64) || decide (op = .arsh64)) &&
        decide (op' = op) && factsEq facts base l && ((signExt32 imm &&& 63) == (cr &&& 63))) ||
      ((decide (op = .lsh32) || decide (op = .rsh32)) &&
        decide (op' = op) && factsEq facts base l && ((imm.toUInt32 &&& 31) == (cr.toUInt32 &&& 31))) ||
      (decide (op' = op) && factsEq facts base l &&
        (if op.is32 then imm.toUInt32 == cr.toUInt32 else signExt32 imm == cr))
    | none => false
  | .binOp op' d' l' r' =>
    d' == d && decide (op' = op) &&
    ((factsEq facts l' l && factsEq facts r' r) ||
     (op.isCommutative && factsEq facts l' r && factsEq facts r' l))
  | _ => false

/-- Check whether a normalized `binImm op d l imm` can be rewritten to `s'` under `facts`. -/
def checkForwardBinImmNorm (facts : List SymFact) (op : BinOp) (d l : VReg) (imm : Int32) (s' : Stmt) : Bool :=
  let rl := factsRange facts l
  let cr : UInt64 := if op.is32 then zeroExt32 imm else signExt32 imm
  match s' with
  | .constImm d' cv =>
    d' == d &&
    match factsConst? facts l with
    | some cl => op.evalConst cl cr == some cv
    | none => false
  | .mov d' src' =>
    d' == d && (
      (factsEq facts src' l && (
        (decide (op = .add64) && imm == 0) ||
        (decide (op = .and64) && VRange.isLowBitMask (signExt32 imm) && rl.hi ≤ (signExt32 imm).toNat) ||
        (decide (op = .and32) && VRange.isLowBitMask (zeroExt32 imm) && rl.hi ≤ (zeroExt32 imm).toNat))) ||
      (decide (op = .add64) &&
        match factsAddOff? facts src' with
        | some (b2, i2) =>
          (factsEq facts b2 l && signExt32 i2 == signExt32 imm) ||
          match factsAddOff? facts l with
          | some (b0, off1) => factsEq facts b2 b0 && (signExt32 off1 + signExt32 imm == signExt32 i2)
          | none => false
        | none => false))
  | .stackAddr d' s16 =>
    d' == d && decide (op = .add64) &&
    match factsStackOff? facts l with
    | some so => signExt16 so + signExt32 imm == signExt16 s16
    | none => false
  | .binImm op' d' l' imm' =>
    d' == d && decide (op' = op) && (
      (factsEq facts l' l && imm' == imm) ||
      (decide (op = .add64) &&
        match factsAddOff? facts l with
        | some (b0, off1) => factsEq facts l' b0 && (signExt32 off1 + signExt32 imm == signExt32 imm')
        | none => false))
  | _ => false

/-- Convert an `Int` to `Int32` if in `[-2^31, 2^31 - 1]`. -/
def fitsI32 (n : Int) : Option Int32 :=
  if decide (-2147483648 ≤ n && n ≤ 2147483647) then some (Int32.ofInt n) else none

/-- Normalize a `binImm` operation (shift-mask, `sub`→`add`, `VRange` ALU32→64 promotion). -/
def normBinImm (facts : List SymFact) (op0 : BinOp) (l : VReg) (imm0 : Int32) : BinOp × Int32 :=
  let imm1 := op0.maskShiftImm imm0
  let (op1, imm2) :=
    if op0 == .sub64 then
      match fitsI32 (-imm1.toInt) with
      | some negI => (.add64, negI)
      | none => (op0, imm1)
    else if op0 == .sub32 then
      match fitsI32 (-imm1.toInt) with
      | some negI => (.add32, negI)
      | none => (op0, imm1)
    else (op0, imm1)
  if decide (0 ≤ imm2.toInt) then
    match VRange.canPromoteAlu32 op1 (factsRange facts l) (VRange.exact (zeroExt32 imm2)) with
    | some op64 => (op64, imm2)
    | none => (op1, imm2)
  else (op1, imm2)

/-- Check that a single statement `s` is soundly rewritten to `s'` under `(facts, mFacts)`. -/
def checkForwardStmtPair (facts : List SymFact) (mFacts : List MemFact) (s s' : Stmt) : Bool :=
  match s with
  | .callTagWord t w lbl args =>
    match s' with
    | .callTagWord t' w' lbl' args' => t' == t && w' == w && lbl' == lbl && factsArgsEq facts args args'
    | _ => false
  | .constImm d v => decide (s' = .constImm d v)
  | .constRodata d off => decide (s' = .constRodata d off)
  | .stackAddr d off => decide (s' = .stackAddr d off)
  | .alloc d size => decide (s' = .alloc d size)
  | .mov d src =>
    match s' with
    | .mov d' src' => d' == d && factsEq facts src' src
    | _ => false
  | .neg64 d src =>
    match s' with
    | .neg64 d' src' => d' == d && factsEq facts src' src
    | _ => false
  | .binOp op0 d l r =>
    let rl := factsRange facts l
    let rr := factsRange facts r
    let op := match VRange.canPromoteAlu32 op0 rl rr with | some op64 => op64 | none => op0
    checkForwardBinOp facts op d l r s' || checkForwardBinOp facts op0 d l r s'
  | .binImm op0 d l imm0 =>
    let (op, imm) := normBinImm facts op0 l imm0
    checkForwardBinImmNorm facts op d l imm s' || checkForwardBinImmNorm facts op0 d l imm0 s'
  | .cmp op d l r =>
    match s' with
    | .constImm d' cv =>
      d' == d && (
        (match factsConst? facts l, factsConst? facts r with
         | some cl, some cr => cv == (if op.evalU64 cl cr then 1 else 0)
         | _, _ => false) ||
        (match VRange.evalCmp? op (factsRange facts l) (factsRange facts r) with
         | some b => cv == (if b then 1 else 0)
         | none => false))
    | .cmp op' d' l' r' =>
      d' == d && decide (op' = op) && factsEq facts l' l && factsEq facts r' r
    | _ => false
  | .load sz d base off =>
    match s' with
    | .load sz' d' base' off' =>
      d' == d && decide (sz' = sz) && factsAddrEq facts base off base' off'
    | .loadStack sz' d' sOff =>
      d' == d && decide (sz' = sz) && factsStackAddrEq facts base off sOff
    | .mov d' prev =>
      d' == d && mFacts.any fun mf =>
        match mf with
        | .loadEq r msz mb moff =>
          factsEq facts r prev && decide (msz = sz) && factsAddrEq facts base off mb moff
        | .stackLoadEq r msz mso =>
          factsEq facts r prev && decide (msz = sz) && factsStackAddrEq facts base off mso
    | _ => false
  | .loadStack sz d off =>
    match s' with
    | .loadStack sz' d' off' => d' == d && decide (sz' = sz) && off' == off
    | .mov d' prev =>
      d' == d && mFacts.any fun mf =>
        match mf with
        | .stackLoadEq r msz mso => factsEq facts r prev && decide (msz = sz) && mso == off
        | _ => false
    | _ => false
  | .store sz base off val =>
    match s' with
    | .store sz' base' off' val' =>
      decide (sz' = sz) && factsAddrEq facts base off base' off' && factsEq facts val' val
    | .storeImm sz' base' off' imm =>
      decide (sz' = sz) && factsAddrEq facts base off base' off' &&
      match factsConst? facts val with | some cv => cv == signExt32 imm | none => false
    | .storeStack sz' sOff val' =>
      decide (sz' = sz) && factsStackAddrEq facts base off sOff && factsEq facts val' val
    | .storeStackImm sz' sOff imm =>
      decide (sz' = sz) && factsStackAddrEq facts base off sOff &&
      match factsConst? facts val with | some cv => cv == signExt32 imm | none => false
    | _ => false
  | .storeImm sz base off imm =>
    match s' with
    | .storeImm sz' base' off' imm' =>
      decide (sz' = sz) && imm' == imm && factsAddrEq facts base off base' off'
    | .storeStackImm sz' sOff imm' =>
      decide (sz' = sz) && imm' == imm && factsStackAddrEq facts base off sOff
    | _ => false
  | .storeStack sz off val =>
    match s' with
    | .storeStack sz' off' val' =>
      decide (sz' = sz) && off' == off && factsEq facts val' val
    | .storeStackImm sz' off' imm =>
      decide (sz' = sz) && off' == off &&
      match factsConst? facts val with | some cv => cv == signExt32 imm | none => false
    | _ => false
  | .storeStackImm sz off imm =>
    decide (s' = .storeStackImm sz off imm)
  | .syscall dst? sym args =>
    match s' with
    | .syscall dst?' sym' args' =>
      decide (dst?' = dst?) && sym' == sym && factsArgsEq facts args args'
    | _ => false
  | .call dst? lbl args =>
    match s' with
    | .call dst?' lbl' args' =>
      decide (dst?' = dst?) && lbl' == lbl && factsArgsEq facts args args'
    | _ => false
  | .rodataLoad sz d idx roOff n =>
    -- lean-svm#47: only an identical lookup (same table, width and alias-equal index) matches.
    -- No range or memory fact is ever recorded for it, so it takes no part in load CSE.
    match s' with
    | .rodataLoad sz' d' idx' roOff' n' =>
      d' == d && decide (sz' = sz) && factsEq facts idx' idx && roOff' == roOff && n' == n
    | _ => false

/-- Check a single inline `sol_memset_` store chunk against a generated `Stmt`. -/
def checkMemsetChunkStmt (facts : List SymFact) (dst : VReg)
    (chunk : MemSize × Int16 × Int32) (s' : Stmt) : Bool :=
  let (msz, moff, mimm) := chunk
  match s' with
  | .storeImm sz' base' off' imm' =>
    decide (sz' = msz) && imm' == mimm && factsAddrEq facts dst moff base' off'
  | .storeStackImm sz' sOff imm' =>
    decide (sz' = msz) && imm' == mimm && factsStackAddrEq facts dst moff sOff
  | _ => false

/-- Check that a list of generated store statements matches `planMemsetStores` chunks 1-to-1. -/
def checkMemsetChunks (facts : List SymFact) (dst : VReg) :
    List (MemSize × Int16 × Int32) → List Stmt → Bool
  | [], [] => true
  | c :: cs, s' :: ss' => checkMemsetChunkStmt facts dst c s' && checkMemsetChunks facts dst cs ss'
  | _, _ => false

/-- Sound symbolic + memory fact update after executing equivalent statement pair `(s, s')`. -/
def updateFactsPair (facts : List SymFact) (mFacts : List MemFact) (s s' : Stmt) :
    List SymFact × List MemFact :=
  let facts1 := s'.defRegs.foldl (fun fs d => killSymReg d fs) facts
  let mFacts1 := s'.defRegs.foldl (fun fs d => killMemReg d fs) mFacts
  -- Extract sound facts implied by `s'` (using pre-state `facts` before killing `d`!)
  let addFrom (st : Stmt) : List SymFact :=
    match st with
    | .constImm d v => [.isConst d v, .inRange d (VRange.exact v)]
    | .stackAddr d sOff => [.isStackOff d sOff]
    | .mov d src => if d != src then [.isAlias d src] else []
    | .binOp op d l r =>
      [.inRange d (VRange.evalBinOp op (factsRange facts l) (factsRange facts r))]
    | .binImm op d l imm =>
      let rng := VRange.evalBinImm op (factsRange facts l) imm
      if op == .add64 && d != l then [.isAddOff d l imm, .inRange d rng]
      else [.inRange d rng]
    | .cmp op d l r =>
      if d != l && d != r then [.isCmp d op l r, .inRange d VRange.bool]
      else [.inRange d VRange.bool]
    | .load sz d _ _ => [.inRange d (VRange.forMemSize sz)]
    | .loadStack sz d _ => [.inRange d (VRange.forMemSize sz)]
    | _ => []
  let newFacts := addFrom s' ++ addFrom s ++ facts1
  let newMFacts :=
    match s' with
    | .load sz d base off => if d != base then .loadEq d sz base off :: mFacts1 else mFacts1
    | .loadStack sz d off => .stackLoadEq d sz off :: mFacts1
    | .store .b8 base off val => [.loadEq val .b8 base off]
    | .storeStack .b8 off val => [.stackLoadEq val .b8 off]
    | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. | .syscall .. | .call .. | .callTagWord .. | .alloc .. => []
    | _ => mFacts1
  (newFacts, newMFacts)

/-- A two-result call and return pass only with the same registers for the tag and the word. -/
example : checkForwardStmtPair [] [] (.callTagWord 0 1 "f" #[2]) (.callTagWord 0 1 "f" #[2]) = true ∧
    checkForwardStmtPair [] [] (.callTagWord 0 1 "f" #[2]) (.callTagWord 0 3 "f" #[2]) = false ∧
    checkForwardStmtPair [] [] (.callTagWord 0 1 "f" #[2]) (.callTagWord 0 1 "g" #[2]) = false ∧
    checkForwardStmtPair [] [] (.callTagWord 0 1 "f" #[2]) (.call (some 0) "f" #[2]) = false := by
  decide

/-- Check and symbolically execute a block's statement list `ss` against `ss'`,
    handling both 1-to-1 statement rewrites and inline `sol_memset_` expansion!
    Returns `some endFacts` on success. -/
def checkForwardStmts (facts : List SymFact) (mFacts : List MemFact) :
    List Stmt → List Stmt → Option (List SymFact)
  | [], [] => some facts
  | s :: rest, ss' =>
    -- Check for inline `sol_memset_` expansion first
    let tryMemset : Option (List SymFact) :=
      match s with
      | .syscall none "sol_memset_" args =>
        if args.size == 3 then
          let dst := args[0]!
          match factsConst? facts args[1]!, factsConst? facts args[2]! with
          | some cv, some clen =>
            if clen == 0 then
              checkForwardStmts facts [] rest ss'
            else
              match planMemsetStores cv.toUInt8 clen.toNat 5 with
              | some stores =>
                let k := stores.length
                if ss'.length ≥ k && checkMemsetChunks facts dst stores (ss'.take k) then
                  checkForwardStmts facts [] rest (ss'.drop k)
                else none
              | none => none
          | _, _ => none
        else none
      | _ => none
    match tryMemset with
    | some endF => some endF
    | none =>
      match ss' with
      | [] => none
      | s' :: rest' =>
        if checkForwardStmtPair facts mFacts s s' then
          let (f1, m1) := updateFactsPair facts mFacts s s'
          checkForwardStmts f1 m1 rest rest'
        else none
  | [], _ :: _ => none

/-- Helper: check `brCmp` / `brCmpImm` / `jmp` target match for a resolved binary comparison `(op, l, r)`
    with arms `(t, ta)` and `(e, ea)`. -/
def checkForwardCmpBranch (facts : List SymFact) (op : CmpOp) (l r : VReg)
    (t : BlockId) (ta : Array VReg) (e : BlockId) (ea : Array VReg) (t2 : Term) : Bool :=
  match t2 with
  | .jmp tgt a' =>
    (match factsConst? facts l, factsConst? facts r with
     | some cl, some cr =>
       if op.evalU64 cl cr then tgt == t && factsArgsEq facts ta a'
       else tgt == e && factsArgsEq facts ea a'
     | _, _ => false) ||
    (match VRange.evalCmp? op (factsRange facts l) (factsRange facts r) with
     | some b =>
       if b then tgt == t && factsArgsEq facts ta a'
       else tgt == e && factsArgsEq facts ea a'
     | none => false) ||
    (t == e && factsArgsEq facts ta ea && tgt == t && factsArgsEq facts ta a')
  | .brCmp op' l' r' t' ta' e' ea' =>
    decide (op' = op) && factsEq facts l' l && factsEq facts r' r &&
    t' == t && factsArgsEq facts ta ta' && e' == e && factsArgsEq facts ea ea'
  | .brCmpImm op' l' i32 t' ta' e' ea' =>
    t' == t && factsArgsEq facts ta ta' && e' == e && factsArgsEq facts ea ea' &&
    ((decide (op' = op) && factsEq facts l' l &&
      match factsConst? facts r with | some cr => cr == signExt32 i32 | none => false) ||
     (decide (op' = op.flip) && factsEq facts l' r &&
      match factsConst? facts l with | some cl => cl == signExt32 i32 | none => false))
  | _ => false

/-- Check that terminator `t1` is soundly rewritten to `t2` under `facts`. -/
def checkForwardTerm (facts : List SymFact) (t1 t2 : Term) : Bool :=
  match t1 with
  | .retTagWord t1 w1 =>
    match t2 with | .retTagWord t2 w2 => factsEq facts t1 t2 && factsEq facts w1 w2 | _ => false
  | .ret v1 =>
    match t2 with | .ret v2 => factsEq facts v1 v2 | _ => false
  | .unreach => decide (t2 = .unreach)
  | .jmp tgt1 a1 =>
    match t2 with | .jmp tgt2 a2 => tgt1 == tgt2 && factsArgsEq facts a1 a2 | _ => false
  | .br c t ta e ea =>
    (match t2 with
     | .br c' t' ta' e' ea' =>
       factsEq facts c c' && t' == t && factsArgsEq facts ta ta' && e' == e && factsArgsEq facts ea ea'
     | .brCmpImm .ne c' i32 t' ta' e' ea' =>
       i32 == 0 && factsEq facts c c' && t' == t && factsArgsEq facts ta ta' && e' == e && factsArgsEq facts ea ea'
     | .jmp tgt a' =>
       (match factsConst? facts c with
        | some cv =>
          if cv != 0 then tgt == t && factsArgsEq facts ta a'
          else tgt == e && factsArgsEq facts ea a'
        | none => false) ||
       (t == e && factsArgsEq facts ta ea && tgt == t && factsArgsEq facts ta a')
     | _ => false) ||
    (match factsCmp? facts c with
     | some (cop, cl, cr) => checkForwardCmpBranch facts cop cl cr t ta e ea t2
     | none => false)
  | .brCmp op l r t ta e ea =>
    checkForwardCmpBranch facts op l r t ta e ea t2
  | .brCmpImm op l imm t ta e ea =>
    (match t2 with
     | .brCmpImm op' l' imm' t' ta' e' ea' =>
       decide (op' = op) && factsEq facts l' l && imm' == imm &&
       t' == t && factsArgsEq facts ta ta' && e' == e && factsArgsEq facts ea ea'
     | .jmp tgt a' =>
       (match factsConst? facts l with
        | some cl =>
          if op.evalU64 cl (signExt32 imm) then tgt == t && factsArgsEq facts ta a'
          else tgt == e && factsArgsEq facts ea a'
        | none => false) ||
       (match VRange.evalCmp? op (factsRange facts l) (VRange.exact (signExt32 imm)) with
        | some b =>
          if b then tgt == t && factsArgsEq facts ta a'
          else tgt == e && factsArgsEq facts ea a'
        | none => false) ||
       (t == e && factsArgsEq facts ta ea && tgt == t && factsArgsEq facts ta a')
     | _ => false) ||
    (if (op == .eq || op == .ne) && imm == 0 then
       match factsCmp? facts l with
       | some (cop, a, b) =>
         let effOp := if op == .eq then cop.invert else cop
         checkForwardCmpBranch facts effOp a b t ta e ea t2
       | none => false
     else false)

/-- Substitute a `VReg` through edge parameter binding `(tbParams, args)`. -/
def substEdgeReg (tbParams args : List VReg) (r : VReg) : VReg :=
  match (tbParams.zip args).find? (fun pa => pa.1 == r) with
  | some (_, a) => a
  | none => r

/-- Check whether `endFacts` entails a single `SymFact` after substituting `tbParams ↦ args`. -/
def checkSymFactEdgeOne (endFacts : List SymFact) (tbParams args : List VReg) (fact : SymFact) : Bool :=
  let s := substEdgeReg tbParams args
  match fact with
  | .isConst r v =>
    match factsConst? endFacts (s r) with | some v' => v' == v | none => false
  | .isAlias r src =>
    factsEq endFacts (s r) (s src)
  | .isAddOff r base off =>
    match factsAddOff? endFacts (s r) with
    | some (b', o') => factsEq endFacts b' (s base) && signExt32 o' == signExt32 off
    | none => false
  | .isStackOff r off =>
    match factsStackOff? endFacts (s r) with
    | some o' => signExt16 o' == signExt16 off
    | none => false
  | .isCmp r op l rhs =>
    match factsCmp? endFacts (s r) with
    | some (op', l', rhs') =>
      decide (op' = op) && factsEq endFacts l' (s l) && factsEq endFacts rhs' (s rhs)
    | none => false
  | .inRange r rng =>
    let rr := factsRange endFacts (s r)
    decide (rng.lo ≤ rr.lo && rr.hi ≤ rng.hi)

/-- Lookup per-block symbolic facts (empty if absent). -/
def lookupSymFacts (m : List (BlockId × List SymFact)) (bid : BlockId) : List SymFact :=
  match m.find? (fun p => p.1 == bid) with
  | some (_, fs) => fs
  | none => []

/-- The facts of the table that mention one register: their numbers, or the mask of their numbers
    when there are many. -/
inductive Mentions where
  | few (ids : List Nat)
  | many (mask : Nat)
  deriving Repr, Inhabited

/-- Why a fact of an edge's target holds, when it is not inherited unchanged. -/
inductive EdgeWitness where
  /-- It is this fact of the source with the target parameters replaced. -/
  | source (id : Nat)
  /-- For an alias: the source facts that link its two registers after the replacement. With no chain
      the fact is checked against all facts at the end of the source (`checkSymFactEdgeOne`). -/
  | chain (ids : List Nat)
  deriving Repr, Inhabited

/-- The certificate of one block. A fact is named by its number in the table. -/
structure MaskBlock where
  /-- The facts that hold at the entry of the block. -/
  ids : List Nat
  /-- The same as a mask, `natMask ids`. -/
  mask : Nat
  /-- Per edge of the terminator, the facts of the target that are not inherited unchanged. -/
  edges : List (List (Nat × EdgeWitness))
  /-- Per argument of a `jmp`, the alias facts that link it to the argument that replaces it. -/
  args : List (List Nat)
  deriving Inhabited

/-- Written as `⟨…⟩`: a certificate's text is wrapped anywhere, and inside braces a line that starts
    at or left of a field's column ends the field. -/
instance : Repr MaskBlock where
  reprPrec e _ := Std.Format.bracket "⟨" (Std.Format.joinSep [repr e.ids, repr e.mask, repr e.edges, repr e.args]
    ("," ++ Std.Format.line)) "⟩"

/-- Certificate of one `forwardOpt` step: the facts of all blocks in one table, per register the facts
    that mention it, and per reached block the facts at its entry. A block is reached exactly when it has
    an entry in `blocks`, and only those are checked: that is sound because block `0` has one and every
    edge of a checked block leads to a block that has one. -/
structure ForwardMaskCert where
  table : NatTrie SymFact
  mentions : NatTrie Mentions
  blocks : NatTrie MaskBlock
  deriving Inhabited

instance : Repr ForwardMaskCert where
  reprPrec c _ := Std.Format.bracket "⟨" (Std.Format.joinSep [repr c.table, repr c.mentions, repr c.blocks]
    ("," ++ Std.Format.line)) "⟩"

def SymFact.regs : SymFact → List VReg
  | .isConst r _ => [r]
  | .isAlias r s => [r, s]
  | .isAddOff r b _ => [r, b]
  | .isStackOff r _ => [r]
  | .isCmp r _ l rhs => [r, l, rhs]
  | .inRange r _ => [r]

/-- `fact` with every register `r` replaced by `s r`. -/
def SymFact.rename (s : VReg → VReg) : SymFact → SymFact
  | .isConst r v => .isConst (s r) v
  | .isAlias r x => .isAlias (s r) (s x)
  | .isAddOff r b o => .isAddOff (s r) (s b) o
  | .isStackOff r o => .isStackOff (s r) o
  | .isCmp r o l h => .isCmp (s r) o (s l) (s h)
  | .inRange r g => .inRange (s r) g

def mentionsFact (m : NatTrie Mentions) (r i : Nat) : Bool :=
  match m.get r with
  | some (.few ids) => ids.elem i
  | some (.many k) => k.testBit i
  | none => false

/-- The mask of the facts that mention one of `regs`. -/
def killMask (m : NatTrie Mentions) (regs : List Nat) : Nat :=
  regs.foldl (fun k r => match m.get r with
    | some (.few ids) => ids.foldl (fun k i => k ||| (1 <<< i)) k
    | some (.many x) => k ||| x
    | none => k) 0

/-- `m` without the bits of `k`. -/
def maskDiff (m k : Nat) : Nat := m ^^^ (m &&& k)

def tableFacts (t : NatTrie SymFact) (ids : List Nat) : List SymFact := ids.filterMap t.get

/-- The facts at the entry of block `b`. -/
def ForwardMaskCert.entryFacts (c : ForwardMaskCert) (b : BlockId) : List SymFact :=
  match c.blocks.get b with
  | some e => tableFacts c.table e.ids
  | none => []

/-- From `r` along the alias facts `chain`, each of them still standing, one arrives at `goal`. -/
def followAlias (t : NatTrie SymFact) (standing goal : Nat) : Nat → List Nat → Bool
  | r, [] => r == goal
  | r, i :: rest =>
    standing.testBit i &&
    match t.get i with
    | some (.isAlias a b) =>
      if a == r then followAlias t standing goal b rest else b == r && followAlias t standing goal a rest
    | _ => false

/-- The arguments of a `jmp` and the arguments that replace them are equal, pair by pair. -/
def checkMaskArgs (t : NatTrie SymFact) (standing : Nat) (facts : List SymFact) :
    List VReg → List VReg → List (List Nat) → Bool
  | [], [], _ => true
  | x :: xs, y :: ys, w =>
    (match w.head?.getD [] with
     | [] => factsEq facts x y
     | chain => followAlias t standing y x chain) && checkMaskArgs t standing facts xs ys w.tail
  | _, _, _ => false

def checkMaskTerm (t : NatTrie SymFact) (standing : Nat) (facts : List SymFact)
    (args : List (List Nat)) : Term → Term → Bool
  | .jmp t1 a1, .jmp t2 a2 => t1 == t2 && checkMaskArgs t standing facts a1.toList a2.toList args
  | t1, t2 => checkForwardTerm facts t1 t2

/-- One fact of a target that is not inherited unchanged. -/
def checkMaskExtra (t : NatTrie SymFact) (standing : Nat) (endFacts : List SymFact)
    (ps args : List VReg) : Nat × EdgeWitness → Bool
  | (i, w) =>
    match t.get i with
    | none => false
    | some fact =>
      match w with
      | .source j =>
        standing.testBit j &&
        (match t.get j with
         | some g => decide (g = fact.rename (substEdgeReg ps args))
         | none => false)
      | .chain [] => checkSymFactEdgeOne endFacts ps args fact
      | .chain ids =>
        match fact with
        | .isAlias r src =>
          followAlias t standing (substEdgeReg ps args src) (substEdgeReg ps args r) ids
        | _ => false

/-- One edge. `standing` are the entry facts of the source that still hold at its end. -/
def checkMaskEdge (f : Func) (c : ForwardMaskCert) (standing : Nat) (endFacts : List SymFact)
    (tgt : BlockId) (args : Array VReg) (extra : List (Nat × EdgeWitness)) : Bool :=
  match findBlock? f.blocks.toList tgt, c.blocks.get tgt with
  | some tb, some tc =>
    listNoDup tb.params.toList &&
    (tb.params.size == args.size) &&
    (tc.mask &&& (maskDiff standing (killMask c.mentions tb.params.toList) ||| natMask (extra.map (·.1)))
      == tc.mask) &&
    extra.all (checkMaskExtra c.table standing endFacts tb.params.toList args.toList)
  | _, _ => false

def checkMaskEdges (f : Func) (c : ForwardMaskCert) (standing : Nat) (endFacts : List SymFact) :
    List (BlockId × Array VReg) → List (List (Nat × EdgeWitness)) → Bool
  | [], [] => true
  | (tgt, args) :: es, extra :: xs =>
    checkMaskEdge f c standing endFacts tgt args extra && checkMaskEdges f c standing endFacts es xs
  | _, _ => false

def checkMaskBlock (f : Func) (c : ForwardMaskCert) (b b' : Block) : Bool :=
  (b.id == b'.id) &&
  sameArr b.params b'.params &&
  match c.blocks.get b.id with
    | none => true
    | some e =>
      (e.mask == natMask e.ids) &&
      match checkForwardStmts (tableFacts c.table e.ids) [] b.stmts.toList b'.stmts.toList with
      | none => false
      | some endFacts =>
        let standing := maskDiff e.mask (killMask c.mentions (b'.stmts.toList.flatMap Stmt.defRegs))
        checkMaskTerm c.table standing endFacts e.args b.term b'.term &&
        checkMaskEdges f c standing endFacts b'.term.edges e.edges

/-- What is checked once per step, apart from the table. -/
def checkForwardMaskHead (f f' : Func) (c : ForwardMaskCert) : Bool :=
  (f.params == f'.params) &&
  (f.blocks.size == f'.blocks.size) &&
  (c.blocks.get 0).isSome &&
  (c.entryFacts 0).isEmpty

/-- Every fact of the table stands among the facts of every register that it mentions. -/
def checkForwardMaskTable (c : ForwardMaskCert) : Bool :=
  c.table.all (fun i fact => fact.regs.all fun r => mentionsFact c.mentions r i) 0 1

/-- The blocks `first` to `first + count`. -/
def checkForwardMaskBlocks (f f' : Func) (c : ForwardMaskCert) (first count : Nat) : Bool :=
  (((f.blocks.toList.zip f'.blocks.toList).drop first).take count).all fun p => checkMaskBlock f c p.1 p.2

/-- Translation validator for `Optimize.forwardOptPass`. A large step is proved in pieces:
    `checkForwardMaskStep_of_pieces`. -/
def checkForwardMaskStep (f f' : Func) (c : ForwardMaskCert) : Bool :=
  checkForwardMaskHead f f' c && checkForwardMaskTable c &&
  (f.blocks.toList.zip f'.blocks.toList).all fun p => checkMaskBlock f c p.1 p.2

theorem checkForwardMaskBlocks_add (f f' : Func) (c : ForwardMaskCert) (k a b : Nat)
    (h1 : checkForwardMaskBlocks f f' c k a = true)
    (h2 : checkForwardMaskBlocks f f' c (k + a) b = true) :
    checkForwardMaskBlocks f f' c k (a + b) = true := by
  unfold checkForwardMaskBlocks at h1 h2 ⊢
  rw [List.take_add, List.all_append, Bool.and_eq_true, List.drop_drop]
  exact ⟨h1, h2⟩

theorem checkForwardMaskStep_of_pieces (f f' : Func) (c : ForwardMaskCert) (n : Nat)
    (hSize : f.blocks.size = n)
    (hHead : checkForwardMaskHead f f' c = true) (hTable : checkForwardMaskTable c = true)
    (hBlocks : checkForwardMaskBlocks f f' c 0 n = true) :
    checkForwardMaskStep f f' c = true := by
  subst hSize
  unfold checkForwardMaskStep
  rw [hHead, hTable]
  unfold checkForwardMaskBlocks at hBlocks
  rw [List.drop_zero, List.take_of_length_le] at hBlocks
  · exact hBlocks
  · rw [List.length_zip, Array.length_toList]; exact Nat.min_le_left ..

/-! ### Soundness Lemmas for `SymFact`, `MemFact`, and `checkForwardMaskStep` -/

private theorem resolveFactAlias_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) :
    ∀ fuel r, st.vregs (resolveFactAlias facts fuel r) = st.vregs r := by
  intro fuel
  induction fuel with
  | zero => intro r; rfl
  | succ n ih =>
    intro r
    unfold resolveFactAlias
    cases hF : facts.find? (fun f => match f with | .isAlias x _ => x == r | _ => false) with
    | none => rfl
    | some fact =>
      cases fact with
      | isAlias x src =>
        have hMem : SymFact.isAlias x src ∈ facts := List.mem_of_find?_eq_some hF
        have hCond := List.find?_some hF
        have hxEq : x = r := beq_iff_eq.mp hCond
        have hHold : st.vregs x = st.vregs src := hSat _ hMem
        rw [ih src, ← hHold, hxEq]
      | isConst _ _ | isAddOff _ _ _ | isStackOff _ _ | isCmp _ _ _ _ | inRange _ _ => rfl

private theorem factsEq_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (a b : VReg) (h : factsEq facts a b = true) :
    st.vregs a = st.vregs b := by
  unfold factsEq at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hR
  · rfl
  · rw [← resolveFactAlias_sound facts st hSat 16 a, ← resolveFactAlias_sound facts st hSat 16 b, hR]

private theorem factsArgsEq_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (a1 a2 : Array VReg) (h : factsArgsEq facts a1 a2 = true) :
    a1.size = a2.size ∧ a1.toList.map st.vregs = a2.toList.map st.vregs := by
  unfold factsArgsEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hSz, hZip⟩
  refine ⟨hSz, ?_⟩
  have hLen : a1.toList.length = a2.toList.length := by simpa using hSz
  generalize a1.toList = l1 at hLen hZip ⊢
  generalize a2.toList = l2 at hLen hZip ⊢
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at hLen
  | cons x xs ih =>
    cases l2 with
    | nil => simp at hLen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [List.map_cons]
      congr 1
      · exact factsEq_sound facts st hSat x y (hZip (x, y) (List.mem_cons_self ..))
      · exact ih ys hLen (fun p hp => hZip p (List.mem_cons_of_mem _ hp))

private theorem factsConst_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (r : VReg) (v : UInt64) (h : factsConst? facts r = some v) :
    st.vregs r = v := by
  unfold factsConst? at h
  dsimp only at h
  cases hF : facts.find? (fun f => match f with | .isConst x _ => x == r || x == resolveFactAlias facts 16 r | _ => false) with
  | none => rw [hF] at h; cases h
  | some fact =>
    rw [hF] at h
    cases fact with
    | isConst x v0 =>
      cases h
      have hMem : SymFact.isConst x v ∈ facts := List.mem_of_find?_eq_some hF
      have hCond := List.find?_some hF
      simp only [Bool.or_eq_true, beq_iff_eq] at hCond
      have hHold : st.vregs x = v := hSat _ hMem
      rcases hCond with rfl | hAl
      · exact hHold
      · rw [← resolveFactAlias_sound facts st hSat 16 r, ← hAl, hHold]
    | _ => cases h

/-- Every accumulator step of `meetInRangeFacts` preserves `st.vregs r ∈ acc` whenever all facts
    hold and `st.vregs r' = st.vregs r` (so `.inRange r' rng` also bounds `st.vregs r`). -/
private theorem meetInRangeFacts_sound (st : IRState) (r r' : VReg)
    (hR' : st.vregs r' = st.vregs r) :
    ∀ (fs : List SymFact), StSatisfiesSym fs st → ∀ (acc : VRange), acc.contains (st.vregs r) →
      (meetInRangeFacts r r' fs acc).contains (st.vregs r)
  | [], _, _, hAcc => hAcc
  | f :: rest, hSat, acc, hAcc => by
    unfold meetInRangeFacts
    refine meetInRangeFacts_sound st r r' hR' rest (fun g hg => hSat g (List.mem_cons_of_mem _ hg)) _ ?_
    cases f with
    | inRange x rng =>
      dsimp only
      split
      · next hx =>
        have hHold : rng.contains (st.vregs x) := hSat _ (List.mem_cons_self ..)
        have hxr : st.vregs x = st.vregs r := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hx
          rcases hx with rfl | rfl
          · rfl
          · exact hR'
        rw [hxr] at hHold
        exact ⟨Nat.max_le.mpr ⟨hAcc.1, hHold.1⟩, Nat.le_min.mpr ⟨hAcc.2, hHold.2⟩⟩
      · exact hAcc
    | isConst _ _ | isAlias _ _ | isAddOff _ _ _ | isStackOff _ _ | isCmp _ _ _ _ => exact hAcc

private theorem factsRange_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (r : VReg) :
    (factsRange facts r).contains (st.vregs r) := by
  unfold factsRange
  cases hC : factsConst? facts r with
  | some c =>
    have hEq := factsConst_sound facts st hSat r c hC
    rw [hEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | none =>
    exact meetInRangeFacts_sound st r (resolveFactAlias facts 16 r)
      (resolveFactAlias_sound facts st hSat 16 r) facts hSat VRange.top
      ⟨Nat.zero_le _, Nat.le_pred_of_lt (st.vregs r).toNat_lt⟩

private theorem factsAddOff_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (r base : VReg) (off : Int32)
    (h : factsAddOff? facts r = some (base, off)) :
    st.vregs r = st.vregs base + signExt32 off := by
  unfold factsAddOff? at h; dsimp only at h
  cases hF : facts.find? (fun f => match f with | .isAddOff x _ _ => x == r || x == resolveFactAlias facts 16 r | _ => false) with
  | none => rw [hF] at h; cases h
  | some fact =>
    rw [hF] at h
    cases fact with
    | isAddOff x b o =>
      cases h
      have hMem : SymFact.isAddOff x base off ∈ facts := List.mem_of_find?_eq_some hF
      have hCond := List.find?_some hF
      simp only [Bool.or_eq_true, beq_iff_eq] at hCond
      have hHold : st.vregs x = st.vregs base + signExt32 off := hSat _ hMem
      rcases hCond with rfl | hAl
      · exact hHold
      · rw [← resolveFactAlias_sound facts st hSat 16 r, ← hAl, hHold]
    | _ => cases h

private theorem factsStackOff_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (r : VReg) (off : Int16)
    (h : factsStackOff? facts r = some off) :
    st.vregs r = st.stackPtr + signExt16 off := by
  unfold factsStackOff? at h; dsimp only at h
  cases hF : facts.find? (fun f => match f with | .isStackOff x _ => x == r || x == resolveFactAlias facts 16 r | _ => false) with
  | none => rw [hF] at h; cases h
  | some fact =>
    rw [hF] at h
    cases fact with
    | isStackOff x o =>
      cases h
      have hMem : SymFact.isStackOff x off ∈ facts := List.mem_of_find?_eq_some hF
      have hCond := List.find?_some hF
      simp only [Bool.or_eq_true, beq_iff_eq] at hCond
      have hHold : st.vregs x = st.stackPtr + signExt16 off := hSat _ hMem
      rcases hCond with rfl | hAl
      · exact hHold
      · rw [← resolveFactAlias_sound facts st hSat 16 r, ← hAl, hHold]
    | _ => cases h

private theorem factsCmp_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (r : VReg) (op : CmpOp) (l rhs : VReg)
    (h : factsCmp? facts r = some (op, l, rhs)) :
    st.vregs r = if op.evalU64 (st.vregs l) (st.vregs rhs) then 1 else 0 := by
  unfold factsCmp? at h; dsimp only at h
  cases hF : facts.find? (fun f => match f with | .isCmp x _ _ _ => x == r || x == resolveFactAlias facts 16 r | _ => false) with
  | none => rw [hF] at h; cases h
  | some fact =>
    rw [hF] at h
    cases fact with
    | isCmp x op0 l0 r0 =>
      cases h
      have hMem : SymFact.isCmp x op l rhs ∈ facts := List.mem_of_find?_eq_some hF
      have hCond := List.find?_some hF
      simp only [Bool.or_eq_true, beq_iff_eq] at hCond
      have hHold : st.vregs x = if op.evalU64 (st.vregs l) (st.vregs rhs) then 1 else 0 := hSat _ hMem
      rcases hCond with rfl | hAl
      · exact hHold
      · rw [← resolveFactAlias_sound facts st hSat 16 r, ← hAl, hHold]
    | _ => cases h

private theorem factsAddrEq_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (b1 : VReg) (o1 : Int16) (b2 : VReg) (o2 : Int16)
    (h : factsAddrEq facts b1 o1 b2 o2 = true) :
    st.vregs b1 + signExt16 o1 = st.vregs b2 + signExt16 o2 := by
  unfold factsAddrEq at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hB, rfl⟩ | hAdd
  · rw [factsEq_sound facts st hSat b1 b2 hB]
  · cases hAO : factsAddOff? facts b1 with
    | none => rw [hAO] at hAdd; cases hAdd
    | some p =>
      rcases p with ⟨b0, k⟩
      rw [hAO] at hAdd
      simp only [Bool.and_eq_true, beq_iff_eq] at hAdd
      have hb1 := factsAddOff_sound facts st hSat b1 b0 k hAO
      have hb0 := factsEq_sound facts st hSat b0 b2 hAdd.1
      rw [hb1, hb0, UInt64.add_assoc, hAdd.2]

private theorem factsStackAddrEq_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (b : VReg) (o sOff : Int16)
    (h : factsStackAddrEq facts b o sOff = true) :
    st.vregs b + signExt16 o = st.stackPtr + signExt16 sOff := by
  unfold factsStackAddrEq at h
  cases hSO : factsStackOff? facts b with
  | none => rw [hSO] at h; cases h
  | some so =>
    rw [hSO] at h
    have hb := factsStackOff_sound facts st hSat b so hSO
    rw [hb, UInt64.add_assoc, beq_iff_eq.mp h]

private theorem binOp_beq_decide (a b : BinOp) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem checkForwardBinOp_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (op : BinOp) (d l r : VReg) (s' : Stmt)
    (h : checkForwardBinOp facts op d l r s' = true) :
    evalIRStmt (.binOp op d l r) st = evalIRStmt s' st := by
  unfold checkForwardBinOp at h
  have hRL := factsRange_sound facts st hSat l
  cases s' with
  | constImm d' cv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hBody⟩
    cases hCL : factsConst? facts l with
    | some cl =>
      rw [hCL] at hBody
      have hLv := factsConst_sound facts st hSat l cl hCL
      cases hCR : factsConst? facts r with
      | some cr =>
        rw [hCR] at hBody
        have hRv := factsConst_sound facts st hSat r cr hCR
        have hEC : op.evalConst cl cr = some cv := beq_iff_eq.mp hBody
        have ⟨hVal, hNe64, hNe32⟩ := BinOp.evalConst_sound op cl cr cv hEC
        unfold evalIRStmt; dsimp only; rw [hLv, hRv]
        have h1 : ((op == .div64 || op == .mod64) && cr == 0) = false := by
          cases op <;> simp only [binOp_beq_decide] at hNe64 ⊢ <;> try rfl
          · exact beq_false_of_ne (hNe64 (by decide))
          · exact beq_false_of_ne (hNe64 (by decide))
        have h2 : ((op == .div32 || op == .mod32) && cr.toUInt32 == 0) = false := by
          cases op <;> simp only [binOp_beq_decide] at hNe32 ⊢ <;> try rfl
          · exact beq_false_of_ne (hNe32 (by decide))
          · exact beq_false_of_ne (hNe32 (by decide))
        rw [h1, h2]; simp [hVal]
      | none =>
        rw [hCR] at hBody
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hBody
        rcases hBody with ⟨⟨rfl, hLR⟩, hOp⟩
        have hEqLR := factsEq_sound facts st hSat l r hLR
        rcases hOp with ((rfl | rfl) | rfl) | rfl
        · unfold evalIRStmt; dsimp only; rw [hEqLR]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
        · unfold evalIRStmt; dsimp only; rw [hEqLR]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, UInt64.xor_self]
        · unfold evalIRStmt; dsimp only; rw [hEqLR]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32]
        · unfold evalIRStmt; dsimp only; rw [hEqLR]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, UInt32.xor_self]
    | none =>
      rw [hCL] at hBody
      cases hCR : factsConst? facts r with
      | some cr =>
        rw [hCR] at hBody
        have hRv := factsConst_sound facts st hSat r cr hCR
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hBody
        rcases hBody with ⟨rfl, hCase⟩
        rcases hCase with (⟨rfl | rfl, rfl⟩ | ⟨rfl, hCr32⟩) | ⟨rfl, rfl⟩
        · unfold evalIRStmt; dsimp only; rw [hRv]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
        · unfold evalIRStmt; dsimp only; rw [hRv]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
        · unfold evalIRStmt; dsimp only; rw [hRv]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, hCr32]
        · unfold evalIRStmt; dsimp only; rw [hRv]
          have hMod1 : st.vregs l % 1 = 0 := UInt64.toNat_inj.mp (by simp)
          simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hMod1]
      | none =>
        rw [hCR] at hBody
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hBody
        rcases hBody with ⟨⟨rfl, hLR⟩, hOp⟩
        have hEqLR := factsEq_sound facts st hSat l r hLR
        rcases hOp with ((rfl | rfl) | rfl) | rfl
        · unfold evalIRStmt; dsimp only; rw [hEqLR]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
        · unfold evalIRStmt; dsimp only; rw [hEqLR]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, UInt64.xor_self]
        · unfold evalIRStmt; dsimp only; rw [hEqLR]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32]
        · unfold evalIRStmt; dsimp only; rw [hEqLR]; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, UInt32.xor_self]
  | mov d' l' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, hLL'⟩, hBody⟩
    have hEqL := factsEq_sound facts st hSat l' l hLL'
    cases hCR : factsConst? facts r with
    | none => rw [hCR] at hBody; cases hBody
    | some cr =>
      rw [hCR] at hBody
      have hRv := factsConst_sound facts st hSat r cr hCR
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBody
      unfold evalIRStmt; dsimp only; rw [hRv, hEqL]
      rcases hBody with (((⟨((rfl | rfl) | rfl) | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) | ⟨rfl, hMask64⟩) | ⟨rfl, hMask32, hLe32⟩) | ⟨(rfl | rfl) | rfl, hSh0⟩
      · simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
      · simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
      · simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
      · simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
      · simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
      · have hDiv1 : st.vregs l / 1 = st.vregs l := UInt64.toNat_inj.mp (by simp)
        simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hDiv1]
      · rcases hMask64 with rfl | ⟨hM, hLe⟩
        · have hAll : st.vregs l &&& 0xFFFFFFFFFFFFFFFF = st.vregs l :=
            UInt64.toBitVec_inj.mp (by rw [UInt64.toBitVec_and]; exact BitVec.and_allOnes)
          simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hAll]
        · have hNoop := (VRange.lowBitMask_noop_sound (st.vregs l) cr hM (Nat.le_trans hRL.2 hLe)).1
          simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hNoop]
      · have hLeVal : (st.vregs l).toNat ≤ cr.toUInt32.toUInt64.toNat := by
          rw [UInt32.toNat_toUInt64]; exact Nat.le_trans hRL.2 hLe32
        have hNoop := (VRange.lowBitMask_noop_sound (st.vregs l) cr.toUInt32.toUInt64 hMask32 hLeVal).2 (by
          rw [UInt32.toNat_toUInt64]; unfold VRange.u32Max; have := cr.toUInt32.toNat_lt; omega)
        have hTo32 : cr.toUInt32.toUInt64.toUInt32 = cr.toUInt32 :=
          UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt cr.toUInt32.toNat_lt])
        rw [hTo32] at hNoop
        simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, hNoop]
      · simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hSh0]
      · simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hSh0]
      · simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hSh0]
  | stackAddr d' s16 =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hBody⟩
    cases hSO : factsStackOff? facts l with
    | none => rw [hSO] at hBody; cases hBody
    | some so =>
      rw [hSO] at hBody
      cases hCR : factsConst? facts r with
      | none => rw [hCR] at hBody; cases hBody
      | some cr =>
        rw [hCR] at hBody
        have hLv := factsStackOff_sound facts st hSat l so hSO
        have hRv := factsConst_sound facts st hSat r cr hCR
        unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hLv, hRv, UInt64.add_assoc, beq_iff_eq.mp hBody]
  | binImm op' d' base imm =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hBody⟩
    cases hCR : factsConst? facts r with
    | none => rw [hCR] at hBody; cases hBody
    | some cr =>
      rw [hCR] at hBody
      have hRv := factsConst_sound facts st hSat r cr hCR
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBody
      rcases hBody with (((((((⟨⟨rfl, rfl⟩, hAO⟩ | ⟨⟨⟨rfl, rfl⟩, hB⟩, hNeg⟩) | ⟨⟨⟨rfl, rfl⟩, hB⟩, hNeg32⟩)
        | ⟨⟨⟨rfl, rfl⟩, hB⟩, hLogM⟩) | ⟨⟨⟨rfl, rfl⟩, hB⟩, hLogD⟩) | ⟨⟨⟨⟨rfl, rfl⟩, hB⟩, hLogMod⟩, hMask⟩)
        | ⟨⟨⟨hShOp, rfl⟩, hB⟩, hSh64⟩) | ⟨⟨⟨hSh32Op, rfl⟩, hB⟩, hSh32⟩) | ⟨⟨rfl, hB⟩, hGen⟩
      · cases hF : factsAddOff? facts l with
        | none => rw [hF] at hAO; cases hAO
        | some p =>
          rcases p with ⟨b0, off1⟩; rw [hF] at hAO
          simp only [Bool.and_eq_true, beq_iff_eq] at hAO
          have hLv := factsAddOff_sound facts st hSat l b0 off1 hF
          have hBv := factsEq_sound facts st hSat base b0 hAO.1
          unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hLv, hBv, hRv, UInt64.add_assoc, hAO.2]
      · have hBv := factsEq_sound facts st hSat base l hB
        unfold evalIRStmt; dsimp only; simp only [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hRv, hBv, hNeg]
        have hSub : st.vregs l - cr = st.vregs l + (0 - cr) := UInt64.toBitVec_inj.mp (by
          rw [UInt64.toBitVec_sub, UInt64.toBitVec_add, UInt64.toBitVec_sub]; simp [BitVec.sub_eq_add_neg])
        simp [hSub]
      · have hBv := factsEq_sound facts st hSat base l hB
        unfold evalIRStmt; dsimp only; simp only [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu32, hRv, hBv]
        have hZ : (zeroExt32 imm).toUInt32 = 0 - cr.toUInt32 := by
          unfold zeroExt32; simpa using hNeg32
        have hSub : (st.vregs l).toUInt32 - cr.toUInt32 = (st.vregs l).toUInt32 + (0 - cr.toUInt32) :=
          UInt32.toBitVec_inj.mp (by rw [UInt32.toBitVec_sub, UInt32.toBitVec_add, UInt32.toBitVec_sub]; simp [BitVec.sub_eq_add_neg])
        simp [hZ, hSub]
      · have hBv := factsEq_sound facts st hSat base l hB
        cases hLog : log2IfPow2 cr with
        | none => rw [hLog] at hLogM; cases hLogM
        | some k =>
          rw [hLog] at hLogM
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLogM
          rcases hLogM with ⟨hkLt, hImm⟩
          have hSe : signExt32 (Int32.ofInt k) = k.toUInt64 := by
            unfold signExt32
            have h32 : (Int32.ofInt k).toInt = (k : Int) := by
              rw [Int32.toInt_ofInt, Int.bmod_def, show Int32.size = 4294967296 from rfl]; omega
            rw [h32]; rfl
          have hMul := Proofs.mul64_pow2_eq_lsh64 (st.vregs l) cr k hLog
          unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hRv, hBv, hImm, hSe, hMul]
      · have hBv := factsEq_sound facts st hSat base l hB
        cases hLog : log2IfPow2 cr with
        | none => rw [hLog] at hLogD; cases hLogD
        | some k =>
          rw [hLog] at hLogD
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLogD
          rcases hLogD with ⟨hkLt, hImm⟩
          have hCrNe : cr ≠ 0 := fun hz => by subst hz; simp [log2IfPow2] at hLog
          have hSe : signExt32 (Int32.ofInt k) = k.toUInt64 := by
            unfold signExt32
            have h32 : (Int32.ofInt k).toInt = (k : Int) := by
              rw [Int32.toInt_ofInt, Int.bmod_def, show Int32.size = 4294967296 from rfl]; omega
            rw [h32]; rfl
          have hDiv := Proofs.div64_pow2_eq_rsh64 (st.vregs l) cr k hLog
          unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hRv, hBv, hImm, hSe, beq_false_of_ne hCrNe, hDiv]
      · have hBv := factsEq_sound facts st hSat base l hB
        rcases Option.isSome_iff_exists.mp hLogMod with ⟨k, hLog⟩
        have hCrNe : cr ≠ 0 := fun hz => by subst hz; simp [log2IfPow2] at hLog
        have hMod := Proofs.mod64_pow2_eq_and64 (st.vregs l) cr k hLog
        unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hRv, hBv, hMask, beq_false_of_ne hCrNe, hMod]
      · have hBv := factsEq_sound facts st hSat base l hB
        rcases hShOp with (rfl | rfl) | rfl
        · unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hRv, hBv, hSh64]
        · unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hRv, hBv, hSh64]
        · unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hRv, hBv, hSh64]
      · have hBv := factsEq_sound facts st hSat base l hB
        have hZ : (zeroExt32 imm).toUInt32 = imm.toUInt32 := by
          unfold zeroExt32
          exact UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt imm.toUInt32.toNat_lt])
        rcases hSh32Op with rfl | rfl
        · unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu32, hRv, hBv, hZ, hSh32]
        · unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinOp, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu32, hRv, hBv, hZ, hSh32]
      · have hBv := factsEq_sound facts st hSat base l hB
        unfold evalIRStmt; dsimp only; rw [hRv, hBv]
        cases h32 : op'.is32 with
        | true =>
          rw [h32] at hGen; simp only [↓reduceIte] at hGen
          have hU : imm.toUInt32 = cr.toUInt32 := beq_iff_eq.mp hGen
          have hNot64 : (op' == .div64 || op' == .mod64) = false := by
            cases op' <;> simp [binOp_beq_decide, BinOp.is32] at h32 ⊢
          have hZ : (zeroExt32 imm).toUInt32 = cr.toUInt32 := by
            unfold zeroExt32
            rw [← hU]
            exact UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt imm.toUInt32.toNat_lt])
          simp [hNot64, hU, evalBinOp, evalBinImm, h32, evalAlu32, hZ]
        | false =>
          rw [h32] at hGen; simp only [Bool.false_eq_true, ↓reduceIte] at hGen
          have hS : signExt32 imm = cr := beq_iff_eq.mp hGen
          have hNot32 : (op' == .div32 || op' == .mod32) = false := by
            cases op' <;> simp [binOp_beq_decide, BinOp.is32] at h32 ⊢
          simp [hNot32, hS, evalBinOp, evalBinImm, h32]
  | binOp op' d' l' r' =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨hL, hR⟩ | ⟨⟨hComm, hL⟩, hR⟩⟩
    · unfold evalIRStmt; dsimp only
      rw [factsEq_sound facts st hSat l' l hL, factsEq_sound facts st hSat r' r hR]
    · unfold evalIRStmt; dsimp only
      rw [factsEq_sound facts st hSat l' r hL, factsEq_sound facts st hSat r' l hR]
      have hNotTrap : (op' == .div64 || op' == .mod64) = false ∧ (op' == .div32 || op' == .mod32) = false := by
        cases op' <;> simp [binOp_beq_decide, BinOp.isCommutative] at hComm ⊢
      simp only [hNotTrap.1, hNotTrap.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [BinOp.isCommutative_sound op' hComm (st.vregs l) (st.vregs r)]
  | _ => cases h

private theorem normBinImm_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (op0 : BinOp) (d l : VReg) (imm0 : Int32) :
    let (op, imm) := normBinImm facts op0 l imm0
    evalIRStmt (.binImm op0 d l imm0) st = evalIRStmt (.binImm op d l imm) st := by
  unfold normBinImm; dsimp only
  have hStep1 : evalIRStmt (.binImm op0 d l imm0) st =
      evalIRStmt (.binImm op0 d l (op0.maskShiftImm imm0)) st := by
    have hVal := (BinOp.maskShiftImm_sound op0 (st.vregs l) imm0).1
    have hTrap : ((op0 == .div64 || op0 == .mod64) && signExt32 (op0.maskShiftImm imm0) == 0) =
                 ((op0 == .div64 || op0 == .mod64) && signExt32 imm0 == 0) ∧
                 ((op0 == .div32 || op0 == .mod32) && (op0.maskShiftImm imm0).toUInt32 == 0) =
                 ((op0 == .div32 || op0 == .mod32) && imm0.toUInt32 == 0) := by
      cases op0 <;> simp [binOp_beq_decide, BinOp.maskShiftImm]
    unfold evalIRStmt; dsimp only; rw [hTrap.1, hTrap.2, hVal]
  rw [hStep1]
  let imm1 := op0.maskShiftImm imm0
  have hFitsNeg : ∀ (x : Int32) (negI : Int32), fitsI32 (-x.toInt) = some negI →
      x.toInt ≠ -2147483648 ∧ negI = Int32.ofInt (-x.toInt) := by
    intro x negI hf
    unfold fitsI32 at hf
    split at hf
    · rename_i hB; cases hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
      exact ⟨by omega, rfl⟩
    · cases hf
  have hStep2 : ∀ (op1 : BinOp) (imm2 : Int32),
      (op1, imm2) = (if op0 == .sub64 then
                       match fitsI32 (-imm1.toInt) with | some negI => (.add64, negI) | none => (op0, imm1)
                     else if op0 == .sub32 then
                       match fitsI32 (-imm1.toInt) with | some negI => (.add32, negI) | none => (op0, imm1)
                     else (op0, imm1)) →
      evalIRStmt (.binImm op0 d l imm1) st = evalIRStmt (.binImm op1 d l imm2) st := by
    intro op1 imm2 hEq
    by_cases hSub64 : op0 == .sub64
    · have hOp : op0 = .sub64 := by cases op0 <;> simp [binOp_beq_decide] at hSub64 ⊢
      subst hOp
      simp only [binOp_beq_decide, decide_true, ↓reduceIte] at hEq
      cases hF : fitsI32 (-imm1.toInt) with
      | none => rw [hF] at hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; rfl
      | some negI =>
        rw [hF] at hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have ⟨hneMin, hNeg⟩ := hFitsNeg imm1 imm2 hF
        rw [hNeg]; unfold evalIRStmt; dsimp only
        rw [(subImm_to_addImm_sound (st.vregs l) imm1 hneMin).1]
        simp [binOp_beq_decide]
    · by_cases hSub32 : op0 == .sub32
      · have hOp : op0 = .sub32 := by cases op0 <;> simp [binOp_beq_decide] at hSub32 ⊢
        subst hOp
        simp only [binOp_beq_decide, decide_true, ↓reduceIte] at hEq
        cases hF : fitsI32 (-imm1.toInt) with
        | none => rw [hF] at hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; rfl
        | some negI =>
          rw [hF] at hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          have ⟨hneMin, hNeg⟩ := hFitsNeg imm1 imm2 hF
          rw [hNeg]; unfold evalIRStmt; dsimp only
          rw [(subImm_to_addImm_sound (st.vregs l) imm1 hneMin).2]
          simp [binOp_beq_decide]
      · simp only [hSub64, hSub32] at hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; rfl
  let p1 := if op0 == .sub64 then
              match fitsI32 (-imm1.toInt) with | some negI => (.add64, negI) | none => (op0, imm1)
            else if op0 == .sub32 then
              match fitsI32 (-imm1.toInt) with | some negI => (.add32, negI) | none => (op0, imm1)
            else (op0, imm1)
  have hStep3 : evalIRStmt (.binImm p1.1 d l p1.2) st =
      evalIRStmt (.binImm
        (if decide (0 ≤ p1.2.toInt) = true then
           match VRange.canPromoteAlu32 p1.1 (factsRange facts l) (VRange.exact (zeroExt32 p1.2)) with
           | some op64 => op64
           | none => p1.1
         else p1.1) d l p1.2) st := by
    by_cases hNN : decide (0 ≤ p1.2.toInt) = true
    · simp only [hNN, ↓reduceIte]
      have hNonNeg : 0 ≤ p1.2.toInt := decide_eq_true_eq.mp hNN
      cases hP : VRange.canPromoteAlu32 p1.1 (factsRange facts l) (VRange.exact (zeroExt32 p1.2)) with
      | none => rfl
      | some op64 =>
        have hRL := factsRange_sound facts st hSat l
        have hVal := VRange.canPromoteAlu32_imm_sound p1.1 op64 (factsRange facts l) (st.vregs l) p1.2 hNonNeg hP hRL
        have hNotTrap : (p1.1 == .div64 || p1.1 == .mod64) = false ∧ (p1.1 == .div32 || p1.1 == .mod32) = false ∧
                        (op64 == .div64 || op64 == .mod64) = false ∧ (op64 == .div32 || op64 == .mod32) = false := by
          cases hOp : p1.1 <;> rw [hOp] at hP <;> simp [VRange.canPromoteAlu32] at hP <;>
            rcases hP with ⟨_, rfl⟩ <;> simp [binOp_beq_decide]
        unfold evalIRStmt; dsimp only
        simp only [hNotTrap.1, hNotTrap.2.1, hNotTrap.2.2.1, hNotTrap.2.2.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hVal]
    · simp [hNN]
  have hFinal : (if decide (0 ≤ p1.2.toInt) = true then
      match VRange.canPromoteAlu32 p1.1 (factsRange facts l) (VRange.exact (zeroExt32 p1.2)) with
      | some op64 => (op64, p1.2)
      | none => (p1.1, p1.2)
    else (p1.1, p1.2)) =
    ((if decide (0 ≤ p1.2.toInt) = true then
      match VRange.canPromoteAlu32 p1.1 (factsRange facts l) (VRange.exact (zeroExt32 p1.2)) with
      | some op64 => op64
      | none => p1.1
    else p1.1), p1.2) := by
    by_cases hNN : decide (0 ≤ p1.2.toInt) = true <;> simp [hNN]
    cases VRange.canPromoteAlu32 p1.1 (factsRange facts l) (VRange.exact (zeroExt32 p1.2)) <;> rfl
  change evalIRStmt (.binImm op0 d l imm1) st =
    evalIRStmt (.binImm
      (if decide (0 ≤ p1.2.toInt) = true then
         match VRange.canPromoteAlu32 p1.1 (factsRange facts l) (VRange.exact (zeroExt32 p1.2)) with
         | some op64 => (op64, p1.2)
         | none => (p1.1, p1.2)
       else (p1.1, p1.2)).1 d l
      (if decide (0 ≤ p1.2.toInt) = true then
         match VRange.canPromoteAlu32 p1.1 (factsRange facts l) (VRange.exact (zeroExt32 p1.2)) with
         | some op64 => (op64, p1.2)
         | none => (p1.1, p1.2)
       else (p1.1, p1.2)).2) st
  rw [hFinal]
  exact (hStep2 p1.1 p1.2 rfl).trans hStep3

private theorem zeroExt32_toUInt32 (imm : Int32) : (zeroExt32 imm).toUInt32 = imm.toUInt32 := by
  unfold zeroExt32
  exact UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt imm.toUInt32.toNat_lt])

private theorem checkForwardBinImmNorm_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (op : BinOp) (d l : VReg) (imm : Int32) (s' : Stmt)
    (h : checkForwardBinImmNorm facts op d l imm s' = true) :
    evalIRStmt (.binImm op d l imm) st = evalIRStmt s' st := by
  unfold checkForwardBinImmNorm at h
  have hRL := factsRange_sound facts st hSat l
  cases s' with
  | constImm d' cv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hBody⟩
    cases hCL : factsConst? facts l with
    | none => rw [hCL] at hBody; cases hBody
    | some cl =>
      rw [hCL] at hBody
      have hLv := factsConst_sound facts st hSat l cl hCL
      have hEC : op.evalConst cl (if op.is32 then zeroExt32 imm else signExt32 imm) = some cv := beq_iff_eq.mp hBody
      have ⟨hVal, hNe64, hNe32⟩ := BinOp.evalConst_sound op cl _ cv hEC
      unfold evalIRStmt; dsimp only; rw [hLv]
      have h1 : ((op == .div64 || op == .mod64) && signExt32 imm == 0) = false := by
        cases op <;> simp only [binOp_beq_decide, BinOp.is32] at hNe64 ⊢ <;> try rfl
        · exact beq_false_of_ne (hNe64 (by decide))
        · exact beq_false_of_ne (hNe64 (by decide))
      have h2 : ((op == .div32 || op == .mod32) && imm.toUInt32 == 0) = false := by
        cases op <;> simp only [binOp_beq_decide, BinOp.is32, ↓reduceIte, zeroExt32_toUInt32] at hNe32 ⊢ <;> try rfl
        · exact beq_false_of_ne (hNe32 (by decide))
        · exact beq_false_of_ne (hNe32 (by decide))
      have hEvEq : evalBinImm op cl imm = evalBinOp op cl (if op.is32 then zeroExt32 imm else signExt32 imm) := by
        unfold evalBinImm evalBinOp; cases op.is32 <;> simp
      rw [h1, h2]; simp [hEvEq, ← hVal]
  | mov d' src' =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨rfl, ⟨hSL, hNoop⟩ | ⟨rfl, hCse⟩⟩
    · have hEqL := factsEq_sound facts st hSat src' l hSL
      unfold evalIRStmt; dsimp only; rw [hEqL]
      rcases hNoop with (⟨rfl, rfl⟩ | ⟨⟨rfl, hM⟩, hLe⟩) | ⟨⟨rfl, hM⟩, hLe⟩
      · have hSe0 : signExt32 0 = 0 := rfl
        simp [binOp_beq_decide, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hSe0]
      · have hN := (VRange.lowBitMask_noop_sound (st.vregs l) (signExt32 imm) hM (Nat.le_trans hRL.2 hLe)).1
        simp [binOp_beq_decide, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hN]
      · have hN := (VRange.lowBitMask_noop_sound (st.vregs l) (zeroExt32 imm) hM (Nat.le_trans hRL.2 hLe)).2 (by
          unfold zeroExt32 VRange.u32Max; rw [UInt32.toNat_toUInt64]; have := imm.toUInt32.toNat_lt; omega)
        simp [binOp_beq_decide, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu32, hN]
    · cases hAO : factsAddOff? facts src' with
      | none => rw [hAO] at hCse; cases hCse
      | some p =>
        rcases p with ⟨b2, i2⟩; rw [hAO] at hCse
        have hSrcV := factsAddOff_sound facts st hSat src' b2 i2 hAO
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hCse
        rcases hCse with ⟨hB2L, hI2⟩ | hChain
        · have hB2Eq := factsEq_sound facts st hSat b2 l hB2L
          unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hSrcV, hB2Eq, hI2]
        · cases hAOL : factsAddOff? facts l with
          | none => rw [hAOL] at hChain; cases hChain
          | some p0 =>
            rcases p0 with ⟨b0, off1⟩; rw [hAOL] at hChain
            simp only [Bool.and_eq_true, beq_iff_eq] at hChain
            have hLv := factsAddOff_sound facts st hSat l b0 off1 hAOL
            have hB2Eq := factsEq_sound facts st hSat b2 b0 hChain.1
            unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hSrcV, hLv, hB2Eq, UInt64.add_assoc, hChain.2]
  | stackAddr d' s16 =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hBody⟩
    cases hSO : factsStackOff? facts l with
    | none => rw [hSO] at hBody; cases hBody
    | some so =>
      rw [hSO] at hBody
      have hLv := factsStackOff_sound facts st hSat l so hSO
      unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hLv, UInt64.add_assoc, beq_iff_eq.mp hBody]
  | binImm op' d' l' imm' =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨hL, rfl⟩ | ⟨rfl, hChain⟩⟩
    · unfold evalIRStmt; dsimp only; rw [factsEq_sound facts st hSat l' l hL]
    · cases hAOL : factsAddOff? facts l with
      | none => rw [hAOL] at hChain; cases hChain
      | some p0 =>
        rcases p0 with ⟨b0, off1⟩; rw [hAOL] at hChain
        simp only [Bool.and_eq_true, beq_iff_eq] at hChain
        have hLv := factsAddOff_sound facts st hSat l b0 off1 hAOL
        have hL'Eq := factsEq_sound facts st hSat l' b0 hChain.1
        unfold evalIRStmt; dsimp only; simp [binOp_beq_decide, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hLv, hL'Eq, UInt64.add_assoc, hChain.2]
  | _ => cases h

private theorem checkForwardStmtPair_evalIRStmt (facts : List SymFact) (mFacts : List MemFact)
    (st : IRState) (hSat : StSatisfiesSym facts st) (hMem : StSatisfiesMem mFacts st)
    (s s' : Stmt) (h : checkForwardStmtPair facts mFacts s s' = true) :
    (∀ dst? sym args, s = .syscall dst? sym args →
      ∃ args', s' = .syscall dst? sym args' ∧ evalCallArgs st args = evalCallArgs st args') ∧
    (∀ dst? lbl args, s = .call dst? lbl args →
      ∃ args', s' = .call dst? lbl args' ∧ args.size = args'.size ∧ args.toList.map st.vregs = args'.toList.map st.vregs) ∧
    ((∀ d? sym a, s ≠ .syscall d? sym a) → (∀ d? lbl a, s ≠ .call d? lbl a) →
      (∀ d? sym a, s' ≠ .syscall d? sym a) ∧ (∀ d? lbl a, s' ≠ .call d? lbl a) ∧
      evalIRStmt s st = evalIRStmt s' st) := by
  have hCallArgsEq : ∀ a1 a2, factsArgsEq facts a1 a2 = true → evalCallArgs st a1 = evalCallArgs st a2 := by
    intro a1 a2 hAE
    have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat a1 a2 hAE
    have hElem : ∀ i, (if h : i < a1.size then st.vregs a1[i] else 0) =
                      (if h : i < a2.size then st.vregs a2[i] else 0) := fun i => by
      by_cases hi : i < a1.size
      · have hi2 : i < a2.size := by omega
        simp only [hi, hi2, ↓reduceDIte]
        have h1 : (a1.toList.map st.vregs)[i]? = some (st.vregs a1[i]) := by simp [hi]
        have h2 : (a2.toList.map st.vregs)[i]? = some (st.vregs a2[i]) := by simp [hi2]
        rw [hMap] at h1; rw [h1] at h2; exact Option.some.inj h2
      · have hi2 : ¬ i < a2.size := by omega
        simp only [hi, hi2, ↓reduceDIte]
    unfold evalCallArgs; simp only [Prod.mk.injEq]
    exact ⟨hElem 0, hElem 1, hElem 2, hElem 3, hElem 4⟩
  cases s with
  | callTagWord t w lbl args =>
    refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ?_⟩
    unfold checkForwardStmtPair at h
    cases s' with
    | callTagWord t' w' lbl' args' =>
      exact ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), rfl⟩
    | _ => cases h
  | rodataLoad sz d idx roOff n =>
    unfold checkForwardStmtPair at h
    cases s' with
    | rodataLoad sz' d' idx' roOff' n' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨rfl, rfl⟩, hI⟩, rfl⟩, rfl⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ =>
        ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt
      dsimp only
      rw [factsEq_sound facts st hSat idx' idx hI]
    | _ => cases h
  | syscall dst? sym args =>
    unfold checkForwardStmtPair at h
    cases s' with
    | syscall dst?' sym' args' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hAE⟩
      refine ⟨fun _ _ _ heq => (by cases heq; exact ⟨args', rfl, hCallArgsEq args args' hAE⟩),
              fun _ _ _ heq => (nomatch heq), fun hn _ => absurd rfl (hn dst?' sym' args)⟩
    | _ => cases h
  | call dst? lbl args =>
    unfold checkForwardStmtPair at h
    cases s' with
    | call dst?' lbl' args' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hAE⟩
      have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat args args' hAE
      refine ⟨fun _ _ _ heq => (nomatch heq),
              fun _ _ _ heq => (by cases heq; exact ⟨args', rfl, hSz, hMap⟩),
              fun _ hn => absurd rfl (hn dst?' lbl' args)⟩
    | _ => cases h
  | constImm d v =>
    unfold checkForwardStmtPair at h; have hEq := decide_eq_true_eq.mp h; subst hEq
    exact ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), rfl⟩⟩
  | constRodata d off =>
    unfold checkForwardStmtPair at h; have hEq := decide_eq_true_eq.mp h; subst hEq
    exact ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), rfl⟩⟩
  | stackAddr d off =>
    unfold checkForwardStmtPair at h; have hEq := decide_eq_true_eq.mp h; subst hEq
    exact ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), rfl⟩⟩
  | alloc d size =>
    unfold checkForwardStmtPair at h; have hEq := decide_eq_true_eq.mp h; subst hEq
    exact ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), rfl⟩⟩
  | storeStackImm sz off imm =>
    unfold checkForwardStmtPair at h; have hEq := decide_eq_true_eq.mp h; subst hEq
    exact ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), rfl⟩⟩
  | mov d src =>
    unfold checkForwardStmtPair at h
    cases s' with
    | mov d' src' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hS⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt; dsimp only; rw [factsEq_sound facts st hSat src' src hS]
    | _ => cases h
  | neg64 d src =>
    unfold checkForwardStmtPair at h
    cases s' with
    | neg64 d' src' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hS⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt; dsimp only; rw [factsEq_sound facts st hSat src' src hS]
    | _ => cases h
  | binOp op0 d l r =>
    unfold checkForwardStmtPair at h; dsimp only at h
    have hNotSC : (∀ d? sym a, s' ≠ .syscall d? sym a) ∧ (∀ d? lbl a, s' ≠ .call d? lbl a) := by
      cases s' <;> simp [checkForwardBinOp] at h <;> exact ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he)⟩
    refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨hNotSC.1, hNotSC.2, ?_⟩⟩
    simp only [Bool.or_eq_true] at h
    rcases h with hProm | hOrig
    · cases hP : VRange.canPromoteAlu32 op0 (factsRange facts l) (factsRange facts r) with
      | none => rw [hP] at hProm; exact checkForwardBinOp_sound facts st hSat op0 d l r s' hProm
      | some op64 =>
        rw [hP] at hProm
        have hEqProm : evalIRStmt (.binOp op0 d l r) st = evalIRStmt (.binOp op64 d l r) st := by
          have hVal := VRange.canPromoteAlu32_sound op0 op64 (factsRange facts l) (factsRange facts r)
            (st.vregs l) (st.vregs r) hP (factsRange_sound facts st hSat l) (factsRange_sound facts st hSat r)
          have hNT : (op0 == .div64 || op0 == .mod64) = false ∧ (op0 == .div32 || op0 == .mod32) = false ∧
                     (op64 == .div64 || op64 == .mod64) = false ∧ (op64 == .div32 || op64 == .mod32) = false := by
            cases op0 <;> simp [VRange.canPromoteAlu32] at hP <;> rcases hP with ⟨_, rfl⟩ <;> simp [binOp_beq_decide]
          unfold evalIRStmt; dsimp only
          simp only [hNT.1, hNT.2.1, hNT.2.2.1, hNT.2.2.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hVal]
        rw [hEqProm]
        exact checkForwardBinOp_sound facts st hSat op64 d l r s' hProm
    · exact checkForwardBinOp_sound facts st hSat op0 d l r s' hOrig
  | binImm op0 d l imm0 =>
    unfold checkForwardStmtPair at h; dsimp only at h
    have hNotSC : (∀ d? sym a, s' ≠ .syscall d? sym a) ∧ (∀ d? lbl a, s' ≠ .call d? lbl a) := by
      cases s' <;> simp [checkForwardBinImmNorm] at h <;> exact ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he)⟩
    refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨hNotSC.1, hNotSC.2, ?_⟩⟩
    simp only [Bool.or_eq_true] at h
    rcases h with hNorm | hOrig
    · rw [normBinImm_sound facts st hSat op0 d l imm0]
      exact checkForwardBinImmNorm_sound facts st hSat (normBinImm facts op0 l imm0).1 d l (normBinImm facts op0 l imm0).2 s' hNorm
    · exact checkForwardBinImmNorm_sound facts st hSat op0 d l imm0 s' hOrig
  | cmp op d l r =>
    unfold checkForwardStmtPair at h
    cases s' with
    | constImm d' cv =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hConst | hRng⟩
      · refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
        cases hCL : factsConst? facts l with
        | none => rw [hCL] at hConst; cases hConst
        | some cl =>
          rw [hCL] at hConst
          cases hCR : factsConst? facts r with
          | none => rw [hCR] at hConst; cases hConst
          | some cr =>
            rw [hCR] at hConst
            unfold evalIRStmt; dsimp only
            rw [factsConst_sound facts st hSat l cl hCL, factsConst_sound facts st hSat r cr hCR, beq_iff_eq.mp hConst]
      · refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
        cases hEC : VRange.evalCmp? op (factsRange facts l) (factsRange facts r) with
        | none => rw [hEC] at hRng; cases hRng
        | some b =>
          rw [hEC] at hRng
          have hVal := VRange.evalCmp?_sound op (factsRange facts l) (factsRange facts r)
            (st.vregs l) (st.vregs r) b hEC (factsRange_sound facts st hSat l) (factsRange_sound facts st hSat r)
          unfold evalIRStmt; dsimp only; rw [hVal, beq_iff_eq.mp hRng]
    | cmp op' d' l' r' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, hL⟩, hR⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt; dsimp only; rw [factsEq_sound facts st hSat l' l hL, factsEq_sound facts st hSat r' r hR]
    | _ => cases h
  | load sz d base off =>
    unfold checkForwardStmtPair at h
    cases s' with
    | load sz' d' base' off' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hAddr⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt; dsimp only; rw [factsAddrEq_sound facts st hSat base off base' off' hAddr]
    | loadStack sz' d' sOff =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hAddr⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt; dsimp only; rw [factsStackAddrEq_sound facts st hSat base off sOff hAddr]
    | mov d' prev =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
      rcases h with ⟨rfl, ⟨mf, hMfMem, hMfOk⟩⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      have hHold := hMem mf hMfMem
      cases mf with
      | loadEq r msz mb moff =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hMfOk
        rcases hMfOk with ⟨⟨hRP, rfl⟩, hAddr⟩
        unfold evalIRStmt; dsimp only
        rw [factsAddrEq_sound facts st hSat base off mb moff hAddr, ← hHold, factsEq_sound facts st hSat r prev hRP]
      | stackLoadEq r msz mso =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hMfOk
        rcases hMfOk with ⟨⟨hRP, rfl⟩, hAddr⟩
        unfold evalIRStmt; dsimp only
        rw [factsStackAddrEq_sound facts st hSat base off mso hAddr, ← hHold, factsEq_sound facts st hSat r prev hRP]
    | _ => cases h
  | loadStack sz d off =>
    unfold checkForwardStmtPair at h
    cases s' with
    | loadStack sz' d' off' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), rfl⟩⟩
    | mov d' prev =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
      rcases h with ⟨rfl, ⟨mf, hMfMem, hMfOk⟩⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      have hHold := hMem mf hMfMem
      cases mf with
      | loadEq _ _ _ _ => cases hMfOk
      | stackLoadEq r msz mso =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMfOk
        rcases hMfOk with ⟨⟨hRP, rfl⟩, rfl⟩
        unfold evalIRStmt; dsimp only; rw [← hHold, factsEq_sound facts st hSat r prev hRP]
    | _ => cases h
  | store sz base off val =>
    unfold checkForwardStmtPair at h
    cases s' with
    | store sz' base' off' val' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hAddr⟩, hVal⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt; dsimp only; rw [factsAddrEq_sound facts st hSat base off base' off' hAddr, factsEq_sound facts st hSat val' val hVal]
    | storeImm sz' base' off' imm =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hAddr⟩, hC⟩
      cases hCV : factsConst? facts val with
      | none => rw [hCV] at hC; cases hC
      | some cv =>
        rw [hCV] at hC
        refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
        unfold evalIRStmt; dsimp only; rw [factsAddrEq_sound facts st hSat base off base' off' hAddr, factsConst_sound facts st hSat val cv hCV, beq_iff_eq.mp hC]
    | storeStack sz' sOff val' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hAddr⟩, hVal⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt; dsimp only; rw [factsStackAddrEq_sound facts st hSat base off sOff hAddr, factsEq_sound facts st hSat val' val hVal]
    | storeStackImm sz' sOff imm =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hAddr⟩, hC⟩
      cases hCV : factsConst? facts val with
      | none => rw [hCV] at hC; cases hC
      | some cv =>
        rw [hCV] at hC
        refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
        unfold evalIRStmt; dsimp only; rw [factsStackAddrEq_sound facts st hSat base off sOff hAddr, factsConst_sound facts st hSat val cv hCV, beq_iff_eq.mp hC]
    | _ => cases h
  | storeImm sz base off imm =>
    unfold checkForwardStmtPair at h
    cases s' with
    | storeImm sz' base' off' imm' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hAddr⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt; dsimp only; rw [factsAddrEq_sound facts st hSat base off base' off' hAddr]
    | storeStackImm sz' sOff imm' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hAddr⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt; dsimp only; rw [factsStackAddrEq_sound facts st hSat base off sOff hAddr]
    | _ => cases h
  | storeStack sz off val =>
    unfold checkForwardStmtPair at h
    cases s' with
    | storeStack sz' off' val' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hVal⟩
      refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
      unfold evalIRStmt; dsimp only; rw [factsEq_sound facts st hSat val' val hVal]
    | storeStackImm sz' off' imm =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hC⟩
      cases hCV : factsConst? facts val with
      | none => rw [hCV] at hC; cases hC
      | some cv =>
        rw [hCV] at hC
        refine ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ => ⟨fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), ?_⟩⟩
        unfold evalIRStmt; dsimp only; rw [factsConst_sound facts st hSat val cv hCV, beq_iff_eq.mp hC]
    | _ => cases h

private theorem killSymReg_sound (facts : List SymFact) (st : IRState) (d : VReg) (v : UInt64)
    (hSat : StSatisfiesSym facts st) :
    StSatisfiesSym (killSymReg d facts) (st.setVReg d v) := by
  intro f hf
  have ⟨hMem, hNotM⟩ := List.mem_filter.mp hf
  have hHold := hSat f hMem
  cases f with
  | isConst r cv =>
    simp only [SymFact.mentions, Bool.not_eq_true'] at hNotM
    have hne : r ≠ d := fun h => by subst h; simp at hNotM
    unfold SymFact.holds at hHold ⊢; dsimp only at hHold ⊢; rwa [IRState.setVReg_ne _ _ _ _ hne]
  | isAlias r src =>
    simp only [SymFact.mentions, Bool.not_eq_true', Bool.or_eq_false_iff] at hNotM
    have h1 : r ≠ d := fun h => by subst h; simp at hNotM
    have h2 : src ≠ d := fun h => by subst h; simp at hNotM
    unfold SymFact.holds at hHold ⊢; dsimp only at hHold ⊢; rwa [IRState.setVReg_ne _ _ _ _ h1, IRState.setVReg_ne _ _ _ _ h2]
  | isAddOff r b o =>
    simp only [SymFact.mentions, Bool.not_eq_true', Bool.or_eq_false_iff] at hNotM
    have h1 : r ≠ d := fun h => by subst h; simp at hNotM
    have h2 : b ≠ d := fun h => by subst h; simp at hNotM
    unfold SymFact.holds at hHold ⊢; dsimp only at hHold ⊢; rwa [IRState.setVReg_ne _ _ _ _ h1, IRState.setVReg_ne _ _ _ _ h2]
  | isStackOff r o =>
    simp only [SymFact.mentions, Bool.not_eq_true'] at hNotM
    have hne : r ≠ d := fun h => by subst h; simp at hNotM
    unfold SymFact.holds at hHold ⊢; dsimp only at hHold ⊢; simpa [IRState.setVReg_ne _ _ _ _ hne] using hHold
  | isCmp r op l rhs =>
    simp only [SymFact.mentions, Bool.not_eq_true', Bool.or_eq_false_iff] at hNotM
    have h1 : r ≠ d := fun h => by subst h; simp at hNotM
    have h2 : l ≠ d := fun h => by subst h; simp at hNotM
    have h3 : rhs ≠ d := fun h => by subst h; simp at hNotM
    unfold SymFact.holds at hHold ⊢; dsimp only at hHold ⊢
    rwa [IRState.setVReg_ne _ _ _ _ h1, IRState.setVReg_ne _ _ _ _ h2, IRState.setVReg_ne _ _ _ _ h3]
  | inRange r rng =>
    simp only [SymFact.mentions, Bool.not_eq_true'] at hNotM
    have hne : r ≠ d := fun h => by subst h; simp at hNotM
    unfold SymFact.holds at hHold ⊢; dsimp only at hHold ⊢; rwa [IRState.setVReg_ne _ _ _ _ hne]

private theorem killMemReg_sound (mFacts : List MemFact) (st : IRState) (d : VReg) (v : UInt64)
    (hMem : StSatisfiesMem mFacts st) :
    StSatisfiesMem (killMemReg d mFacts) (st.setVReg d v) := by
  intro m hm
  have ⟨hM, hNotM⟩ := List.mem_filter.mp hm
  have hHold := hMem m hM
  cases m with
  | loadEq r sz b o =>
    simp only [MemFact.mentions, Bool.not_eq_true', Bool.or_eq_false_iff] at hNotM
    have h1 : r ≠ d := fun h => by subst h; simp at hNotM
    have h2 : b ≠ d := fun h => by subst h; simp at hNotM
    unfold MemFact.holds at hHold ⊢; simpa [IRState.setVReg_ne _ _ _ _ h1, IRState.setVReg_ne _ _ _ _ h2] using hHold
  | stackLoadEq r sz o =>
    simp only [MemFact.mentions, Bool.not_eq_true'] at hNotM
    have hne : r ≠ d := fun h => by subst h; simp at hNotM
    unfold MemFact.holds at hHold ⊢; simpa [IRState.setVReg_ne _ _ _ _ hne] using hHold

private def addSymFrom (facts : List SymFact) (s : Stmt) : List SymFact :=
  match s with
  | .constImm d v => [.isConst d v, .inRange d (VRange.exact v)]
  | .stackAddr d sOff => [.isStackOff d sOff]
  | .mov d src => if d != src then [.isAlias d src] else []
  | .binOp op d l r => [.inRange d (VRange.evalBinOp op (factsRange facts l) (factsRange facts r))]
  | .binImm op d l imm =>
    let rng := VRange.evalBinImm op (factsRange facts l) imm
    if op == .add64 && d != l then [.isAddOff d l imm, .inRange d rng] else [.inRange d rng]
  | .cmp op d l r =>
    if d != l && d != r then [.isCmp d op l r, .inRange d VRange.bool] else [.inRange d VRange.bool]
  | .load sz d _ _ => [.inRange d (VRange.forMemSize sz)]
  | .loadStack sz d _ => [.inRange d (VRange.forMemSize sz)]
  | _ => []

private theorem addFrom_sound (facts : List SymFact) (st st' : IRState)
    (hSat : StSatisfiesSym facts st) (s : Stmt) (hEval : evalIRStmt s st = some st') :
    StSatisfiesSym (addSymFrom facts s) st' := by
  unfold addSymFrom
  cases s with
  | constImm d v =>
    unfold evalIRStmt at hEval; dsimp only at hEval; cases hEval
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · simp [SymFact.holds]
    · simp [SymFact.holds, VRange.contains, VRange.exact]
  | stackAddr d sOff =>
    unfold evalIRStmt at hEval; dsimp only at hEval; cases hEval
    intro f hf; simp only [List.mem_singleton] at hf; subst hf; simp [SymFact.holds]
  | callTagWord _ _ _ _ => unfold evalIRStmt at hEval; dsimp only at hEval; cases hEval
  | mov d src =>
    unfold evalIRStmt at hEval; dsimp only at hEval; cases hEval
    by_cases hne : (d != src) = true
    · simp only [hne, ↓reduceIte]
      have hNe : d ≠ src := bne_iff_ne.mp hne
      intro f hf; simp only [List.mem_singleton] at hf; subst hf
      simp [SymFact.holds, IRState.setVReg_ne _ _ _ _ hNe.symm]
    · simp [hne]; intro f hf; cases hf
  | binOp op d l r =>
    unfold evalIRStmt at hEval; dsimp only at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · cases hEval
        intro f hf; simp only [List.mem_singleton] at hf; subst hf
        simp only [SymFact.holds, IRState.setVReg_same]
        exact VRange.evalBinOp_sound op (factsRange facts l) (factsRange facts r)
          (st.vregs l) (st.vregs r) (factsRange_sound facts st hSat l) (factsRange_sound facts st hSat r)
  | binImm op d l imm =>
    unfold evalIRStmt at hEval; dsimp only at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · cases hEval
        have hRng := VRange.evalBinImm_sound op (factsRange facts l) (st.vregs l) imm (factsRange_sound facts st hSat l)
        by_cases hAdd : (op == .add64 && d != l) = true
        · simp only [hAdd, ↓reduceIte]
          simp only [Bool.and_eq_true, binOp_beq_decide, decide_eq_true_eq, bne_iff_ne] at hAdd
          rcases hAdd with ⟨rfl, hNe⟩
          intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · simp [SymFact.holds, evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, IRState.setVReg_ne _ _ _ _ hNe.symm]
          · simpa [SymFact.holds] using hRng
        · simp [hAdd]
          intro f hf; simp only [List.mem_singleton] at hf; subst hf
          simpa [SymFact.holds] using hRng
  | cmp op d l r =>
    unfold evalIRStmt at hEval; dsimp only at hEval; cases hEval
    have hBool : VRange.bool.contains (if op.evalU64 (st.vregs l) (st.vregs r) then 1 else 0) := by
      cases op.evalU64 (st.vregs l) (st.vregs r) <;> simp [VRange.contains, VRange.bool]
    by_cases hNe : (d != l && d != r) = true
    · simp only [hNe, ↓reduceIte]
      simp only [Bool.and_eq_true, bne_iff_ne] at hNe
      intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp [SymFact.holds, IRState.setVReg_ne _ _ _ _ hNe.1.symm, IRState.setVReg_ne _ _ _ _ hNe.2.symm]
      · simpa [SymFact.holds] using hBool
    · simp [hNe]
      intro f hf; simp only [List.mem_singleton] at hf; subst hf
      simpa [SymFact.holds] using hBool
  | load sz d base off =>
    unfold evalIRStmt at hEval; dsimp only at hEval; cases hEval
    intro f hf; simp only [List.mem_singleton] at hf; subst hf
    simpa [SymFact.holds] using VRange.forMemSize_sound st.mem (st.vregs base + signExt16 off) sz
  | loadStack sz d off =>
    unfold evalIRStmt at hEval; dsimp only at hEval; cases hEval
    intro f hf; simp only [List.mem_singleton] at hf; subst hf
    simpa [SymFact.holds] using VRange.forMemSize_sound st.mem (st.stackPtr + signExt16 off) sz
  | constRodata _ _ | neg64 _ _ | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _
  | storeStackImm _ _ _ | syscall _ _ _ | call _ _ _ | rodataLoad _ _ _ _ _ | alloc _ _ =>
    intro f hf; cases hf

private theorem updateFactsPair_evalIRStmt (facts : List SymFact) (mFacts : List MemFact)
    (st st' : IRState) (hSat : StSatisfiesSym facts st) (hMem : StSatisfiesMem mFacts st)
    (s s' : Stmt) (hE1 : evalIRStmt s st = some st') (hE2 : evalIRStmt s' st = some st') :
    let (f1, m1) := updateFactsPair facts mFacts s s'
    StSatisfiesSym f1 st' ∧ StSatisfiesMem m1 st' := by
  have hBaseSym : StSatisfiesSym (s'.defRegs.foldl (fun fs d => killSymReg d fs) facts) st' := by
    cases s' with
    | constImm d _ | constRodata d _ | mov d _ | neg64 d _ | cmp _ d _ _ | load _ d _ _ | loadStack _ d _ | stackAddr d _ =>
      unfold evalIRStmt at hE2; dsimp only at hE2; cases hE2
      exact killSymReg_sound facts st d _ hSat
    | binOp _ d _ _ =>
      unfold evalIRStmt at hE2; dsimp only at hE2
      split at hE2
      · cases hE2
      · split at hE2
        · cases hE2
        · cases hE2; exact killSymReg_sound facts st d _ hSat
    | binImm _ d _ _ =>
      unfold evalIRStmt at hE2; dsimp only at hE2
      split at hE2
      · cases hE2
      · split at hE2
        · cases hE2
        · cases hE2; exact killSymReg_sound facts st d _ hSat
    | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ =>
      unfold evalIRStmt at hE2; dsimp only at hE2; cases hE2
      intro f hf; have hH := hSat f hf; cases f <;> exact hH
    | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
      unfold evalIRStmt at hE2; dsimp only at hE2; cases hE2
    | alloc d _ =>
      unfold evalIRStmt at hE2; dsimp only at hE2; cases hE2
      exact killSymReg_sound facts (st.setMem _) d _ (by intro f hf; have hH := hSat f hf; cases f <;> exact hH)
    | rodataLoad _ d _ _ _ =>
      unfold evalIRStmt at hE2
      dsimp only at hE2
      cases hE2
      exact killSymReg_sound facts st d _ hSat
  have hAdd1 := addFrom_sound facts st st' hSat s hE1
  have hAdd2 := addFrom_sound facts st st' hSat s' hE2
  unfold updateFactsPair; dsimp only
  constructor
  · intro f hf
    simp only [List.mem_append] at hf
    rcases hf with (h1 | h2) | h3
    · exact hAdd2 f h1
    · exact hAdd1 f h2
    · exact hBaseSym f h3
  · cases s' with
    | load sz d base off =>
      unfold evalIRStmt at hE2; dsimp only at hE2; cases hE2
      have hKM := killMemReg_sound mFacts st d (loadBytes st.mem (st.vregs base + signExt16 off) sz) hMem
      by_cases hne : (d != base) = true
      · simp only [hne, ↓reduceIte]
        have hNe : d ≠ base := bne_iff_ne.mp hne
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hRest
        · simp [MemFact.holds, IRState.setVReg_ne _ _ _ _ hNe.symm]
        · exact hKM m hRest
      · simp only [hne]; exact hKM
    | loadStack sz d off =>
      unfold evalIRStmt at hE2; dsimp only at hE2; cases hE2
      have hKM := killMemReg_sound mFacts st d (loadBytes st.mem (st.stackPtr + signExt16 off) sz) hMem
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hRest
      · simp [MemFact.holds]
      · exact hKM m hRest
    | store sz base off val =>
      unfold evalIRStmt at hE2; dsimp only at hE2; cases hE2
      cases sz with
      | b8 =>
        intro m hm; simp only [List.mem_singleton] at hm; subst hm
        simp [MemFact.holds, Proofs.loadBytes_storeBytes_b8_same]
      | b1 | b2 | b4 => intro m hm; cases hm
    | storeStack sz off val =>
      unfold evalIRStmt at hE2; dsimp only at hE2; cases hE2
      cases sz with
      | b8 =>
        intro m hm; simp only [List.mem_singleton] at hm; subst hm
        simp [MemFact.holds, Proofs.loadBytes_storeBytes_b8_same]
      | b1 | b2 | b4 => intro m hm; cases hm
    | storeImm _ _ _ _ | storeStackImm _ _ _ | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ | alloc _ _ =>
      intro m hm; cases hm
    | constImm d _ | constRodata d _ | mov d _ | neg64 d _ | cmp _ d _ _ | stackAddr d _ =>
      unfold evalIRStmt at hE2; dsimp only at hE2; cases hE2
      exact killMemReg_sound mFacts st d _ hMem
    | binOp _ d _ _ =>
      unfold evalIRStmt at hE2; dsimp only at hE2
      split at hE2
      · cases hE2
      · split at hE2
        · cases hE2
        · cases hE2; exact killMemReg_sound mFacts st d _ hMem
    | binImm _ d _ _ =>
      unfold evalIRStmt at hE2; dsimp only at hE2
      split at hE2
      · cases hE2
      · split at hE2
        · cases hE2
        · cases hE2; exact killMemReg_sound mFacts st d _ hMem
    | rodataLoad _ d _ _ _ =>
      unfold evalIRStmt at hE2
      dsimp only at hE2
      cases hE2
      exact killMemReg_sound mFacts st d _ hMem

private theorem updateFactsPair_memEffect (facts : List SymFact) (mFacts : List MemFact)
    (st : IRState) (hSat : StSatisfiesSym facts st)
    (dst? : Option VReg) (s s' : Stmt) (rv : UInt64) (mem1 : UInt64 → UInt8)
    (st' : IRState) (hSt' : st' = match dst? with | some d => (st.setMem mem1).setVReg d rv | none => st.setMem mem1)
    (hDef' : s'.defRegs = dst?.toList)
    (hNonPure : (∃ sym a, s = .syscall dst? sym a) ∨ (∃ lbl a, s = .call dst? lbl a))
    (hNonPure' : (∃ sym a, s' = .syscall dst? sym a) ∨ (∃ lbl a, s' = .call dst? lbl a)) :
    StSatisfiesSym (updateFactsPair facts mFacts s s').1 st' ∧
    StSatisfiesMem (updateFactsPair facts mFacts s s').2 st' := by
  have hAddNil : ∀ (u : Stmt), (∃ sym a, u = .syscall dst? sym a) ∨ (∃ lbl a, u = .call dst? lbl a) →
      addSymFrom facts u = [] := by
    intro u hu; rcases hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hMFNil : (match s' with
      | .load sz d base off => if d != base then MemFact.loadEq d sz base off :: (s'.defRegs.foldl (fun fs d => killMemReg d fs) mFacts) else (s'.defRegs.foldl (fun fs d => killMemReg d fs) mFacts)
      | .loadStack sz d off => .stackLoadEq d sz off :: (s'.defRegs.foldl (fun fs d => killMemReg d fs) mFacts)
      | .store .b8 base off val => [.loadEq val .b8 base off]
      | .storeStack .b8 off val => [.stackLoadEq val .b8 off]
      | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. | .syscall .. | .call .. | .callTagWord .. | .alloc .. => []
      | _ => (s'.defRegs.foldl (fun fs d => killMemReg d fs) mFacts)) = [] := by
    rcases hNonPure' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hSym1 : (updateFactsPair facts mFacts s s').1 =
      addSymFrom facts s' ++ addSymFrom facts s ++ (s'.defRegs.foldl (fun fs d => killSymReg d fs) facts) := rfl
  have hMem1 : (updateFactsPair facts mFacts s s').2 = [] := by
    unfold updateFactsPair; dsimp only; exact hMFNil
  rw [hSym1, hMem1, hAddNil s hNonPure, hAddNil s' hNonPure', hDef', hSt']
  refine ⟨?_, fun m hm => by cases hm⟩
  simp only [List.nil_append]
  have hSatMem : StSatisfiesSym facts (st.setMem mem1) := fun f hf => by
    have hH := hSat f hf; cases f <;> exact hH
  cases dst? with
  | none => exact hSatMem
  | some d => exact killSymReg_sound facts (st.setMem mem1) d rv hSatMem

private theorem checkForwardStmtPair_not_tagWord (facts : List SymFact) (mFacts : List MemFact)
    (s s' : Stmt) (h : checkForwardStmtPair facts mFacts s s' = true)
    (hs : ∀ t w lbl a, s ≠ .callTagWord t w lbl a) :
    ∀ t w lbl a, s' ≠ .callTagWord t w lbl a := by
  intro t w lbl a he
  subst he
  cases s with
  | callTagWord t' w' lbl' a' => exact hs t' w' lbl' a' rfl
  | _ => simp [checkForwardStmtPair, checkForwardBinOp, checkForwardBinImmNorm] at h

private theorem checkForwardStmtPair_tagWord (facts : List SymFact) (mFacts : List MemFact)
    (st : IRState) (hSat : StSatisfiesSym facts st) (t w : VReg) (lbl : String) (args : Array VReg)
    (s' : Stmt) (h : checkForwardStmtPair facts mFacts (.callTagWord t w lbl args) s' = true) :
    ∃ args', s' = .callTagWord t w lbl args' ∧ args.size = args'.size ∧
      args.toList.map st.vregs = args'.toList.map st.vregs := by
  unfold checkForwardStmtPair at h
  cases s' with
  | callTagWord t' w' lbl' args' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hArgs⟩ := h
    have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat args args' hArgs
    exact ⟨args', rfl, hSz, hMap⟩
  | _ => cases h

/-- After a call that writes a tag and a word, only what held of other registers is left. -/
private theorem updateFactsPair_tagWordEffect (facts : List SymFact) (mFacts : List MemFact)
    (st : IRState) (hSat : StSatisfiesSym facts st) (t w : VReg) (lbl : String)
    (args args' : Array VReg) (a b : UInt64) (mem1 : UInt64 → UInt8) :
    StSatisfiesSym (updateFactsPair facts mFacts (.callTagWord t w lbl args) (.callTagWord t w lbl args')).1
        (((st.setMem mem1).setVReg t a).setVReg w b) ∧
    StSatisfiesMem (updateFactsPair facts mFacts (.callTagWord t w lbl args) (.callTagWord t w lbl args')).2
        (((st.setMem mem1).setVReg t a).setVReg w b) := by
  have hSym : (updateFactsPair facts mFacts (.callTagWord t w lbl args) (.callTagWord t w lbl args')).1 =
      killSymReg w (killSymReg t facts) := rfl
  have hMem : (updateFactsPair facts mFacts (.callTagWord t w lbl args) (.callTagWord t w lbl args')).2 = [] := rfl
  rw [hSym, hMem]
  have hSatMem : StSatisfiesSym facts (st.setMem mem1) := fun f hf => by
    have hH := hSat f hf; cases f <;> exact hH
  exact ⟨killSymReg_sound _ _ w b (killSymReg_sound facts (st.setMem mem1) t a hSatMem), fun m hm => by cases hm⟩

private theorem runIRStmts_cons_nonCall {σ : Type} (P : Program) (sys : IRSyscallSem σ)
    (k : Nat) (s : Stmt) (rest : List Stmt) (st : IRState) (env : σ)
    (hNotS : ∀ d? sym a, s ≠ .syscall d? sym a) (hNotC : ∀ d? lbl a, s ≠ .call d? lbl a)
    (hNotT : ∀ t w lbl a, s ≠ .callTagWord t w lbl a) :
    runIRBlocks.runIRStmts P sys k (s :: rest) st env =
      match evalIRStmt s st with
      | none => .stuck
      | some st1 => runIRBlocks.runIRStmts P sys k rest st1 env := by
  cases s with
  | syscall d? sym a => exact absurd rfl (hNotS d? sym a)
  | call d? lbl a => exact absurd rfl (hNotC d? lbl a)
  | callTagWord t w lbl a => exact absurd rfl (hNotT t w lbl a)
  | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _ | neg64 _ _
  | cmp _ _ _ _ | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | loadStack _ _ _
  | storeStack _ _ _ | storeStackImm _ _ _ | stackAddr _ _ | rodataLoad _ _ _ _ _ | alloc _ _ =>
    conv => lhs; unfold runIRBlocks.runIRStmts; dsimp only
    rfl

private theorem checkMemsetChunks_sound {σ : Type} (P : Program) (sys : IRSyscallSem σ)
    (facts : List SymFact) (dst : VReg) (k : Nat) (env : σ)
    (chunks : List (MemSize × Int16 × Int32)) (chunkStmts rest : List Stmt) (st : IRState)
    (hSat : StSatisfiesSym facts st)
    (hChk : checkMemsetChunks facts dst chunks chunkStmts = true) :
    runIRBlocks.runIRStmts P sys k (chunkStmts ++ rest) st env =
      runIRBlocks.runIRStmts P sys k rest (st.setMem (execMemsetPlan (st.vregs dst) st.mem chunks)) env := by
  induction chunks generalizing chunkStmts st with
  | nil =>
    cases chunkStmts with
    | nil => rfl
    | cons _ _ => cases hChk
  | cons c cs ih =>
    cases chunkStmts with
    | nil => cases hChk
    | cons s' ss' =>
      unfold checkMemsetChunks at hChk
      simp only [Bool.and_eq_true] at hChk
      rcases hChk with ⟨hOne, hRest⟩
      rcases c with ⟨msz, moff, mimm⟩
      unfold checkMemsetChunkStmt at hOne
      have hStepSt : evalIRStmt s' st = some (st.setMem (storeBytes st.mem (st.vregs dst + signExt16 moff) msz (signExt32 mimm))) ∧
                     (∀ d? sym a, s' ≠ .syscall d? sym a) ∧ (∀ d? lbl a, s' ≠ .call d? lbl a) ∧
                     (∀ t w lbl a, s' ≠ .callTagWord t w lbl a) := by
        cases s' with
        | storeImm sz' base' off' imm' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOne
          rcases hOne with ⟨⟨rfl, rfl⟩, hAddr⟩
          refine ⟨?_, fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ _ _ he => (nomatch he)⟩
          unfold evalIRStmt; dsimp only; rw [factsAddrEq_sound facts st hSat dst moff base' off' hAddr]
        | storeStackImm sz' sOff imm' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOne
          rcases hOne with ⟨⟨rfl, rfl⟩, hAddr⟩
          refine ⟨?_, fun _ _ _ he => (nomatch he), fun _ _ _ he => (nomatch he), fun _ _ _ _ he => (nomatch he)⟩
          unfold evalIRStmt; dsimp only; rw [factsStackAddrEq_sound facts st hSat dst moff sOff hAddr]
        | _ => cases hOne
      have hSatMem : StSatisfiesSym facts (st.setMem (storeBytes st.mem (st.vregs dst + signExt16 moff) msz (signExt32 mimm))) :=
        fun f hf => by have hH := hSat f hf; cases f <;> exact hH
      have hCons : runIRBlocks.runIRStmts P sys k ((s' :: ss') ++ rest) st env =
          runIRBlocks.runIRStmts P sys k (ss' ++ rest)
            (st.setMem (storeBytes st.mem (st.vregs dst + signExt16 moff) msz (signExt32 mimm))) env := by
        rw [List.cons_append, runIRStmts_cons_nonCall P sys k s' (ss' ++ rest) st env hStepSt.2.1 hStepSt.2.2.1 hStepSt.2.2.2, hStepSt.1]
      rw [hCons, ih ss' _ hSatMem hRest]
      rfl

private theorem execMemsetPlan_eq_spec (byte : UInt8) (len : UInt64) (maxStores : Nat)
    (stores : List (MemSize × Int16 × Int32)) (base : UInt64) (mem : UInt64 → UInt8)
    (hplan : planMemsetStores byte len.toNat maxStores = some stores) :
    len.toNat = 0 ∧
    execMemsetPlan base mem stores =
      fun a => if (a - base).toNat < len.toNat then byte else mem a := by
  have hLe : len.toNat = 0 := by
    unfold planMemsetStores at hplan; split at hplan
    · cases hplan
    · omega
  refine ⟨hLe, ?_⟩
  have ⟨hIn, hOut⟩ := Proofs.planMemsetStores_sound byte len.toNat maxStores stores base mem hplan
  funext a
  by_cases hLt : (a - base).toNat < len.toNat
  · simp only [hLt, ↓reduceIte]
    have hEq : a = base + UInt64.ofNat (a - base).toNat := by
      have h1 : UInt64.ofNat (a - base).toNat = a - base := UInt64.ofNat_toNat
      rw [h1]
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.add_comm]
      exact (BitVec.sub_add_cancel _ _).symm
    rw [hEq]; exact hIn (a - base).toNat hLt
  · simp only [hLt, ↓reduceIte]
    apply hOut a
    intro k hk heq
    have hSub : a - base = UInt64.ofNat k := by
      rw [heq]; apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.add_comm]
      exact BitVec.add_sub_cancel _ _
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k; exact Nat.mod_eq_of_lt (by omega)
    rw [hSub, hK] at hLt; exact hLt hk

private theorem checkForwardStmts_sound {σ : Type} (P : Program) (sys : IRSyscallSem σ)
    (hMemset : MemsetSyscallSpec sys) (k : Nat) :
    ∀ (ss ss' : List Stmt) (facts : List SymFact) (mFacts : List MemFact) (endFacts : List SymFact)
      (st : IRState) (env : σ),
      StSatisfiesSym facts st → StSatisfiesMem mFacts st →
      checkForwardStmts facts mFacts ss ss' = some endFacts →
      runIRBlocks.runIRStmts P sys k ss st env =
        runIRBlocks.runIRStmts P sys k ss' st env ∧
      (∀ st' env', runIRBlocks.runIRStmts P sys k ss st env = .ok st' env' →
        StSatisfiesSym endFacts st') := by
  intro ss
  induction ss with
  | nil =>
    intro ss' facts mFacts endFacts st env hSat _ hChk
    cases ss' with
    | nil =>
      unfold checkForwardStmts at hChk; cases hChk
      exact ⟨rfl, fun st' env' h => by unfold runIRBlocks.runIRStmts at h; cases h; exact hSat⟩
    | cons _ _ => unfold checkForwardStmts at hChk; cases hChk
  | cons s rest ih =>
    intro ss' facts mFacts endFacts st env hSat hMem hChk
    unfold checkForwardStmts at hChk
    -- Split on whether `tryMemset` matched or fell through to 1-to-1 pair
    dsimp only at hChk
    by_cases hIsMemset : ∃ args cv clen,
        s = .syscall none "sol_memset_" args ∧ args.size = 3 ∧
        factsConst? facts args[1]! = some cv ∧ factsConst? facts args[2]! = some clen ∧
        ((clen = 0 ∧ checkForwardStmts facts [] rest ss' = some endFacts) ∨
         (clen ≠ 0 ∧ ∃ stores, planMemsetStores cv.toUInt8 clen.toNat 5 = some stores ∧
           ss'.length ≥ stores.length ∧
           checkMemsetChunks facts args[0]! stores (ss'.take stores.length) = true ∧
           checkForwardStmts facts [] rest (ss'.drop stores.length) = some endFacts))
    · rcases hIsMemset with ⟨args, cv, clen, rfl, hSz3, hCv, hClen, hCase⟩
      have hArg1 : st.vregs args[1]! = cv := factsConst_sound facts st hSat args[1]! cv hCv
      have hArg2 : st.vregs args[2]! = clen := factsConst_sound facts st hSat args[2]! clen hClen
      have hEvalArgs : evalCallArgs st args = (st.vregs args[0]!, cv, clen, 0, 0) := by
        unfold evalCallArgs
        have h0 : 0 < args.size := by omega
        have h1 : 1 < args.size := by omega
        have h2 : 2 < args.size := by omega
        have h3 : ¬ (3 < args.size) := by omega
        have h4 : ¬ (4 < args.size) := by omega
        have ha0 : args[0] = args[0]! := by simp [getElem!_pos, h0]
        have ha1 : args[1] = args[1]! := by simp [getElem!_pos, h1]
        have ha2 : args[2] = args[2]! := by simp [getElem!_pos, h2]
        simp only [h0, h1, h2, h3, h4, ↓reduceDIte, ha0, ha1, ha2, hArg1, hArg2]
      rcases hCase with ⟨rfl, hRec⟩ | ⟨_, stores, hPlan, hLenGe, hChunks, hRec⟩
      · have hSys := hMemset (st.vregs args[0]!) cv 0 0 0 st.mem env rfl
        have hMemId : (fun a => if (a - st.vregs args[0]!).toNat < (0 : UInt64).toNat then cv.toUInt8 else st.mem a) = st.mem := by
          funext a; simp
        rw [hMemId] at hSys
        have hStep1 : runIRBlocks.runIRStmts P sys k (.syscall none "sol_memset_" args :: rest) st env =
            runIRBlocks.runIRStmts P sys k rest st env := by
          conv => lhs; unfold runIRBlocks.runIRStmts
          dsimp only; rw [hEvalArgs, hSys]; rfl
        rw [hStep1]
        exact ih ss' facts [] endFacts st env hSat (fun _ hm => by cases hm) hRec
      · have ⟨hLe40, hPlanEq⟩ := execMemsetPlan_eq_spec cv.toUInt8 clen 5 stores (st.vregs args[0]!) st.mem hPlan
        have hSys := hMemset (st.vregs args[0]!) cv clen 0 0 st.mem env hLe40
        rw [← hPlanEq] at hSys
        have hStep1 : runIRBlocks.runIRStmts P sys k (.syscall none "sol_memset_" args :: rest) st env =
            runIRBlocks.runIRStmts P sys k rest (st.setMem (execMemsetPlan (st.vregs args[0]!) st.mem stores)) env := by
          conv => lhs; unfold runIRBlocks.runIRStmts
          dsimp only; rw [hEvalArgs, hSys]
        have hSplit : ss' = ss'.take stores.length ++ ss'.drop stores.length := (List.take_append_drop stores.length ss').symm
        have hStep2 : runIRBlocks.runIRStmts P sys k ss' st env =
            runIRBlocks.runIRStmts P sys k (ss'.drop stores.length)
              (st.setMem (execMemsetPlan (st.vregs args[0]!) st.mem stores)) env := by
          conv => lhs; rw [hSplit]
          exact checkMemsetChunks_sound P sys facts args[0]! k env stores (ss'.take stores.length) (ss'.drop stores.length) st hSat hChunks
        have hSatMem : StSatisfiesSym facts (st.setMem (execMemsetPlan (st.vregs args[0]!) st.mem stores)) :=
          fun f hf => by have hH := hSat f hf; cases f <;> exact hH
        rw [hStep1, hStep2]
        exact ih (ss'.drop stores.length) facts [] endFacts _ env hSatMem (fun _ hm => by cases hm) hRec
    · -- Otherwise `tryMemset` MUST be `none`, so `hChk` took the 1-to-1 `checkForwardStmtPair` arm!
      have hTryNone : (match s with
          | .syscall none "sol_memset_" args =>
            if args.size == 3 then
              let dst := args[0]!
              match factsConst? facts args[1]!, factsConst? facts args[2]! with
              | some cv, some clen =>
                if clen == 0 then checkForwardStmts facts [] rest ss'
                else match planMemsetStores cv.toUInt8 clen.toNat 5 with
                  | some stores =>
                    let k := stores.length
                    if ss'.length ≥ k && checkMemsetChunks facts dst stores (ss'.take k) then
                      checkForwardStmts facts [] rest (ss'.drop k)
                    else none
                  | none => none
              | _, _ => none
            else none
          | _ => none) = none := by
        cases hTm : (match s with
            | .syscall none "sol_memset_" args =>
              if args.size == 3 then
                let dst := args[0]!
                match factsConst? facts args[1]!, factsConst? facts args[2]! with
                | some cv, some clen =>
                  if clen == 0 then checkForwardStmts facts [] rest ss'
                  else match planMemsetStores cv.toUInt8 clen.toNat 5 with
                    | some stores =>
                      let k := stores.length
                      if ss'.length ≥ k && checkMemsetChunks facts dst stores (ss'.take k) then
                        checkForwardStmts facts [] rest (ss'.drop k)
                      else none
                    | none => none
                | _, _ => none
              else none
            | _ => none) with
        | none => rfl
        | some ef =>
          rw [hTm] at hChk; cases hChk
          exfalso; apply hIsMemset
          cases s with
          | syscall dst? sym args =>
            cases dst? with
            | some _ => simp at hTm
            | none =>
              by_cases hSym : sym = "sol_memset_"
              · subst hSym
                dsimp only at hTm
                by_cases hSz : (args.size == 3) = true
                · simp only [hSz, ↓reduceIte] at hTm
                  have hSz3 : args.size = 3 := beq_iff_eq.mp hSz
                  cases hCv : factsConst? facts args[1]! with
                  | none => rw [hCv] at hTm; cases hTm
                  | some cv =>
                    rw [hCv] at hTm
                    cases hCl : factsConst? facts args[2]! with
                    | none => rw [hCl] at hTm; cases hTm
                    | some clen =>
                      rw [hCl] at hTm
                      by_cases hc0 : (clen == 0) = true
                      · simp only [hc0, ↓reduceIte] at hTm
                        exact ⟨args, cv, clen, rfl, hSz3, hCv, hCl, Or.inl ⟨beq_iff_eq.mp hc0, hTm⟩⟩
                      · simp only [hc0] at hTm
                        cases hP : planMemsetStores cv.toUInt8 clen.toNat 5 with
                        | none => rw [hP] at hTm; cases hTm
                        | some stores =>
                          rw [hP] at hTm
                          by_cases hCond : (decide (ss'.length ≥ stores.length) && checkMemsetChunks facts args[0]! stores (ss'.take stores.length)) = true
                          · simp only [hCond, ↓reduceIte] at hTm
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                            exact ⟨args, cv, clen, rfl, hSz3, hCv, hCl, Or.inr ⟨fun hz => hc0 (by simp [hz]), stores, hP, hCond.1, hCond.2, hTm⟩⟩
                          · simp only [hCond] at hTm; cases hTm
                · simp only [hSz] at hTm; cases hTm
              · simp [hSym] at hTm
          | _ => simp at hTm
      rw [hTryNone] at hChk
      cases ss' with
      | nil => cases hChk
      | cons s' rest' =>
        dsimp only at hChk
        split at hChk
        · rename_i hPair
          have hStep := checkForwardStmtPair_evalIRStmt facts mFacts st hSat hMem s s' hPair
          have hNonCallBranch : (∀ d? sym a, s ≠ .syscall d? sym a) → (∀ d? lbl a, s ≠ .call d? lbl a) →
              (∀ t w lbl a, s ≠ .callTagWord t w lbl a) →
              runIRBlocks.runIRStmts P sys k (s :: rest) st env =
                runIRBlocks.runIRStmts P sys k (s' :: rest') st env ∧
              (∀ st' env', runIRBlocks.runIRStmts P sys k (s :: rest) st env = .ok st' env' →
                StSatisfiesSym endFacts st') := fun hNotS hNotC hNotT => by
            have ⟨hNotS', hNotC', hEvEq⟩ := hStep.2.2 hNotS hNotC
            have hNotT' := checkForwardStmtPair_not_tagWord facts mFacts s s' hPair hNotT
            rw [runIRStmts_cons_nonCall P sys k s rest st env hNotS hNotC hNotT,
                runIRStmts_cons_nonCall P sys k s' rest' st env hNotS' hNotC' hNotT', ← hEvEq]
            cases hE1 : evalIRStmt s st with
            | none => exact ⟨rfl, fun _ _ h => by cases h⟩
            | some st1 =>
              have hE2 : evalIRStmt s' st = some st1 := hEvEq ▸ hE1
              have ⟨hSat1, hMem1⟩ := updateFactsPair_evalIRStmt facts mFacts st st1 hSat hMem s s' hE1 hE2
              exact ih rest' (updateFactsPair facts mFacts s s').1 (updateFactsPair facts mFacts s s').2 endFacts st1 env hSat1 hMem1 hChk
          cases s with
          | syscall dst? sym args =>
            rcases hStep.1 dst? sym args rfl with ⟨args', rfl, hArgsEq⟩
            have hEqCall : runIRBlocks.runIRStmts P sys k (.syscall dst? sym args :: rest) st env =
                runIRBlocks.runIRStmts P sys k (.syscall dst? sym args' :: rest') st env ∧
                (∀ st' env', runIRBlocks.runIRStmts P sys k (.syscall dst? sym args :: rest) st env = .ok st' env' →
                  StSatisfiesSym endFacts st') := by
              conv => lhs; unfold runIRBlocks.runIRStmts
              conv => rhs; unfold runIRBlocks.runIRStmts
              dsimp only; rw [hArgsEq]
              cases hCall : sys.call sym (evalCallArgs st args') st.mem env with
              | none => exact ⟨rfl, fun _ _ h => by cases h⟩
              | some res =>
                rcases res with ⟨rv, mem1, env1⟩
                dsimp only
                have ⟨hSat1, hMem1⟩ := updateFactsPair_memEffect facts mFacts st hSat dst?
                  (.syscall dst? sym args) (.syscall dst? sym args') rv mem1 _ rfl rfl
                  (Or.inl ⟨sym, args, rfl⟩) (Or.inl ⟨sym, args', rfl⟩)
                exact ih rest' (updateFactsPair facts mFacts (.syscall dst? sym args) (.syscall dst? sym args')).1
                  (updateFactsPair facts mFacts (.syscall dst? sym args) (.syscall dst? sym args')).2 endFacts _ env1 hSat1 hMem1 hChk
            exact hEqCall
          | call dst? lbl args =>
            rcases hStep.2.1 dst? lbl args rfl with ⟨args', rfl, hSzEq, hMapEq⟩
            have hEqCall : runIRBlocks.runIRStmts P sys k (.call dst? lbl args :: rest) st env =
                runIRBlocks.runIRStmts P sys k (.call dst? lbl args' :: rest') st env ∧
                (∀ st' env', runIRBlocks.runIRStmts P sys k (.call dst? lbl args :: rest) st env = .ok st' env' →
                  StSatisfiesSym endFacts st') := by
              conv => lhs; unfold runIRBlocks.runIRStmts
              conv => rhs; unfold runIRBlocks.runIRStmts
              dsimp only; rw [hSzEq, hMapEq]
              cases hF : findHelper? P.helpers.toList lbl with
              | none => exact ⟨rfl, fun _ _ h => by cases h⟩
              | some hf =>
                dsimp only
                split
                · cases hRun : runIRBlocks P sys hf k 0
                      (initFuncIRState hf (args'.toList.map st.vregs) st.mem (st.stackPtr + 4096)
                          st.rodataBase st.rodataBytes) env with
                  | stuck => exact ⟨rfl, fun _ _ h => by cases h⟩
                  | refused => exact ⟨rfl, fun _ _ h => by cases h⟩
                  | haltedTagWord a b mem1 env1 => exact ⟨rfl, fun _ _ h => by cases h⟩
                  | halted rv mem1 env1 =>
                    dsimp only
                    have ⟨hSat1, hMem1⟩ := updateFactsPair_memEffect facts mFacts st hSat dst?
                      (.call dst? lbl args) (.call dst? lbl args') rv mem1 _ rfl rfl
                      (Or.inr ⟨lbl, args, rfl⟩) (Or.inr ⟨lbl, args', rfl⟩)
                    exact ih rest' (updateFactsPair facts mFacts (.call dst? lbl args) (.call dst? lbl args')).1
                      (updateFactsPair facts mFacts (.call dst? lbl args) (.call dst? lbl args')).2 endFacts _ env1 hSat1 hMem1 hChk
                · exact ⟨rfl, fun _ _ h => by cases h⟩
            exact hEqCall
          | callTagWord t w lbl args =>
            obtain ⟨args', rfl, hSzEq, hMapEq⟩ :=
              checkForwardStmtPair_tagWord facts mFacts st hSat t w lbl args s' hPair
            have hEqCall : runIRBlocks.runIRStmts P sys k (.callTagWord t w lbl args :: rest) st env =
                runIRBlocks.runIRStmts P sys k (.callTagWord t w lbl args' :: rest') st env ∧
                (∀ st' env', runIRBlocks.runIRStmts P sys k (.callTagWord t w lbl args :: rest) st env =
                    .ok st' env' → StSatisfiesSym endFacts st') := by
              conv => lhs; unfold runIRBlocks.runIRStmts
              conv => rhs; unfold runIRBlocks.runIRStmts
              dsimp only; rw [hSzEq, hMapEq]
              cases hF : findHelper? P.helpers.toList lbl with
              | none => exact ⟨rfl, fun _ _ h => by cases h⟩
              | some hf =>
                dsimp only
                split
                · cases hRun : runIRBlocks P sys hf k 0
                      (initFuncIRState hf (args'.toList.map st.vregs) st.mem (st.stackPtr + 4096)
                          st.rodataBase st.rodataBytes) env with
                  | stuck => exact ⟨rfl, fun _ _ h => by cases h⟩
                  | refused => exact ⟨rfl, fun _ _ h => by cases h⟩
                  | halted rv mem1 env1 => exact ⟨rfl, fun _ _ h => by cases h⟩
                  | haltedTagWord a b mem1 env1 =>
                    dsimp only
                    have ⟨hSat1, hMem1⟩ :=
                      updateFactsPair_tagWordEffect facts mFacts st hSat t w lbl args args' a b mem1
                    exact ih rest' _ _ endFacts _ env1 hSat1 hMem1 hChk
                · exact ⟨rfl, fun _ _ h => by cases h⟩
            exact hEqCall
          | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _ | neg64 _ _ | cmp _ _ _ _
          | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | loadStack _ _ _ | storeStack _ _ _
          | storeStackImm _ _ _ | stackAddr _ _ | rodataLoad _ _ _ _ _ | alloc _ _ =>
            exact hNonCallBranch (fun _ _ _ he => (nomatch he)) (fun _ _ _ he => (nomatch he))
              (fun _ _ _ _ he => (nomatch he))
        · cases hChk

private theorem checkForwardCmpBranch_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (op : CmpOp) (l r : VReg)
    (t : BlockId) (ta : Array VReg) (e : BlockId) (ea : Array VReg) (t2 : Term)
    (h : checkForwardCmpBranch facts op l r t ta e ea t2 = true) :
    match evalIRTerm (.brCmp op l r t ta e ea) st, evalIRTerm t2 st with
    | .jump tgt1 a1, .jump tgt2 a2 =>
        tgt1 = tgt2 ∧ a1.size = a2.size ∧ a1.toList.map st.vregs = a2.toList.map st.vregs ∧ (tgt2, a2) ∈ t2.edges
    | _, _ => False := by
  unfold checkForwardCmpBranch at h
  cases t2 with
  | jmp tgt a' =>
    simp only [Bool.or_eq_true] at h
    rcases h with (hConst | hRng) | hSame
    · cases hCL : factsConst? facts l with
      | none => rw [hCL] at hConst; cases hConst
      | some cl =>
        rw [hCL] at hConst
        cases hCR : factsConst? facts r with
        | none => rw [hCR] at hConst; cases hConst
        | some cr =>
          rw [hCR] at hConst
          have hLv := factsConst_sound facts st hSat l cl hCL
          have hRv := factsConst_sound facts st hSat r cr hCR
          unfold evalIRTerm; dsimp only; rw [hLv, hRv]
          cases hCond : op.evalU64 cl cr <;> simp only [hCond, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hConst ⊢
          · rcases hConst with ⟨rfl, hAE⟩
            have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea a' hAE
            exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
          · rcases hConst with ⟨rfl, hAE⟩
            have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta a' hAE
            exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
    · cases hEC : VRange.evalCmp? op (factsRange facts l) (factsRange facts r) with
      | none => rw [hEC] at hRng; cases hRng
      | some b =>
        rw [hEC] at hRng
        have hVal := VRange.evalCmp?_sound op (factsRange facts l) (factsRange facts r)
          (st.vregs l) (st.vregs r) b hEC (factsRange_sound facts st hSat l) (factsRange_sound facts st hSat r)
        unfold evalIRTerm; dsimp only; rw [hVal]
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hRng ⊢
        · rcases hRng with ⟨rfl, hAE⟩
          have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea a' hAE
          exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
        · rcases hRng with ⟨rfl, hAE⟩
          have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta a' hAE
          exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hSame
      rcases hSame with ⟨⟨⟨rfl, hTE⟩, rfl⟩, hTA⟩
      have ⟨hSz1, hMap1⟩ := factsArgsEq_sound facts st hSat ta ea hTE
      have ⟨hSz2, hMap2⟩ := factsArgsEq_sound facts st hSat ta a' hTA
      unfold evalIRTerm; dsimp only
      cases op.evalU64 (st.vregs l) (st.vregs r)
      · exact ⟨rfl, hSz1.symm.trans hSz2, hMap1.symm.trans hMap2, by simp [Term.edges]⟩
      · exact ⟨rfl, hSz2, hMap2, by simp [Term.edges]⟩
  | brCmp op' l' r' t' ta' e' ea' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨rfl, hL⟩, hR⟩, rfl⟩, hTA⟩, rfl⟩, hEA⟩
    unfold evalIRTerm; dsimp only; rw [factsEq_sound facts st hSat l' l hL, factsEq_sound facts st hSat r' r hR]
    cases op'.evalU64 (st.vregs l) (st.vregs r)
    · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea ea' hEA
      exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
    · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta ta' hTA
      exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
  | brCmpImm op' l' i32 t' ta' e' ea' =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨rfl, hTA⟩, rfl⟩, hEA⟩, ⟨⟨rfl, hL⟩, hCR⟩ | ⟨⟨rfl, hL⟩, hCL⟩⟩
    · cases hC : factsConst? facts r with
      | none => rw [hC] at hCR; cases hCR
      | some cr =>
        rw [hC] at hCR
        have hRv := factsConst_sound facts st hSat r cr hC
        unfold evalIRTerm; dsimp only; rw [factsEq_sound facts st hSat l' l hL, hRv, beq_iff_eq.mp hCR]
        cases op'.evalU64 (st.vregs l) (signExt32 i32)
        · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea ea' hEA
          exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
        · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta ta' hTA
          exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
    · cases hC : factsConst? facts l with
      | none => rw [hC] at hCL; cases hCL
      | some cl =>
        rw [hC] at hCL
        have hLv := factsConst_sound facts st hSat l cl hC
        unfold evalIRTerm; dsimp only; rw [factsEq_sound facts st hSat l' r hL, hLv, beq_iff_eq.mp hCL, CmpOp.flip_sound]
        cases op.evalU64 (signExt32 i32) (st.vregs r)
        · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea ea' hEA
          exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
        · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta ta' hTA
          exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
  | _ => cases h

private theorem checkForwardTerm_sound (facts : List SymFact) (st : IRState)
    (hSat : StSatisfiesSym facts st) (t1 t2 : Term)
    (h : checkForwardTerm facts t1 t2 = true) :
    match evalIRTerm t1 st, evalIRTerm t2 st with
    | .ret v1, .ret v2 => v1 = v2
    | .retTagWord a1 b1, .retTagWord a2 b2 => a1 = a2 ∧ b1 = b2
    | .trap, .trap => True
    | .jump tgt1 a1, .jump tgt2 a2 =>
        tgt1 = tgt2 ∧ a1.size = a2.size ∧ a1.toList.map st.vregs = a2.toList.map st.vregs ∧ (tgt2, a2) ∈ t2.edges
    | _, _ => False := by
  cases t1 with
  | ret v1 =>
    unfold checkForwardTerm at h
    cases t2 with
    | ret v2 => exact factsEq_sound facts st hSat v1 v2 h
    | _ => cases h
  | unreach =>
    unfold checkForwardTerm at h; rw [decide_eq_true_eq.mp h]; trivial
  | retTagWord a b =>
    unfold checkForwardTerm at h
    cases t2 with
    | retTagWord c d =>
      simp only [Bool.and_eq_true] at h
      exact ⟨factsEq_sound facts st hSat a c h.1, factsEq_sound facts st hSat b d h.2⟩
    | _ => cases h
  | jmp tgt1 a1 =>
    unfold checkForwardTerm at h
    cases t2 with
    | jmp tgt2 a2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hAE⟩
      have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat a1 a2 hAE
      exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
    | _ => cases h
  | brCmp op l r t ta e ea =>
    unfold checkForwardTerm at h
    have hCmp := checkForwardCmpBranch_sound facts st hSat op l r t ta e ea t2 h
    cases h1 : evalIRTerm (.brCmp op l r t ta e ea) st <;> rw [h1] at hCmp <;>
      cases h2 : evalIRTerm t2 st <;> rw [h2] at hCmp <;> first | exact hCmp | exact hCmp.elim
  | br c t ta e ea =>
    unfold checkForwardTerm at h
    simp only [Bool.or_eq_true] at h
    rcases h with hDirect | hCmp
    · cases t2 with
      | br c' t' ta' e' ea' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hDirect
        rcases hDirect with ⟨⟨⟨⟨hC, rfl⟩, hTA⟩, rfl⟩, hEA⟩
        unfold evalIRTerm; dsimp only; rw [factsEq_sound facts st hSat c c' hC]
        cases (st.vregs c' != 0)
        · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea ea' hEA
          exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
        · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta ta' hTA
          exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
      | brCmpImm op' c' i32 t' ta' e' ea' =>
        cases op' with
        | ne =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hDirect
          rcases hDirect with ⟨⟨⟨⟨⟨rfl, hC⟩, rfl⟩, hTA⟩, rfl⟩, hEA⟩
          have hSe0 : signExt32 0 = 0 := rfl
          unfold evalIRTerm CmpOp.evalU64; dsimp only; rw [factsEq_sound facts st hSat c c' hC, hSe0]
          cases (st.vregs c' != 0)
          · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea ea' hEA
            exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
          · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta ta' hTA
            exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
        | _ => cases hDirect
      | jmp tgt a' =>
        simp only [Bool.or_eq_true] at hDirect
        rcases hDirect with hConst | hSame
        · cases hC : factsConst? facts c with
          | none => rw [hC] at hConst; cases hConst
          | some cv =>
            rw [hC] at hConst
            unfold evalIRTerm; dsimp only; rw [factsConst_sound facts st hSat c cv hC]
            cases hCond : (cv != 0) <;> simp only [hCond, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hConst ⊢
            · rcases hConst with ⟨rfl, hAE⟩
              have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea a' hAE
              exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
            · rcases hConst with ⟨rfl, hAE⟩
              have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta a' hAE
              exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at hSame
          rcases hSame with ⟨⟨⟨rfl, hTE⟩, rfl⟩, hTA⟩
          have ⟨hSz1, hMap1⟩ := factsArgsEq_sound facts st hSat ta ea hTE
          have ⟨hSz2, hMap2⟩ := factsArgsEq_sound facts st hSat ta a' hTA
          unfold evalIRTerm; dsimp only
          cases (st.vregs c != 0)
          · exact ⟨rfl, hSz1.symm.trans hSz2, hMap1.symm.trans hMap2, by simp [Term.edges]⟩
          · exact ⟨rfl, hSz2, hMap2, by simp [Term.edges]⟩
      | _ => cases hDirect
    · cases hCF : factsCmp? facts c with
      | none => rw [hCF] at hCmp; cases hCmp
      | some p =>
        rcases p with ⟨cop, cl, cr⟩; rw [hCF] at hCmp
        have hCv := factsCmp_sound facts st hSat c cop cl cr hCF
        have hEqTerm : evalIRTerm (.br c t ta e ea) st = evalIRTerm (.brCmp cop cl cr t ta e ea) st := by
          unfold evalIRTerm; dsimp only; rw [hCv]; cases cop.evalU64 (st.vregs cl) (st.vregs cr) <;> rfl
        rw [hEqTerm]
        have hS := checkForwardCmpBranch_sound facts st hSat cop cl cr t ta e ea t2 hCmp
        cases h1 : evalIRTerm (.brCmp cop cl cr t ta e ea) st <;> rw [h1] at hS <;>
          cases h2 : evalIRTerm t2 st <;> rw [h2] at hS <;> first | exact hS | exact hS.elim
  | brCmpImm op l imm t ta e ea =>
    unfold checkForwardTerm at h
    simp only [Bool.or_eq_true] at h
    rcases h with hDirect | hFuse
    · cases t2 with
      | brCmpImm op' l' imm' t' ta' e' ea' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hDirect
        rcases hDirect with ⟨⟨⟨⟨⟨⟨rfl, hL⟩, rfl⟩, rfl⟩, hTA⟩, rfl⟩, hEA⟩
        unfold evalIRTerm; dsimp only; rw [factsEq_sound facts st hSat l' l hL]
        cases op'.evalU64 (st.vregs l) (signExt32 imm')
        · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea ea' hEA
          exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
        · have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta ta' hTA
          exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
      | jmp tgt a' =>
        simp only [Bool.or_eq_true] at hDirect
        rcases hDirect with (hConst | hRng) | hSame
        · cases hCL : factsConst? facts l with
          | none => rw [hCL] at hConst; cases hConst
          | some cl =>
            rw [hCL] at hConst
            unfold evalIRTerm; dsimp only; rw [factsConst_sound facts st hSat l cl hCL]
            cases hCond : op.evalU64 cl (signExt32 imm) <;> simp only [hCond, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hConst ⊢
            · rcases hConst with ⟨rfl, hAE⟩
              have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea a' hAE
              exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
            · rcases hConst with ⟨rfl, hAE⟩
              have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta a' hAE
              exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
        · cases hEC : VRange.evalCmp? op (factsRange facts l) (VRange.exact (signExt32 imm)) with
          | none => rw [hEC] at hRng; cases hRng
          | some b =>
            rw [hEC] at hRng
            have hVal := VRange.evalCmp?_sound op (factsRange facts l) (VRange.exact (signExt32 imm))
              (st.vregs l) (signExt32 imm) b hEC (factsRange_sound facts st hSat l) ⟨Nat.le_refl _, Nat.le_refl _⟩
            unfold evalIRTerm; dsimp only; rw [hVal]
            cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hRng ⊢
            · rcases hRng with ⟨rfl, hAE⟩
              have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ea a' hAE
              exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
            · rcases hRng with ⟨rfl, hAE⟩
              have ⟨hSz, hMap⟩ := factsArgsEq_sound facts st hSat ta a' hAE
              exact ⟨rfl, hSz, hMap, by simp [Term.edges]⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at hSame
          rcases hSame with ⟨⟨⟨rfl, hTE⟩, rfl⟩, hTA⟩
          have ⟨hSz1, hMap1⟩ := factsArgsEq_sound facts st hSat ta ea hTE
          have ⟨hSz2, hMap2⟩ := factsArgsEq_sound facts st hSat ta a' hTA
          unfold evalIRTerm; dsimp only
          cases op.evalU64 (st.vregs l) (signExt32 imm)
          · exact ⟨rfl, hSz1.symm.trans hSz2, hMap1.symm.trans hMap2, by simp [Term.edges]⟩
          · exact ⟨rfl, hSz2, hMap2, by simp [Term.edges]⟩
      | _ => cases hDirect
    · split at hFuse
      · rename_i hOpImm
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOpImm
        rcases hOpImm with ⟨hOpEqNe, rfl⟩
        cases hCF : factsCmp? facts l with
        | none => rw [hCF] at hFuse; cases hFuse
        | some p =>
          rcases p with ⟨cop, a, b⟩; rw [hCF] at hFuse
          have hLv := factsCmp_sound facts st hSat l cop a b hCF
          have hSe0 : signExt32 0 = 0 := rfl
          rcases hOpEqNe with hOpEq | hOpNe
          · have hOp : op = .eq := by cases op <;> first | rfl | cases hOpEq
            subst hOp
            have hEqTerm : evalIRTerm (.brCmpImm .eq l 0 t ta e ea) st =
                evalIRTerm (.brCmp cop.invert a b t ta e ea) st := by
              unfold evalIRTerm; dsimp only; rw [hLv, hSe0, CmpOp.invert_sound]
              cases cop.evalU64 (st.vregs a) (st.vregs b) <;> rfl
            rw [hEqTerm]
            have hS := checkForwardCmpBranch_sound facts st hSat cop.invert a b t ta e ea t2 hFuse
            cases h1 : evalIRTerm (.brCmp cop.invert a b t ta e ea) st <;> rw [h1] at hS <;>
              cases h2 : evalIRTerm t2 st <;> rw [h2] at hS <;> first | exact hS | exact hS.elim
          · have hOp : op = .ne := by cases op <;> first | rfl | cases hOpNe
            subst hOp
            have hEqTerm : evalIRTerm (.brCmpImm .ne l 0 t ta e ea) st =
                evalIRTerm (.brCmp cop a b t ta e ea) st := by
              unfold evalIRTerm; dsimp only; rw [hLv, hSe0]
              cases cop.evalU64 (st.vregs a) (st.vregs b) <;> rfl
            rw [hEqTerm]
            have hS := checkForwardCmpBranch_sound facts st hSat cop a b t ta e ea t2 hFuse
            cases h1 : evalIRTerm (.brCmp cop a b t ta e ea) st <;> rw [h1] at hS <;>
              cases h2 : evalIRTerm t2 st <;> rw [h2] at hS <;> first | exact hS | exact hS.elim
      · cases hFuse

private theorem substEdgeReg_bindBlockParams (tbParams args : Array VReg) (st : IRState)
    (hNoDup : listNoDup tbParams.toList = true) (hLen : tbParams.size = args.size) (r : VReg) :
    (LowerProofs.bindBlockParams tbParams args st).vregs r = st.vregs (substEdgeReg tbParams.toList args.toList r) := by
  unfold LowerProofs.bindBlockParams substEdgeReg
  cases hF : (tbParams.toList.zip args.toList).find? (fun pa => pa.1 == r) with
  | some pa =>
    rcases pa with ⟨r', a⟩
    have hrEq : r' = r := beq_iff_eq.mp (List.find?_some (p := fun pa : VReg × VReg => pa.1 == r) hF)
    subst hrEq
    have hFMap := find_zip_map tbParams.toList args.toList st.vregs r' a hF
    exact bindParallelVals_find_vreg tbParams.toList (args.toList.map st.vregs) st r' (st.vregs a)
      (by simp [hLen]) hNoDup hFMap
  | none =>
    have hNotIn : r ∉ tbParams.toList := by
      intro hMem
      have hLenL : tbParams.toList.length = args.toList.length := by simpa using hLen
      have hEx : ∃ a, (r, a) ∈ tbParams.toList.zip args.toList := by
        generalize tbParams.toList = qs at hLenL hMem
        generalize args.toList = bs at hLenL
        induction qs generalizing bs with
        | nil => cases hMem
        | cons q qs ih =>
          cases bs with
          | nil => simp at hLenL
          | cons b bs =>
            rcases List.mem_cons.mp hMem with rfl | hRest
            · exact ⟨b, List.mem_cons_self⟩
            · rcases ih hRest bs (by simpa using hLenL) with ⟨a, ha⟩
              exact ⟨a, List.mem_cons_of_mem _ ha⟩
      rcases hEx with ⟨a, ha⟩
      have := List.find?_eq_none.mp hF (r, a) ha
      simp at this
    exact bindParallelVals_vregs_not_mem tbParams.toList (args.toList.map st.vregs) st r hNotIn

private theorem checkSymFactEdgeOne_sound (endFacts : List SymFact) (tbParams args : Array VReg)
    (st : IRState) (hSat : StSatisfiesSym endFacts st)
    (hNoDup : listNoDup tbParams.toList = true) (hLen : tbParams.size = args.size)
    (fact : SymFact) (h : checkSymFactEdgeOne endFacts tbParams.toList args.toList fact = true) :
    fact.holds (LowerProofs.bindBlockParams tbParams args st) := by
  have hSub := substEdgeReg_bindBlockParams tbParams args st hNoDup hLen
  unfold checkSymFactEdgeOne at h
  cases fact with
  | isConst r v =>
    dsimp only at h; unfold SymFact.holds; dsimp only; rw [hSub r]
    cases hC : factsConst? endFacts (substEdgeReg tbParams.toList args.toList r) with
    | none => rw [hC] at h; cases h
    | some v' => rw [hC] at h; rw [factsConst_sound endFacts st hSat _ v' hC, beq_iff_eq.mp h]
  | isAlias r src =>
    dsimp only at h; unfold SymFact.holds; dsimp only; rw [hSub r, hSub src]
    exact factsEq_sound endFacts st hSat _ _ h
  | isAddOff r base off =>
    dsimp only at h; unfold SymFact.holds; dsimp only; rw [hSub r, hSub base]
    cases hAO : factsAddOff? endFacts (substEdgeReg tbParams.toList args.toList r) with
    | none => rw [hAO] at h; cases h
    | some p =>
      rcases p with ⟨b', o'⟩; rw [hAO] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [factsAddOff_sound endFacts st hSat _ b' o' hAO, factsEq_sound endFacts st hSat b' _ h.1, h.2]
  | isStackOff r off =>
    dsimp only at h; unfold SymFact.holds; dsimp only; rw [hSub r]
    have hSp : (LowerProofs.bindBlockParams tbParams args st).stackPtr = st.stackPtr := by
      unfold LowerProofs.bindBlockParams; simp
    rw [hSp]
    cases hSO : factsStackOff? endFacts (substEdgeReg tbParams.toList args.toList r) with
    | none => rw [hSO] at h; cases h
    | some o' => rw [hSO] at h; rw [factsStackOff_sound endFacts st hSat _ o' hSO, beq_iff_eq.mp h]
  | isCmp r op l rhs =>
    dsimp only at h; unfold SymFact.holds; dsimp only; rw [hSub r, hSub l, hSub rhs]
    cases hCF : factsCmp? endFacts (substEdgeReg tbParams.toList args.toList r) with
    | none => rw [hCF] at h; cases h
    | some p =>
      rcases p with ⟨op', l', rhs'⟩; rw [hCF] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hL⟩, hR⟩
      rw [factsCmp_sound endFacts st hSat _ op' l' rhs' hCF,
          factsEq_sound endFacts st hSat l' _ hL, factsEq_sound endFacts st hSat rhs' _ hR]
  | inRange r rng =>
    dsimp only at h; unfold SymFact.holds; dsimp only; rw [hSub r]
    simp only [decide_eq_true_eq, Bool.and_eq_true] at h
    have hRR := factsRange_sound endFacts st hSat (substEdgeReg tbParams.toList args.toList r)
    exact ⟨Nat.le_trans h.1 hRR.1, Nat.le_trans hRR.2 h.2⟩

/-! ### Soundness of `checkForwardMaskStep` -/

private theorem testBit_maskDiff (m k i : Nat) :
    (maskDiff m k).testBit i = (m.testBit i && !k.testBit i) := by
  unfold maskDiff
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases m.testBit i <;> cases k.testBit i <;> rfl

private theorem testBit_natMask_apply (l : List Nat) (i : Nat) : (natMask l).testBit i = l.contains i := by
  rw [testBit_natMask]

private theorem testBit_foldl_shift (l : List Nat) (m i : Nat) :
    (l.foldl (fun k j => k ||| (1 <<< j)) m).testBit i = (m.testBit i || l.contains i) := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, List.contains_cons, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_assoc]
    congr 1
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    exact eq_comm

private theorem testBit_killMask (m : NatTrie Mentions) (regs : List Nat) (i r : Nat)
    (hr : r ∈ regs) (hm : mentionsFact m r i = true) : (killMask m regs).testBit i = true := by
  unfold killMask
  generalize 0 = z
  have mono : ∀ (rs : List Nat) (z : Nat), z.testBit i = true →
      (rs.foldl (fun k r => match m.get r with
        | some (.few ids) => ids.foldl (fun k i => k ||| (1 <<< i)) k
        | some (.many x) => k ||| x
        | none => k) z).testBit i = true := by
    intro rs
    induction rs with
    | nil => intro z h; exact h
    | cons a as ih =>
      intro z h
      rw [List.foldl_cons]
      apply ih
      split
      · rw [testBit_foldl_shift, h, Bool.true_or]
      · rw [Nat.testBit_or, h, Bool.true_or]
      · exact h
  induction regs generalizing z with
  | nil => cases hr
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · apply mono
      unfold mentionsFact at hm
      split at hm
      · rename_i ids hg
        rw [testBit_foldl_shift]
        rw [List.elem_eq_contains] at hm
        rw [hm, Bool.or_true]
      · rename_i x hg
        rw [Nat.testBit_or, hm, Bool.or_true]
      · cases hm
    · exact ih hr _

private theorem SymFact.mentions_iff (d : VReg) (fact : SymFact) : fact.mentions d = true ↔ d ∈ fact.regs := by
  cases fact <;> simp [SymFact.mentions, SymFact.regs, @eq_comm VReg d, or_assoc]

/-- A fact of the table whose bit is not among those of `regs` mentions none of them. -/
private theorem not_mentions_of_killMask (c : ForwardMaskCert) (hTable : checkForwardMaskTable c = true)
    (regs : List Nat) (i : Nat) (fact : SymFact) (hGet : c.table.get i = some fact)
    (hBit : (killMask c.mentions regs).testBit i = false) : ∀ d ∈ regs, fact.mentions d = false := by
  intro d hd
  cases hm : fact.mentions d with
  | false => rfl
  | true =>
    have h := NatTrie.all_get c.table 0 1 i fact hTable hGet
    rw [Nat.zero_add, Nat.one_mul, List.all_eq_true] at h
    have h' := h d ((SymFact.mentions_iff d fact).mp hm)
    rw [testBit_killMask c.mentions regs i d hd h'] at hBit
    cases hBit

private theorem mem_foldl_killSymReg (ds : List VReg) (facts : List SymFact) (fact : SymFact)
    (hMem : fact ∈ facts) (hNot : ∀ d ∈ ds, fact.mentions d = false) :
    fact ∈ ds.foldl (fun fs d => killSymReg d fs) facts := by
  induction ds generalizing facts with
  | nil => exact hMem
  | cons d ds ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ (fun d' hd' => hNot d' (List.mem_cons_of_mem _ hd'))
    unfold killSymReg
    rw [List.mem_filter, hNot d List.mem_cons_self]
    exact ⟨hMem, rfl⟩

/-- A fact that mentions no register which the new statements define is still there at the end. -/
private theorem mem_checkForwardStmts (fact : SymFact) :
    ∀ (ss ss' : List Stmt) (facts : List SymFact) (mFacts : List MemFact) (endFacts : List SymFact),
      checkForwardStmts facts mFacts ss ss' = some endFacts →
      fact ∈ facts → (∀ d ∈ ss'.flatMap Stmt.defRegs, fact.mentions d = false) → fact ∈ endFacts := by
  intro ss
  induction ss with
  | nil =>
    intro ss' facts mFacts endFacts hChk hMem _
    cases ss' with
    | nil => unfold checkForwardStmts at hChk; cases hChk; exact hMem
    | cons _ _ => unfold checkForwardStmts at hChk; cases hChk
  | cons s rest ih =>
    intro ss' facts mFacts endFacts hChk hMem hNot
    unfold checkForwardStmts at hChk
    dsimp only at hChk
    split at hChk
    · rename_i endF hTry
      cases hChk
      split at hTry
      · split at hTry
        · split at hTry
          · split at hTry
            · exact ih ss' facts [] _ hTry hMem hNot
            · split at hTry
              · split at hTry
                · refine ih _ facts [] _ hTry hMem (fun d hd => hNot d ?_)
                  obtain ⟨x, hx, hdx⟩ := List.mem_flatMap.mp hd
                  exact List.mem_flatMap.mpr ⟨x, List.mem_of_mem_drop hx, hdx⟩
                · cases hTry
              · cases hTry
          · cases hTry
        · cases hTry
      · cases hTry
    · cases ss' with
      | nil => cases hChk
      | cons s' rest' =>
        dsimp only at hChk
        split at hChk
        · refine ih rest' _ _ _ hChk ?_ (fun d hd => hNot d (by rw [List.flatMap_cons]; exact List.mem_append_right _ hd))
          unfold updateFactsPair
          dsimp only
          refine List.mem_append_right _ (mem_foldl_killSymReg _ _ _ hMem (fun d hd => hNot d ?_))
          rw [List.flatMap_cons]; exact List.mem_append_left _ hd
        · cases hChk

private theorem followAlias_sound (t : NatTrie SymFact) (standing goal : Nat) (st : IRState)
    (hHold : ∀ i fact, standing.testBit i = true → t.get i = some fact → fact.holds st) :
    ∀ chain r, followAlias t standing goal r chain = true → st.vregs r = st.vregs goal := by
  intro chain
  induction chain with
  | nil => intro r h; unfold followAlias at h; rw [beq_iff_eq.mp h]
  | cons i rest ih =>
    intro r h
    unfold followAlias at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hBit, h⟩ := h
    split at h
    · rename_i a b hg
      have hab : st.vregs a = st.vregs b := hHold i _ hBit hg
      split at h
      · rename_i har
        rw [← beq_iff_eq.mp har, hab]; exact ih b h
      · rw [Bool.and_eq_true] at h
        rw [← beq_iff_eq.mp h.1, ← hab]; exact ih a h.2
    · cases h

private theorem checkMaskArgs_sound (t : NatTrie SymFact) (standing : Nat) (facts : List SymFact)
    (st : IRState) (hSat : StSatisfiesSym facts st)
    (hHold : ∀ i fact, standing.testBit i = true → t.get i = some fact → fact.holds st) :
    ∀ xs ys w, checkMaskArgs t standing facts xs ys w = true →
      xs.length = ys.length ∧ xs.map st.vregs = ys.map st.vregs := by
  intro xs
  induction xs with
  | nil =>
    intro ys w h
    cases ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => unfold checkMaskArgs at h; cases h
  | cons x xs ih =>
    intro ys w h
    cases ys with
    | nil => unfold checkMaskArgs at h; cases h
    | cons y ys =>
      unfold checkMaskArgs at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hL, hM⟩ := ih ys w.tail h.2
      have hxy : st.vregs x = st.vregs y := by
        have h1 := h.1
        split at h1
        · exact factsEq_sound facts st hSat x y h1
        · exact (followAlias_sound t standing y st hHold _ x h1)
      exact ⟨by rw [List.length_cons, List.length_cons, hL], by rw [List.map_cons, List.map_cons, hxy, hM]⟩

private theorem checkMaskEdges_mem (f : Func) (c : ForwardMaskCert) (standing : Nat) (endFacts : List SymFact) :
    ∀ es xs, checkMaskEdges f c standing endFacts es xs = true → ∀ tgt args, (tgt, args) ∈ es →
      ∃ extra, checkMaskEdge f c standing endFacts tgt args extra = true := by
  intro es
  induction es with
  | nil => intro _ _ _ _ h; cases h
  | cons e es ih =>
    intro xs h tgt args hMem
    obtain ⟨t0, a0⟩ := e
    cases xs with
    | nil => unfold checkMaskEdges at h; cases h
    | cons x xs =>
      unfold checkMaskEdges at h
      rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hMem with heq | hMem
      · cases heq; exact ⟨x, h.1⟩
      · exact ih xs h.2 tgt args hMem

private theorem SymFact.holds_bind_of_rename (fact : SymFact) (tbParams args : Array VReg) (st : IRState)
    (hNoDup : listNoDup tbParams.toList = true) (hLen : tbParams.size = args.size)
    (h : (fact.rename (substEdgeReg tbParams.toList args.toList)).holds st) :
    fact.holds (LowerProofs.bindBlockParams tbParams args st) := by
  have hSub := substEdgeReg_bindBlockParams tbParams args st hNoDup hLen
  have hSp : (LowerProofs.bindBlockParams tbParams args st).stackPtr = st.stackPtr := by
    unfold LowerProofs.bindBlockParams; simp
  cases fact <;> simp only [SymFact.rename, SymFact.holds] at h ⊢ <;> simp only [hSub, hSp] <;> exact h

private theorem SymFact.holds_bind_of_not_mentions (fact : SymFact) (tbParams args : Array VReg)
    (st : IRState) (hNot : ∀ d ∈ tbParams.toList, fact.mentions d = false) (h : fact.holds st) :
    fact.holds (LowerProofs.bindBlockParams tbParams args st) := by
  have hKeep : ∀ r ∈ fact.regs, (LowerProofs.bindBlockParams tbParams args st).vregs r = st.vregs r := by
    intro r hr
    unfold LowerProofs.bindBlockParams
    refine LowerProofs.bindParallelVals_vregs_not_mem st _ r (fun p u hp he => ?_)
    have hm := hNot p (List.of_mem_zip hp).1
    rw [he, (SymFact.mentions_iff r fact).mpr hr] at hm
    cases hm
  have hSp : (LowerProofs.bindBlockParams tbParams args st).stackPtr = st.stackPtr := by
    unfold LowerProofs.bindBlockParams; simp
  cases fact <;> simp only [SymFact.regs, List.mem_cons, List.not_mem_nil, or_false] at hKeep <;>
    simp only [SymFact.holds] at h ⊢
  · rw [hKeep _ rfl]; exact h
  · rw [hKeep _ (.inl rfl), hKeep _ (.inr rfl)]; exact h
  · rw [hKeep _ (.inl rfl), hKeep _ (.inr rfl)]; exact h
  · rw [hKeep _ rfl, hSp]; exact h
  · rw [hKeep _ (.inl rfl), hKeep _ (.inr (.inl rfl)), hKeep _ (.inr (.inr rfl))]; exact h
  · rw [hKeep _ rfl]; exact h

/-- What an accepted edge gives: the entry facts of the target hold after its parameters are bound. -/
private theorem checkMaskEdge_sound (c : ForwardMaskCert) (hTable : checkForwardMaskTable c = true)
    (standing : Nat) (endFacts : List SymFact) (st : IRState) (hSat : StSatisfiesSym endFacts st)
    (hHold : ∀ i fact, standing.testBit i = true → c.table.get i = some fact → fact.holds st)
    (tbParams args : Array VReg) (hNoDup : listNoDup tbParams.toList = true)
    (hLen : tbParams.size = args.size) (ids : List Nat) (extra : List (Nat × EdgeWitness))
    (hSub : natMask ids &&& (maskDiff standing (killMask c.mentions tbParams.toList) |||
        natMask (extra.map (·.1))) = natMask ids)
    (hExtra : extra.all (checkMaskExtra c.table standing endFacts tbParams.toList args.toList) = true) :
    StSatisfiesSym (tableFacts c.table ids) (LowerProofs.bindBlockParams tbParams args st) := by
  intro fact hFact
  obtain ⟨i, hi, hGet⟩ := List.mem_filterMap.mp hFact
  have hBit : (natMask ids).testBit i = true := by
    rw [testBit_natMask_apply]; exact List.contains_iff_mem.mpr hi
  rw [← hSub, Nat.testBit_and, Bool.and_eq_true] at hBit
  have hPass := hBit.2
  rw [Nat.testBit_or, Bool.or_eq_true] at hPass
  rcases hPass with hInh | hEx
  · rw [testBit_maskDiff, Bool.and_eq_true, Bool.not_eq_true'] at hInh
    exact fact.holds_bind_of_not_mentions tbParams args st
      (not_mentions_of_killMask c hTable _ i fact hGet hInh.2) (hHold i fact hInh.1 hGet)
  · rw [testBit_natMask_apply] at hEx
    obtain ⟨⟨i', w⟩, hx, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hEx)
    have h := List.all_eq_true.mp hExtra _ hx
    unfold checkMaskExtra at h
    dsimp only at h hGet
    rw [hGet] at h
    cases w with
    | source j =>
      dsimp only at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hj, h⟩ := h
      split at h
      · rename_i g hg
        rw [decide_eq_true_eq] at h
        exact fact.holds_bind_of_rename tbParams args st hNoDup hLen (h ▸ hHold j g hj hg)
      · cases h
    | chain chainIds =>
      cases chainIds with
      | nil => exact checkSymFactEdgeOne_sound endFacts tbParams args st hSat hNoDup hLen fact h
      | cons a rest =>
        dsimp only at h
        cases fact with
        | isAlias r src =>
          refine SymFact.holds_bind_of_rename _ tbParams args st hNoDup hLen ?_
          exact followAlias_sound _ standing _ st hHold _ _ h
        | _ => cases h

/-- **THEOREM (`checkForwardMaskStep` Soundness)**: an accepted `forwardOpt` step is bidirectionally
    equivalent (`FuncSameProgEquiv`, with the same fuel) for every helper table. -/
theorem checkForwardMaskStep_sound {σ : Type} (sys : IRSyscallSem σ) (hMemset : MemsetSyscallSpec sys)
    (f f' : Func) (c : ForwardMaskCert) (hCheck : checkForwardMaskStep f f' c = true) :
    FuncSameProgEquiv sys f f' := by
  unfold checkForwardMaskStep checkForwardMaskHead at hCheck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCheck
  obtain ⟨⟨⟨⟨⟨hPar, hSz⟩, h0Reach⟩, h0Empty⟩, hTable⟩, hBlks⟩ := hCheck
  have hLen : f.blocks.toList.length = f'.blocks.toList.length := by simpa using hSz
  have hPair : ∀ p ∈ f.blocks.toList.zip f'.blocks.toList, p.1.id = p.2.id ∧ p.1.params = p.2.params := by
    intro p hp
    have h := hBlks p hp
    unfold checkMaskBlock at h
    simp only [Bool.and_eq_true, beq_iff_eq, sameArr_iff] at h
    exact h.1
  have hIds : ∀ p ∈ f.blocks.toList.zip f'.blocks.toList, p.1.id = p.2.id := fun p hp => (hPair p hp).1
  have hSim : ∀ (P : Program) (fuel : Nat) (bid : BlockId) (st : IRState) (env : σ),
      (c.blocks.get bid).isSome = true →
      StSatisfiesSym (c.entryFacts bid) st →
      runIRBlocks P sys f fuel bid st env = runIRBlocks P sys f' fuel bid st env := by
    intro P fuel
    induction fuel with
    | zero => intro _ _ _ _ _; unfold runIRBlocks; rfl
    | succ k ih =>
      intro bid st env hReach hSat
      rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds bid with
        ⟨hn1, hn2⟩ | ⟨b1, b2, hMem, hf1, hf2⟩
      · unfold runIRBlocks; rw [hn1, hn2]
      · have hb1Id : b1.id = bid := beq_iff_eq.mp (List.find?_some (p := fun b : Block => b.id == bid) hf1)
        have hBody := hBlks (b1, b2) hMem
        unfold checkMaskBlock at hBody
        rw [Bool.and_eq_true] at hBody
        replace hBody := hBody.2
        dsimp only at hBody
        rw [hb1Id] at hBody
        cases hE : c.blocks.get bid with
        | none => rw [hE] at hReach; cases hReach
        | some e =>
          rw [hE] at hBody
          dsimp only at hBody
          rw [Bool.and_eq_true, beq_iff_eq] at hBody
          obtain ⟨hMask, hBody⟩ := hBody
          have hSatE : StSatisfiesSym (tableFacts c.table e.ids) st := by
            have h := hSat
            unfold ForwardMaskCert.entryFacts at h
            rwa [hE] at h
          cases hStChk : checkForwardStmts (tableFacts c.table e.ids) [] b1.stmts.toList b2.stmts.toList with
          | none => rw [hStChk] at hBody; cases hBody
          | some endFacts =>
            rw [hStChk] at hBody
            dsimp only at hBody
            rw [Bool.and_eq_true] at hBody
            obtain ⟨hTmChk, hEdges⟩ := hBody
            have ⟨hStmtsEq, hEndSat⟩ := checkForwardStmts_sound P sys hMemset k b1.stmts.toList b2.stmts.toList
              (tableFacts c.table e.ids) [] endFacts st env hSatE (fun _ hm => by cases hm) hStChk
            unfold runIRBlocks; rw [hf1, hf2]; dsimp only
            rw [hStmtsEq]
            cases hRun2 : runIRBlocks.runIRStmts P sys k b2.stmts.toList st env with
            | refused => rfl
            | stuck => rfl
            | ok st1 env1 =>
              have hRun1 : runIRBlocks.runIRStmts P sys k b1.stmts.toList st env = .ok st1 env1 := by
                rw [hStmtsEq]; exact hRun2
              have hSat1 := hEndSat st1 env1 hRun1
              dsimp only
              have hHold : ∀ i fact,
                  (maskDiff e.mask (killMask c.mentions (b2.stmts.toList.flatMap Stmt.defRegs))).testBit i = true →
                  c.table.get i = some fact → fact.holds st1 := by
                intro i fact hBit hGet
                rw [testBit_maskDiff, Bool.and_eq_true, Bool.not_eq_true'] at hBit
                rw [hMask, testBit_natMask_apply] at hBit
                refine hSat1 fact (mem_checkForwardStmts fact _ _ _ _ _ hStChk ?_
                  (not_mentions_of_killMask c hTable _ i fact hGet hBit.2))
                exact List.mem_filterMap.mpr ⟨i, List.contains_iff_mem.mp hBit.1, hGet⟩
              have hTmSim : match evalIRTerm b1.term st1, evalIRTerm b2.term st1 with
                  | .ret v1, .ret v2 => v1 = v2
                  | .retTagWord a1 w1, .retTagWord a2 w2 => a1 = a2 ∧ w1 = w2
                  | .trap, .trap => True
                  | .jump t1 a1, .jump t2 a2 => t1 = t2 ∧ a1.size = a2.size ∧
                      a1.toList.map st1.vregs = a2.toList.map st1.vregs ∧ (t2, a2) ∈ b2.term.edges
                  | _, _ => False := by
                unfold checkMaskTerm at hTmChk
                split at hTmChk
                · rename_i t1 a1 t2 a2 h1 h2
                  rw [Bool.and_eq_true, beq_iff_eq] at hTmChk
                  obtain ⟨rfl, hArgs⟩ := hTmChk
                  have ⟨hL, hM⟩ := checkMaskArgs_sound c.table _ endFacts st1 hSat1 hHold _ _ _ hArgs
                  rw [h1, h2]
                  unfold evalIRTerm
                  refine ⟨rfl, by simpa using hL, hM, ?_⟩
                  simp [Term.edges]
                · exact checkForwardTerm_sound endFacts st1 hSat1 b1.term b2.term hTmChk
              cases hT1 : evalIRTerm b1.term st1 with
              | ret v1 =>
                rw [hT1] at hTmSim
                cases hT2 : evalIRTerm b2.term st1 with
                | ret v2 => rw [hT2] at hTmSim; rw [hTmSim]
                | retTagWord _ _ | trap | jump _ _ => rw [hT2] at hTmSim; cases hTmSim
              | retTagWord a1 w1 =>
                rw [hT1] at hTmSim
                cases hT2 : evalIRTerm b2.term st1 with
                | retTagWord a2 w2 => rw [hT2] at hTmSim; obtain ⟨rfl, rfl⟩ := hTmSim; rfl
                | ret _ | trap | jump _ _ => rw [hT2] at hTmSim; cases hTmSim
              | trap =>
                rw [hT1] at hTmSim
                cases hT2 : evalIRTerm b2.term st1 with
                | trap => rfl
                | ret _ | retTagWord _ _ | jump _ _ => rw [hT2] at hTmSim; cases hTmSim
              | jump tgt1 a1 =>
                rw [hT1] at hTmSim
                cases hT2 : evalIRTerm b2.term st1 with
                | ret _ | retTagWord _ _ | trap => rw [hT2] at hTmSim; cases hTmSim
                | jump tgt2 a2 =>
                  rw [hT2] at hTmSim
                  obtain ⟨rfl, hASz, hAMap, hEdge2⟩ := hTmSim
                  dsimp only
                  obtain ⟨extra, hEdge⟩ := checkMaskEdges_mem f c _ endFacts _ _ hEdges tgt1 a2 hEdge2
                  unfold checkMaskEdge at hEdge
                  rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds tgt1 with
                    ⟨htn1, htn2⟩ | ⟨tb1, tb2, hTMem, htf1, htf2⟩
                  · rw [htn1] at hEdge; cases hEdge
                  · rw [htf1] at hEdge; rw [htf1, htf2]; dsimp only
                    have hTbPar : tb1.params = tb2.params := (hPair (tb1, tb2) hTMem).2
                    cases hTc : c.blocks.get tgt1 with
                    | none => rw [hTc] at hEdge; cases hEdge
                    | some tc =>
                      rw [hTc] at hEdge
                      simp only [Bool.and_eq_true, beq_iff_eq] at hEdge
                      obtain ⟨⟨⟨hND, hTbSz⟩, hSubM⟩, hExtra⟩ := hEdge
                      have hTgtReach : (c.blocks.get tgt1).isSome = true := by rw [hTc]; rfl
                      have hTb1Id : tb1.id = tgt1 :=
                        beq_iff_eq.mp (List.find?_some (p := fun b : Block => b.id == tgt1) htf1)
                      have hTcMask : tc.mask = natMask tc.ids := by
                        have h := hBlks (tb1, tb2) hTMem
                        unfold checkMaskBlock at h
                        rw [Bool.and_eq_true] at h
                        replace h := h.2
                        dsimp only at h
                        rw [hTb1Id, hTc] at h
                        dsimp only at h
                        rw [Bool.and_eq_true, beq_iff_eq] at h
                        exact h.1
                      rw [hTcMask] at hSubM
                      have hBindEq : LowerProofs.bindBlockParams tb1.params a1 st1 =
                          LowerProofs.bindBlockParams tb2.params a2 st1 := by
                        unfold LowerProofs.bindBlockParams; rw [hTbPar, hAMap]
                      rw [hTbPar] at hBindEq
                      rw [hASz, hTbPar]
                      split
                      · rw [hBindEq]
                        have hSatNext : StSatisfiesSym (c.entryFacts tgt1)
                            (LowerProofs.bindBlockParams tb2.params a2 st1) := by
                          unfold ForwardMaskCert.entryFacts
                          rw [hTc, ← hTbPar]
                          exact checkMaskEdge_sound c hTable _ endFacts st1 hSat1 hHold tb1.params a2 hND
                            hTbSz tc.ids extra hSubM hExtra
                        exact ih tgt1 _ env1 hTgtReach hSatNext
                      · rfl
  have hSat0 : ∀ st, StSatisfiesSym (c.entryFacts 0) st := fun st x hx => by
    rw [List.isEmpty_iff.mp h0Empty] at hx; cases hx
  intro P
  have hInitEq : ∀ args mem sp ro, initFuncIRState f args mem sp ro = initFuncIRState f' args mem sp ro := by
    intro args mem sp ro; unfold initFuncIRState; rw [hPar]
  constructor
  · intro fuel args mem sp ro rb env o _ h
    refine ⟨fuel, ?_⟩
    rw [← hInitEq, ← hSim P fuel 0 _ env h0Reach (hSat0 _)]
    exact h
  · intro fuel args mem sp ro rb env o _ h
    refine ⟨fuel, ?_⟩
    rw [hInitEq, hSim P fuel 0 _ env h0Reach (hSat0 _)]
    exact h


/-- Where each register's first alias fact points. -/
private def aliasLinks (facts : List SymFact) : Std.HashMap VReg VReg :=
  facts.foldl (init := {}) fun links fact =>
    match fact with
    | .isAlias r src => links.insertIfNew r src
    | _ => links

/-- `resolveFactAlias` with the links looked up, not searched in the list of facts at every hop. -/
private def followLinks (links : Std.HashMap VReg VReg) : Nat → VReg → VReg
  | 0, r => r
  | n + 1, r =>
    match links[r]? with
    | some src => followLinks links n src
    | none => r

/-- Point an alias whose chain is too long at its origin. The validator follows at most 16 alias links
    (`factsEq`), and a value gets one link at every join point it is handed through. A short chain stays as it
    is: a join keeps a fact only if both edges know the register that it names. -/
private def rootAliases (facts : List SymFact) : List SymFact :=
  let links := aliasLinks facts
  let size := facts.length
  facts.map fun
    | .isAlias r src =>
      let root := followLinks links size src
      .isAlias r (if followLinks links 15 src == root then src else root)
    | fact => fact

/-- Untrusted certificate producer for `checkForwardMaskStep`: computes BFS reachability from
    block `0` over `f'.blocks` and a fixed-point per-block `SymFact` invariant by forward
    dataflow intersection across incoming edges. -/
def computeForwardFactCert (f f' : Func) :
    List (BlockId × List SymFact) × List BlockId := Id.run do
  let mut blkMap : Std.HashMap BlockId Block := {}
  let mut blkMap' : Std.HashMap BlockId Block := {}
  for b in f.blocks do blkMap := blkMap.insert b.id b
  for b' in f'.blocks do blkMap' := blkMap'.insert b'.id b'
  -- 1. Reachable blocks from 0 in `f'` (bounded loop — 100% total & kernel-reducible!)
  let mut visited : Std.HashSet BlockId := ({} : Std.HashSet BlockId).insert 0
  let mut queue : Array BlockId := #[0]
  let mut qi := 0
  for _ in [0:f'.blocks.size + 1] do
    if qi < queue.size then
      let bid := queue[qi]!
      qi := qi + 1
      if let some b' := blkMap'.get? bid then
        for (tgt, _) in b'.term.edges do
          if !visited.contains tgt then
            visited := visited.insert tgt
            queue := queue.push tgt
  let reach := queue.toList
  -- 1b. Compute reverse postorder (RPO) over `reach` so DAGs converge in 1 pass,
  -- and compute per-block `liveIn` sets so dead temporary-vreg facts are never carried across blocks.
  let mut rpoVisited : Std.HashSet BlockId := {}
  let mut postOrder : Array BlockId := #[]
  let mut dfsStack : Array (BlockId × Bool) := #[(0, false)]
  for _ in [0:f'.blocks.size * 4 + 8] do
    if dfsStack.isEmpty then break
    let (bid, expanded) := dfsStack.back!
    dfsStack := dfsStack.pop
    if expanded then
      postOrder := postOrder.push bid
    else if !rpoVisited.contains bid then
      rpoVisited := rpoVisited.insert bid
      dfsStack := dfsStack.push (bid, true)
      if let some b' := blkMap'.get? bid then
        for (tgt, _) in b'.term.edges.reverse do
          if !rpoVisited.contains tgt then
            dfsStack := dfsStack.push (tgt, false)
  let rpo : List BlockId := postOrder.toList.reverse
  -- Precompute per-block upward-exposed uses and defs across both `b` and `b'`.
  let blockUsesAndDefs (b : Block) : Std.HashSet VReg × Std.HashSet VReg := Id.run do
    let mut uses : Std.HashSet VReg := {}
    let mut defs : Std.HashSet VReg := {}
    for u in b.term.usedRegs do
      uses := uses.insert u
    let n := b.stmts.size
    for i in [0:n] do
      let s := b.stmts[n - 1 - i]!
      for d in s.defRegs do
        uses := uses.erase d
        defs := defs.insert d
      for u in s.usedRegs do
        uses := uses.insert u
    return (uses, defs)
  let mut useMap : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut defMap : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut predsMap : Std.HashMap BlockId (Array BlockId) := {}
  for bid in rpo do
    let mut uAll : Std.HashSet VReg := {}
    let mut dBoth : Std.HashSet VReg := {}
    let (u1, d1) := match blkMap.get? bid with | some b => blockUsesAndDefs b | none => ({}, {})
    let (u2, d2) := match blkMap'.get? bid with | some b' => blockUsesAndDefs b' | none => ({}, {})
    for r in u1 do uAll := uAll.insert r
    for r in u2 do uAll := uAll.insert r
    -- Only kill a reg across `bid` if it is locally defined in BOTH `b` and `b'` (safe conservative kill).
    for r in d1 do
      if d2.contains r then dBoth := dBoth.insert r
    useMap := useMap.insert bid uAll
    defMap := defMap.insert bid dBoth
    if let some b' := blkMap'.get? bid then
      for (tgt, _) in b'.term.edges do
        let ps := predsMap.getD tgt #[]
        predsMap := predsMap.insert tgt (ps.push bid)
  let mut liveInMap : Std.HashMap BlockId (Std.HashSet VReg) := {}
  for bid in rpo do
    liveInMap := liveInMap.insert bid (useMap.getD bid {})
  let mut liveDirty : Std.HashSet BlockId := {}
  for bid in postOrder do liveDirty := liveDirty.insert bid
  for _ in [0:rpo.length + 8] do
    if liveDirty.isEmpty then break
    for bid in postOrder do
      if liveDirty.contains bid then
        liveDirty := liveDirty.erase bid
        let mut cur := liveInMap.getD bid {}
        let startSize := cur.size
        let killed := defMap.getD bid {}
        if let some b' := blkMap'.get? bid then
          for (tgt, args) in b'.term.edges do
            for a in args do
              if !killed.contains a then cur := cur.insert a
            let tgtLive := liveInMap.getD tgt {}
            let tgtParams : Std.HashSet VReg :=
              match blkMap.get? tgt with
              | some tb => tb.params.foldl (fun s p => s.insert p) {}
              | none => {}
            for r in tgtLive do
              if !tgtParams.contains r && !killed.contains r then
                cur := cur.insert r
        if cur.size > startSize then
          liveInMap := liveInMap.insert bid cur
          for p in predsMap.getD bid #[] do
            liveDirty := liveDirty.insert p
  let factPrimary : SymFact → VReg
    | .isConst r _       => r
    | .isAlias r _       => r
    | .isAddOff r _ _    => r
    | .isStackOff r _    => r
    | .isCmp r _ _ _     => r
    | .inRange r _       => r
  let pruneForTarget (tgt : BlockId) (fs : List SymFact) : List SymFact := Id.run do
    let mut need := liveInMap.getD tgt {}
    for _ in [0:4] do
      let prev := need.size
      for fact in fs do
        if need.contains (factPrimary fact) then
          match fact with
          | .isAlias _ src => need := need.insert src
          | .isAddOff _ b _ => need := need.insert b
          | .isCmp _ _ l rhs => need := (need.insert l).insert rhs
          | _ => pure ()
      if need.size == prev then break
    return fs.filter fun fact => need.contains (factPrimary fact)
  -- 2. Forward dataflow intersection of `SymFact`s (starting empty at block 0)
  let mut inMap : Std.HashMap BlockId (Option (List SymFact)) := ({} : Std.HashMap BlockId (Option (List SymFact))).insert 0 (some [])
  let stepBlockEnd (inF : List SymFact) (b b' : Block) : List SymFact :=
    match checkForwardStmts inF [] b.stmts.toList b'.stmts.toList with
    | some endF => endF
    | none =>
      -- Fallback linear fact collection on `b.stmts` so fixpoint still converges on first pass
      let rec go (fs : List SymFact) : List Stmt → List SymFact
        | [] => fs
        | s :: rs => go (updateFactsPair fs [] s s).1 rs
      go inF b.stmts.toList
  -- The facts that a lookup of `r` reads, in the order of the list: those about `r` and about each register on its chain
  -- of aliases. A lookup in them gives what one in the whole list does.
  let index (fs : List SymFact) : Std.HashMap VReg (List (Nat × SymFact)) :=
    (fs.zipIdx.foldr (fun (fact, i) m => m.alter (factPrimary fact) fun l => some ((i, fact) :: l.getD []))) {}
  let near (ix : Std.HashMap VReg (List (Nat × SymFact))) (r : VReg) : List SymFact := Id.run do
    let mut chain : List VReg := [r]
    let mut found := ix.getD r []
    let mut last := found
    for _ in [0:16] do
      match last.findSome? fun | (_, .isAlias _ src) => some src | _ => none with
      | none => break
      | some src =>
        if chain.contains src then break
        chain := src :: chain
        last := ix.getD src []
        found := found.merge last fun a b => a.1 ≤ b.1
    return found.map (·.2)
  let transferEdge (endF : List SymFact) (tb : Block) (args : Array VReg) : List SymFact :=
    let kept := endF.filter fun fact => !tb.params.toList.any (fun p => fact.mentions p)
    let endIx := index endF
    let paramFacts := (tb.params.toList.zip args.toList).flatMap fun (p, a) => Id.run do
      let endF := near endIx a
      let mut acc : List SymFact := []
      if let some c := factsConst? endF a then acc := .isConst p c :: acc
      let r := factsRange endF a
      if r.lo > 0 || r.hi < VRange.top.hi then acc := .inRange p r :: acc
      if p != a && !tb.params.contains a then acc := .isAlias p a :: acc
      if let some (b0, o0) := factsAddOff? endF a then
        if !tb.params.contains b0 then acc := .isAddOff p b0 o0 :: acc
      if let some so := factsStackOff? endF a then acc := .isStackOff p so :: acc
      return acc
    pruneForTarget tb.id (paramFacts ++ kept)
  let joinFacts (widen : Bool) (cur edge : List SymFact) : List SymFact :=
    let links := aliasLinks edge
    let sameReg (a b : VReg) : Bool := a == b || followLinks links 16 a == followLinks links 16 b
    let edgeIx := index edge
    cur.filterMap fun fact =>
      let edge := near edgeIx (factPrimary fact)
      match fact with
      | .inRange r rng =>
        let rEdge := factsRange edge r
        let joined := VRange.join rng rEdge
        if widen then
          -- Widening phase: keep `.inRange` when already a fixpoint (`rEdge ⊆ rng`); otherwise widen
          -- monotonically through the finite standard width bounds `u8 → u16 → u32 → top` (`none`).
          -- `joined ⊋ rng` forces a strictly higher bound each time, so every fact changes at most
          -- 4 times (loops converge in finite steps) while sub-word / 32-bit bounds survive loops.
          if joined == rng then some (.inRange r rng)
          else if joined.hi ≤ VRange.u8.hi then some (.inRange r VRange.u8)
          else if joined.hi ≤ VRange.u16.hi then some (.inRange r VRange.u16)
          else if joined.hi ≤ VRange.u32.hi then some (.inRange r VRange.u32)
          else none
        else
          if joined.lo == 0 && joined.hi == VRange.top.hi then none
          else some (.inRange r joined)
      | .isConst r v =>
        match factsConst? edge r with
        | some v2 => if v == v2 then some (.isConst r v) else none
        | none => none
      | .isAlias r src =>
        if sameReg r src then some (.isAlias r src) else none
      | .isAddOff r b o =>
        match factsAddOff? edge r with
        | some (b2, o2) => if sameReg b b2 && signExt32 o == signExt32 o2 then some (.isAddOff r b o) else none
        | none => none
      | .isStackOff r o =>
        match factsStackOff? edge r with
        | some o2 => if signExt16 o == signExt16 o2 then some (.isStackOff r o) else none
        | none => none
      | .isCmp r op l rhs =>
        match factsCmp? edge r with
        | some (op2, l2, r2) =>
          if decide (op = op2) && sameReg l l2 && sameReg rhs r2 then some (.isCmp r op l rhs) else none
        | none => none
  -- Phase 1: exact `VRange.join` RPO dirty-bit fixpoint (preserves exact DAG-joined ranges).
  -- In RPO order, a DAG converges in a single pass, while loops re-run only dirty loop blocks.
  let mut phase1Converged := false
  let mut dirty : Std.HashSet BlockId := ({} : Std.HashSet BlockId).insert 0
  for _ in [0:f.blocks.size + 4] do
    if dirty.isEmpty then
      phase1Converged := true
      break
    for bid in rpo do
      if dirty.contains bid then
        dirty := dirty.erase bid
        if let some inF := inMap.getD bid none then
          if let (some b, some b') := (blkMap.get? bid, blkMap'.get? bid) then
            let endF := stepBlockEnd inF b b'
            for (tgt, args) in b'.term.edges do
              if let some tb := blkMap.get? tgt then
                if tb.params.size == args.size then
                  let edgeF := rootAliases (transferEdge endF tb args)
                  match inMap.getD tgt none with
                  | none =>
                    inMap := inMap.insert tgt (some edgeF)
                    dirty := dirty.insert tgt
                  | some curF =>
                    let joined := joinFacts false curF edgeF
                    if joined != curF then
                      inMap := inMap.insert tgt (some joined)
                      dirty := dirty.insert tgt
  if dirty.isEmpty then
    phase1Converged := true
  -- Phase 2 (widening): if exact `VRange.join` did not stabilize (e.g. ascending/descending
  -- counting loops like `i := 0, i := i + 1`), widen any still-growing `.inRange` through
  -- `u8 → u16 → u32 → top` while preserving all already-converged DAG ranges and alias/const facts
  -- (e.g. `v := x &&& 0xFFFFFFFF` keeps `v ∈ u32` even though the loop-carried `x` goes to `top`).
  -- Every update either drops a fact or lifts its range to a strictly higher standard bound
  -- (at most 4 changes per fact), so `inMap` descends a finite-height lattice to a true fixpoint!
  if !phase1Converged then
    for bid in rpo do
      if inMap.contains bid then dirty := dirty.insert bid
    for _ in [0:f.blocks.size * 8 + 64] do
      if dirty.isEmpty then break
      for bid in rpo do
        if dirty.contains bid then
          dirty := dirty.erase bid
          if let some inF := inMap.getD bid none then
            if let (some b, some b') := (blkMap.get? bid, blkMap'.get? bid) then
              let endF := stepBlockEnd inF b b'
              for (tgt, args) in b'.term.edges do
                if let some tb := blkMap.get? tgt then
                  if tb.params.size == args.size then
                    let edgeF := rootAliases (transferEdge endF tb args)
                    match inMap.getD tgt none with
                    | none =>
                      inMap := inMap.insert tgt (some edgeF)
                      dirty := dirty.insert tgt
                    | some curF =>
                      let joined := joinFacts true curF edgeF
                      if joined != curF then
                        inMap := inMap.insert tgt (some joined)
                        dirty := dirty.insert tgt
  -- Only what a block or a later one can read is written down: the facts about registers live at its start, and
  -- about those such a fact names, each once.
  let subject : SymFact → VReg
    | .isConst r _ | .isAlias r _ | .isAddOff r _ _ | .isStackOff r _ | .isCmp r _ _ _ | .inRange r _ => r
  let named : SymFact → List VReg
    | .isAlias _ s => [s]
    | .isAddOff _ b _ => [b]
    | .isCmp _ _ l r => [l, r]
    | _ => []
  let mut refs : Std.HashMap VReg (Std.HashSet VReg) := {}
  for (_, facts) in inMap.toList do
    for fact in facts.getD [] do
      for n in named fact do
        refs := refs.insert (subject fact) ((refs.getD (subject fact) {}).insert n)
  let mut live : Std.HashMap BlockId (Array VReg) := {}
  for g in [f, f'] do
    for (bid, regs) in (computeLivenessCert g g.blocks).1 do
      live := live.insert bid (live.getD bid #[] ++ regs.toArray)
  let mut factMap : List (BlockId × List SymFact) := []
  for bid in reach.reverse do
    let mut needed : Std.HashSet VReg := {}
    let mut todo : Array VReg := live.getD bid #[] ++ (blkMap.get? bid).elim #[] (·.params)
    while !todo.isEmpty do
      let r := todo.back!
      todo := todo.pop
      unless needed.contains r do
        needed := needed.insert r
        todo := todo ++ (refs.getD r {}).toArray
    let mut seen : Std.HashSet SymFact := {}
    let mut facts : Array SymFact := #[]
    for fact in (inMap.getD bid none).getD [] do
      if needed.contains (subject fact) && !seen.contains fact then
        seen := seen.insert fact
        facts := facts.push fact
    factMap := (bid, facts.toList) :: factMap
  return (factMap, reach)

/-- Untrusted producer of a `ForwardMaskCert` from the per-block facts and the reached blocks. -/
def ForwardMaskCert.ofFacts (f f' : Func) (factMap : List (BlockId × List SymFact)) (reach : List BlockId) :
    ForwardMaskCert := Id.run do
  let mut num : Std.HashMap SymFact Nat := {}
  let mut facts : Array SymFact := #[]
  let mut factsAt : Std.HashMap BlockId (List SymFact) := {}
  for (bid, fs) in factMap do
    factsAt := factsAt.insertIfNew bid fs
    for x in fs do
      unless num.contains x do
        num := num.insert x facts.size
        facts := facts.push x
  let mut byReg : Std.HashMap VReg (Array Nat) := {}
  let mut table : NatTrie SymFact := .leaf
  for h : i in [0:facts.size] do
    table := table.insert facts[i] 64 i
    for r in facts[i].regs.eraseDups do
      byReg := byReg.alter r fun l => some ((l.getD #[]).push i)
  let mentions : NatTrie Mentions := byReg.fold (init := .leaf) fun t r ids =>
    t.insert (if ids.size ≤ 32 then .few ids.toList else .many (natMask ids.toList)) 64 r
  let mut fBlocks : Std.HashMap BlockId Block := {}
  for b in f.blocks do fBlocks := fBlocks.insertIfNew b.id b
  let mut blocks : NatTrie MaskBlock := .leaf
  let reached : Std.HashSet BlockId := Std.HashSet.ofList reach
  for (b, b') in f.blocks.toList.zip f'.blocks.toList do
    unless reached.contains b.id do continue
    let entry := factsAt.getD b.id []
    let ids := entry.filterMap (num[·]?)
    let defs : Std.HashSet VReg := Std.HashSet.ofList (b'.stmts.toList.flatMap Stmt.defRegs)
    let standing : Std.HashSet SymFact := Std.HashSet.ofList (entry.filter fun x => !x.regs.any defs.contains)
    -- Per register, the first alias fact that still holds at the end of the block.
    let mut alias : Std.HashMap VReg (VReg × Nat) := {}
    for x in entry do
      if standing.contains x then
        if let .isAlias r src := x then
          if let some i := num[x]? then alias := alias.insertIfNew r (src, i)
    -- The alias facts from `x` up to the first register that `y` reaches too, then down to `y`.
    let link (x y : VReg) : List Nat :=
      let chain (r : VReg) : List VReg × List Nat := Id.run do
        let mut regs := [r]
        let mut used : List Nat := []
        let mut cur := r
        for _ in [0:16] do
          match alias[cur]? with
          | some (src, i) => cur := src; regs := src :: regs; used := i :: used
          | none => break
        return (regs.reverse, used.reverse)
      if x == y then [] else
      let (rx, fx) := chain x
      let (ry, fy) := chain y
      match rx.findIdx? ry.contains with
      | some k => fx.take k ++ (fy.take (ry.idxOf rx[k]!)).reverse
      | none => []
    let edges := b'.term.edges.map fun (tgt, args) =>
      let ps := ((fBlocks[tgt]?).map (·.params.toList)).getD []
      (factsAt.getD tgt []).filterMap fun x => do
        let i ← num[x]?
        if standing.contains x && !x.regs.any ps.contains then none
        else
          let y := x.rename (substEdgeReg ps args.toList)
          match (if standing.contains y then num[y]? else none) with
          | some j => some (i, EdgeWitness.source j)
          | none =>
            match y with
            | .isAlias r src => some (i, EdgeWitness.chain (link r src))
            | _ => some (i, EdgeWitness.chain [])
    let args : List (List Nat) :=
      match b.term, b'.term with
      | .jmp _ a1, .jmp _ a2 => (a1.toList.zip a2.toList).map fun (x, y) => link x y
      | _, _ => []
    blocks := blocks.insert { ids, mask := natMask ids, edges, args } 64 b.id
  return { table, mentions, blocks }

/-- The certificate of a step on a function of one block that returns: there is no fact to pass on. -/
def ForwardMaskCert.oneBlock : ForwardMaskCert :=
  { table := .leaf, mentions := .leaf, blocks := .node (some { ids := [], mask := 0, edges := [], args := [] }) .leaf .leaf }

/-! ## 10. End-to-End Whole-Program Certified Optimizer Validator (`validateOptProgram`, `validateOptProgram_sound`) -/

/-- Pure list-based certificate for a single optimization step (100% kernel-reducible via `decide`,
    ZERO `Std.HashMap` / `partial` loops inside the verified checker!). -/
inductive OptStepCert where
  | forwardMask    (c : ForwardMaskCert)
  | jumpThread     (constMap : List (BlockId × List (VReg × UInt64))) (dParams : List VReg)
  | dce            (live : List VReg)
  | cfgCleanup     (dead : List VReg)
  | switchDispatch
  deriving Repr, Inhabited

/-- Untrusted certificate producer for a single `OptStep` (runs fast with `Std.HashMap` at CLI time). -/
def produceOptStepCert (step : OptStep) : OptStepCert :=
  match step.kind with
  | .forwardOpt =>
    let (factMap, reach) := computeForwardFactCert step.before step.after
    .forwardMask (.ofFacts step.before step.after factMap reach)
  | .jumpThread =>
    let (constMap, dParams) := computeJumpThreadCert step.before
    .jumpThread constMap dParams
  | .dce => .dce (computeDceLive step.before)
  | .cfgCleanup => .cfgCleanup (computeCfgDead step.before step.after)
  | .switchDispatch => .switchDispatch

/-- Pure kernel-verified validator for a single `(OptStep, OptStepCert)` pair! -/
def validateOptStepWithCert (step : OptStep) (cert : OptStepCert) : Bool :=
  match step.kind, cert with
  | .forwardOpt, .forwardMask c => checkForwardMaskStep step.before step.after c
  | .jumpThread, .jumpThread constMap dParams => checkJumpThreadStep step.before step.after constMap dParams
  | .dce, .dce live => checkDceStep step.before step.after live
  | .cfgCleanup, .cfgCleanup dead => checkCfgCleanupStep step.before step.after dead
  | .switchDispatch, .switchDispatch => checkSwitchDispatchStep step.before step.after
  | _, _ => false

/-- A `forwardOpt` step that is proved in pieces. -/
theorem validateOptStepWithCert_of_mask (x : OptStep × OptStepCert) (f f' : Func) (c : ForwardMaskCert)
    (hx : x = ({ kind := .forwardOpt, before := f, after := f' }, .forwardMask c))
    (h : checkForwardMaskStep f f' c = true) : validateOptStepWithCert x.1 x.2 = true := by
  subst hx; exact h

/-- Convenience wrapper: auto-produce a certificate and validate `step`. -/
def validateOptStep (step : OptStep) : Bool :=
  validateOptStepWithCert step (produceOptStepCert step)

/-- **THEOREM (`validateOptStepWithCert` Soundness)**:
    Every accepted `(OptStep, OptStepCert)` guarantees bidirectional single-function equivalence
    `FuncSameProgEquiv` across ALL host helper tables! -/
theorem validateOptStepWithCert_sound {σ : Type} (sys : IRSyscallSem σ) (hMemset : MemsetSyscallSpec sys)
    (step : OptStep) (cert : OptStepCert) (h : validateOptStepWithCert step cert = true) :
    FuncSameProgEquiv sys step.before step.after := by
  unfold validateOptStepWithCert at h
  cases hk : step.kind <;> rw [hk] at h <;> cases cert <;> simp at h
  · exact checkForwardMaskStep_sound sys hMemset step.before step.after _ h
  · exact checkJumpThreadStep_sound sys step.before step.after _ _ h
  · exact checkDceStep_sound sys step.before step.after _ h
  · exact checkCfgCleanupStep_sound sys step.before step.after _ h
  · exact checkSwitchDispatchStep_sound sys step.before step.after h

theorem validateOptStep_sound {σ : Type} (sys : IRSyscallSem σ) (hMemset : MemsetSyscallSpec sys)
    (step : OptStep) (h : validateOptStep step = true) :
    FuncSameProgEquiv sys step.before step.after :=
  validateOptStepWithCert_sound sys hMemset step (produceOptStepCert step) h

/-- Validate a full sequence of certified optimization steps chaining `fRaw ↦* fOpt`.
    100% pure list-based & kernel-reducible via `decide`! -/
def validateFuncOptTrace (fRaw fOpt : Func) : List (OptStep × OptStepCert) → Bool
  | [] => decide (fRaw.params = fOpt.params) && decide (fRaw.blocks = fOpt.blocks) &&
          (fRaw.labelPrefix == fOpt.labelPrefix)
  | (s, c) :: rest =>
    decide (fRaw.params = s.before.params) && decide (fRaw.blocks = s.before.blocks) &&
    (fRaw.labelPrefix == s.before.labelPrefix) &&
    (s.before.labelPrefix == s.after.labelPrefix) &&
    validateOptStepWithCert s c &&
    validateFuncOptTrace s.after fOpt rest

private theorem funcSameProgEquiv_of_same_params_blocks {σ : Type} (sys : IRSyscallSem σ)
    (f1 f2 : Func) (hP : f1.params = f2.params) (hB : f1.blocks = f2.blocks) :
    FuncSameProgEquiv sys f1 f2 := by
  intro P
  have hEv : ∀ fuel bid st env, runIRBlocks P sys f1 fuel bid st env = runIRBlocks P sys f2 fuel bid st env := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _; unfold runIRBlocks; rfl
    | succ k ih =>
      intro bid st env
      unfold runIRBlocks; rw [hB]
      cases findBlock? f2.blocks.toList bid with
      | none => rfl
      | some blk =>
        dsimp only
        cases runIRBlocks.runIRStmts P sys k blk.stmts.toList st env with
        | refused => rfl
        | stuck => rfl
        | ok st1 env1 =>
          dsimp only
          cases evalIRTerm blk.term st1 with
          | ret _ | retTagWord _ _ | trap => rfl
          | jump tgt args =>
            dsimp only
            cases findBlock? f2.blocks.toList tgt with
            | none => rfl
            | some tb =>
              dsimp only; split
              · exact ih tgt _ env1
              · rfl
  have hInit : ∀ args mem sp ro, initFuncIRState f1 args mem sp ro = initFuncIRState f2 args mem sp ro := by
    intro args mem sp ro; unfold initFuncIRState; rw [hP]
  refine ⟨fun fuel args mem sp ro rb env o _ h => ⟨fuel, ?_⟩,
         fun fuel args mem sp ro rb env o _ h => ⟨fuel, ?_⟩⟩
  · rw [← hInit, ← hEv]
    exact h
  · rw [hInit, hEv]
    exact h

/-- **THEOREM (`validateFuncOptTrace` Soundness)**:
    Every validated trace `fRaw ↦* fOpt` preserves `labelPrefix`, `params.size`, and
    bidirectional `FuncSameProgEquiv`! -/
theorem validateFuncOptTrace_sound {σ : Type} (sys : IRSyscallSem σ) (hMemset : MemsetSyscallSpec sys)
    (fRaw fOpt : Func) (trace : List (OptStep × OptStepCert))
    (h : validateFuncOptTrace fRaw fOpt trace = true) :
    fRaw.labelPrefix = fOpt.labelPrefix ∧
    fRaw.params.size = fOpt.params.size ∧
    FuncSameProgEquiv sys fRaw fOpt := by
  induction trace generalizing fRaw with
  | nil =>
    unfold validateFuncOptTrace at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hP, hB⟩, hL⟩
    exact ⟨hL, congrArg Array.size hP, funcSameProgEquiv_of_same_params_blocks sys fRaw fOpt hP hB⟩
  | cons sc rest ih =>
    rcases sc with ⟨s, c⟩
    unfold validateFuncOptTrace at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hP, hB⟩, hL1⟩, hL2⟩, hStep⟩, hRest⟩
    have hEq0 := funcSameProgEquiv_of_same_params_blocks sys fRaw s.before hP hB
    have hEq1 := validateOptStepWithCert_sound sys hMemset s c hStep
    have ⟨hLRest, hPRest, hEqRest⟩ := ih s.after hRest
    have hStepPar : s.before.params.size = s.after.params.size := by
      unfold validateOptStepWithCert at hStep
      cases hk : s.kind <;> rw [hk] at hStep <;> cases c <;> simp at hStep
      · unfold checkForwardMaskStep checkForwardMaskHead at hStep
        simp only [Bool.and_eq_true, beq_iff_eq] at hStep; exact congrArg Array.size hStep.1.1.1.1.1
      · rw [checkJumpThreadStep_eq] at hStep; unfold checkJumpThreadStepWith at hStep; simp only [Bool.and_eq_true, beq_iff_eq] at hStep; exact congrArg Array.size hStep.1.1.1.1.1
      · rw [checkDceStep_eq] at hStep; unfold checkDceStepWith at hStep
        simp only [Bool.and_eq_true, beq_iff_eq] at hStep; exact congrArg Array.size hStep.1.1.1.1
      · rw [checkCfgCleanupStep_eq] at hStep; unfold checkCfgCleanupStepWith at hStep; simp only [Bool.and_eq_true, beq_iff_eq] at hStep; exact congrArg Array.size hStep.1.1.1.1.1
      · unfold checkSwitchDispatchStep at hStep; simp only [Bool.and_eq_true, beq_iff_eq] at hStep; exact congrArg Array.size hStep.1.1.1.1
    exact ⟨hL1.trans (hL2.trans hLRest), (congrArg Array.size hP).trans (hStepPar.trans hPRest),
           (hEq0.trans hEq1).trans hEqRest⟩

/-- Whole-program optimization certificate produced alongside `optimizeFuncWithTrace` + `removeDeadHelpers`. -/
structure OptProgramCert where
  entryTrace   : List (OptStep × OptStepCert)
  optHelpers   : Array Func                           -- optimized helpers BEFORE `removeDeadHelpers`
  helperTraces : List (List (OptStep × OptStepCert))  -- 1-to-1 trace for each helper in `rawProg.helpers`
  deriving Repr, Inhabited

/-- Run `Optimize.optimizeFuncWithTrace` on entry + all helpers, produce step certificates,
    then `removeDeadHelpers`, returning `(optProg, cert)` where `optProg` is IDENTICAL to what
    `Driver`/`Certify` produce! -/
def optimizeProgramWithCert (rawProg : Program) : Program × OptProgramCert :=
  let (optEntry, entrySteps) := optimizeFuncWithTrace rawProg.entry
  let entryTrace := entrySteps.map fun s => (s, produceOptStepCert s)
  let helperRes := rawProg.helpers.map optimizeFuncWithTrace
  let optHelpers := helperRes.map (·.1)
  let helperTraces := (helperRes.map fun (_, steps) => steps.map fun s => (s, produceOptStepCert s)).toList
  let midProg : Program := { rawProg with entry := optEntry, helpers := optHelpers }
  let finalProg := removeDeadHelpers midProg
  (finalProg, { entryTrace, optHelpers, helperTraces })

/-- Whole-program certified optimizer validator run by `--certify`!
    Checks:
    1. Entry trace `rawProg.entry ↦* optProg.entry` validates cleanly.
    2. Every helper trace `rawProg.helpers[i] ↦* cert.optHelpers[i]` validates cleanly.
    3. `optProg` is the exact `removeDeadHelpers` of `{ rawProg with entry := optProg.entry, helpers := cert.optHelpers }`. -/
def validateOptProgram (rawProg optProg : Program) (cert : OptProgramCert) : Bool :=
  let midProg : Program := { rawProg with entry := optProg.entry, helpers := cert.optHelpers }
  let pruned := removeDeadHelpers midProg
  (rawProg.helpers.size == cert.optHelpers.size) &&
  (cert.helperTraces.length == rawProg.helpers.size) &&
  validateFuncOptTrace rawProg.entry optProg.entry cert.entryTrace &&
  (List.zip (rawProg.helpers.toList.zip cert.optHelpers.toList) cert.helperTraces).all
    (fun ((hRaw, hOpt), tr) =>
      (hRaw.stackAllocBytes == hOpt.stackAllocBytes) &&
      validateFuncOptTrace hRaw hOpt tr) &&
  decide (optProg.entry.params = pruned.entry.params) &&
  decide (optProg.entry.blocks = pruned.entry.blocks) &&
  (optProg.helpers.size == pruned.helpers.size) &&
  (List.zip optProg.helpers.toList pruned.helpers.toList).all
    (fun (h1, h2) =>
      (h1.labelPrefix == h2.labelPrefix) &&
      decide (h1.params = h2.params) &&
      decide (h1.blocks = h2.blocks) &&
      (h1.stackAllocBytes == h2.stackAllocBytes)) &&
  (rawProg.rodata.data == optProg.rodata.data) &&
  (rawProg.entry.stackAllocBytes == optProg.entry.stackAllocBytes)

/-- Helper lemma extracting entry arity preservation from `validateOptProgram`. -/
theorem validateOptProgram_entry_params_eq {σ : Type} (sys : IRSyscallSem σ) (hMemset : MemsetSyscallSpec sys)
    (rawProg optProg : Program) (cert : OptProgramCert)
    (hValid : validateOptProgram rawProg optProg cert = true) :
    rawProg.entry.params.size = optProg.entry.params.size := by
  unfold validateOptProgram at hValid
  simp only [Bool.and_eq_true] at hValid
  exact (validateFuncOptTrace_sound sys hMemset rawProg.entry optProg.entry cert.entryTrace
    hValid.1.1.1.1.1.1.1.2).2.1

/-- **MAIN THEOREM (`validateOptProgram` Whole-Program End-to-End Soundness)**:
    Whenever `validateOptProgram rawProg optProg cert = true` and `sys` satisfies
    `MemsetSyscallSpec sys` (e.g. `CompileProofs.solanaSyscallSem` via `solanaSyscallSem_memsetSpec`),
    `rawProg` and `optProg` have **BIDIRECTIONALLY IDENTICAL** whole-program `evalIRProg`
    semantics across arbitrary interprocedural helper calls, memory states, and host environments,
    AND identical `.rodata` (`rawProg.rodata = optProg.rodata`) and entry stack allocation
    (`rawProg.entry.stackAllocBytes = optProg.entry.stackAllocBytes`)! -/
theorem validateOptProgram_endings {σ : Type} (sys : IRSyscallSem σ) (hMemset : MemsetSyscallSpec sys)
    (rawProg optProg : Program) (cert : OptProgramCert)
    (hValid : validateOptProgram rawProg optProg cert = true) :
    (∀ fuel inputPtr mem sp ro env (o : IREnd σ), o ≠ .stuck →
      runIRProg rawProg sys fuel inputPtr mem sp ro env = o →
      ∃ fuel', runIRProg optProg sys fuel' inputPtr mem sp ro env = o) ∧
    (∀ fuel inputPtr mem sp ro env (o : IREnd σ), o ≠ .stuck →
      runIRProg optProg sys fuel inputPtr mem sp ro env = o →
      ∃ fuel', runIRProg rawProg sys fuel' inputPtr mem sp ro env = o) ∧
    rawProg.rodata = optProg.rodata ∧
    rawProg.entry.stackAllocBytes = optProg.entry.stackAllocBytes := by
  unfold validateOptProgram at hValid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hValid
  rcases hValid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hHSz, hTrLen⟩, hEntryTr⟩, hHelpTr⟩, hPrEPar⟩, hPrEBlk⟩, hPrHSz⟩, hPrHAll⟩, hRodata⟩, hStack⟩
  let midProg : Program := { rawProg with entry := optProg.entry, helpers := cert.optHelpers }
  let pruned := removeDeadHelpers midProg
  have ⟨_, _, hEntryEq⟩ := validateFuncOptTrace_sound sys hMemset rawProg.entry optProg.entry cert.entryTrace hEntryTr
  -- Extract helper list correspondence between `rawProg.helpers` and `midProg.helpers` (`cert.optHelpers`)
  have hHelpPair : ∀ (l1 l2 : List Func) (trs : List (List (OptStep × OptStepCert))),
      l1.length = l2.length → trs.length = l1.length →
      (∀ x ∈ (l1.zip l2).zip trs, validateFuncOptTrace x.1.1 x.1.2 x.2 = true) →
      ∀ lbl,
        (findHelper? l1 lbl = none ∧ findHelper? l2 lbl = none) ∨
        (∃ h1 h2, findHelper? l1 lbl = some h1 ∧ findHelper? l2 lbl = some h2 ∧
                  h1.params.size = h2.params.size ∧ FuncSameProgEquiv sys h1 h2) := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 trs hL hT _ lbl
      cases l2 with | nil => exact Or.inl ⟨rfl, rfl⟩ | cons _ _ => simp at hL
    | cons x xs ih =>
      intro l2 trs hL hT hAll lbl
      cases l2 with
      | nil => simp at hL
      | cons y ys =>
        cases trs with
        | nil => simp at hT
        | cons tr trs' =>
          have hHead := hAll ((x, y), tr) (List.mem_cons_self ..)
          have ⟨hLblEq, hParEq, hEq⟩ := validateFuncOptTrace_sound sys hMemset x y tr hHead
          unfold findHelper?
          simp only [List.find?_cons, hLblEq]
          cases hM : (y.labelPrefix == lbl) with
          | true => exact Or.inr ⟨x, y, rfl, rfl, hParEq, hEq⟩
          | false =>
            exact ih ys trs' (by simpa using hL) (by simpa using hT)
              (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) lbl
  have hRawMid := hHelpPair rawProg.helpers.toList cert.optHelpers.toList cert.helperTraces
    (by simpa using hHSz) (by simpa using hTrLen) (fun p hp => (hHelpTr p hp).2)
  -- Lift `rawProg ↔ midProg` via universal interprocedural lifting!
  have hRawToMid : ∀ fuel inputPtr mem sp ro env (o : IREnd σ), o ≠ .stuck →
      runIRProg rawProg sys fuel inputPtr mem sp ro env = o →
      ∃ fuel', runIRProg midProg sys fuel' inputPtr mem sp ro env = o :=
    lift_sameProg_to_interproc_forward sys rawProg midProg
      (fun P => (hEntryEq P).1)
      (fun lbl h1 hf1 => by
        rcases hRawMid lbl with ⟨hn1, _⟩ | ⟨h1', h2, hf1', hf2, hPar, hEq⟩
        · rw [hf1] at hn1; cases hn1
        · rw [hf1] at hf1'; cases hf1'; exact ⟨h2, hf2, hPar.symm, fun P => (hEq P).1⟩)
      rfl
  have hMidToRaw : ∀ fuel inputPtr mem sp ro env (o : IREnd σ), o ≠ .stuck →
      runIRProg midProg sys fuel inputPtr mem sp ro env = o →
      ∃ fuel', runIRProg rawProg sys fuel' inputPtr mem sp ro env = o :=
    lift_sameProg_to_interproc_forward sys midProg rawProg
      (fun P => (hEntryEq P).2)
      (fun lbl h2 hf2 => by
        rcases hRawMid lbl with ⟨_, hn2⟩ | ⟨h1, h2', hf1, hf2', hPar, hEq⟩
        · rw [hf2] at hn2; cases hn2
        · rw [hf2] at hf2'; cases hf2'; exact ⟨h1, hf1, hPar, fun P => (hEq P).2⟩)
      rfl
  -- Connect `pruned ↔ optProg` (same entry & helper params/blocks!)
  have hPrOptPair : ∀ (l1 l2 : List Func), l1.length = l2.length →
      (∀ p ∈ l1.zip l2, p.1.labelPrefix = p.2.labelPrefix ∧ p.1.params = p.2.params ∧ p.1.blocks = p.2.blocks) →
      ∀ lbl,
        (findHelper? l1 lbl = none ∧ findHelper? l2 lbl = none) ∨
        (∃ h1 h2, findHelper? l1 lbl = some h1 ∧ findHelper? l2 lbl = some h2 ∧
                  h1.params.size = h2.params.size ∧ FuncSameProgEquiv sys h1 h2) := by
    intro l1
    induction l1 with
    | nil => intro l2 hL _ lbl; cases l2 with | nil => exact Or.inl ⟨rfl, rfl⟩ | cons _ _ => simp at hL
    | cons x xs ih =>
      intro l2 hL hAll lbl
      cases l2 with
      | nil => simp at hL
      | cons y ys =>
        have ⟨hL1, hP1, hB1⟩ := hAll (x, y) (List.mem_cons_self ..)
        unfold findHelper?; simp only [List.find?_cons]
        rw [hL1]
        cases hM : (y.labelPrefix == lbl) with
        | true => exact Or.inr ⟨x, y, rfl, rfl, congrArg Array.size hP1, funcSameProgEquiv_of_same_params_blocks sys x y hP1 hB1⟩
        | false => exact ih ys (by simpa using hL) (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) lbl
  have hOptPr := hPrOptPair optProg.helpers.toList pruned.helpers.toList (by simpa using hPrHSz)
    (fun p hp => ⟨(hPrHAll p hp).1.1.1, (hPrHAll p hp).1.1.2, (hPrHAll p hp).1.2⟩)
  have hEntryPrOpt := funcSameProgEquiv_of_same_params_blocks sys optProg.entry pruned.entry hPrEPar hPrEBlk
  have hPrToOpt : ∀ fuel inputPtr mem sp ro env (o : IREnd σ), o ≠ .stuck →
      runIRProg pruned sys fuel inputPtr mem sp ro env = o →
      ∃ fuel', runIRProg optProg sys fuel' inputPtr mem sp ro env = o :=
    lift_sameProg_to_interproc_forward sys pruned optProg
      (fun P => (hEntryPrOpt P).2)
      (fun lbl h2 hf2 => by
        rcases hOptPr lbl with ⟨_, hn2⟩ | ⟨h1, h2', hf1, hf2', hPar, hEq⟩
        · rw [hf2] at hn2; cases hn2
        · rw [hf2] at hf2'; cases hf2'; exact ⟨h1, hf1, hPar, fun P => (hEq P).2⟩)
      (ByteArray.ext hRodata)
  have hOptToPr : ∀ fuel inputPtr mem sp ro env (o : IREnd σ), o ≠ .stuck →
      runIRProg optProg sys fuel inputPtr mem sp ro env = o →
      ∃ fuel', runIRProg pruned sys fuel' inputPtr mem sp ro env = o :=
    lift_sameProg_to_interproc_forward sys optProg pruned
      (fun P => (hEntryPrOpt P).1)
      (fun lbl h1 hf1 => by
        rcases hOptPr lbl with ⟨hn1, _⟩ | ⟨h1', h2, hf1', hf2, hPar, hEq⟩
        · rw [hf1] at hn1; cases hn1
        · rw [hf1] at hf1'; cases hf1'; exact ⟨h2, hf2, hPar.symm, fun P => (hEq P).1⟩)
      (ByteArray.ext hRodata).symm
  -- Compose `rawProg ↔ midProg = pruned ↔ optProg` + `.rodata` and `stackAllocBytes` equality!
  refine ⟨?_, ?_, ByteArray.ext hRodata, hStack⟩
  · intro fuel inputPtr mem sp ro env o ho h
    rcases hRawToMid fuel inputPtr mem sp ro env o ho h with ⟨f1, hf1⟩
    rw [← removeDeadHelpers_runIRProg midProg sys f1 inputPtr mem sp ro env] at hf1
    exact hPrToOpt f1 inputPtr mem sp ro env o ho hf1
  · intro fuel inputPtr mem sp ro env o ho h
    rcases hOptToPr fuel inputPtr mem sp ro env o ho h with ⟨f1, hf1⟩
    rw [removeDeadHelpers_runIRProg midProg sys f1 inputPtr mem sp ro env] at hf1
    exact hMidToRaw f1 inputPtr mem sp ro env o ho hf1

/-- The halting runs of the two programs are the same (`validateOptProgram_endings`). -/
theorem validateOptProgram_sound {σ : Type} (sys : IRSyscallSem σ) (hMemset : MemsetSyscallSpec sys)
    (rawProg optProg : Program) (cert : OptProgramCert)
    (hValid : validateOptProgram rawProg optProg cert = true) :
    (∀ fuel inputPtr mem sp ro env rv mem' env',
      evalIRProg rawProg sys fuel inputPtr mem sp ro env = .halted rv mem' env' →
      ∃ fuel', evalIRProg optProg sys fuel' inputPtr mem sp ro env = .halted rv mem' env') ∧
    (∀ fuel inputPtr mem sp ro env rv mem' env',
      evalIRProg optProg sys fuel inputPtr mem sp ro env = .halted rv mem' env' →
      ∃ fuel', evalIRProg rawProg sys fuel' inputPtr mem sp ro env = .halted rv mem' env') ∧
    rawProg.rodata = optProg.rodata ∧
    rawProg.entry.stackAllocBytes = optProg.entry.stackAllocBytes := by
  obtain ⟨hFwd, hBwd, hRo, hStack⟩ := validateOptProgram_endings sys hMemset rawProg optProg cert hValid
  refine ⟨fun fuel inputPtr mem sp ro env rv mem' env' h => ?_,
    fun fuel inputPtr mem sp ro env rv mem' env' h => ?_, hRo, hStack⟩
  · rw [runIRProg_halted_iff] at h
    obtain ⟨fuel', h'⟩ := hFwd fuel inputPtr mem sp ro env _ (by simp) h
    exact ⟨fuel', (runIRProg_halted_iff ..).2 h'⟩
  · rw [runIRProg_halted_iff] at h
    obtain ⟨fuel', h'⟩ := hBwd fuel inputPtr mem sp ro env _ (by simp) h
    exact ⟨fuel', (runIRProg_halted_iff ..).2 h'⟩

/-- **COROLLARY (Exact Equivalence for `CompileProofs.solanaSyscallSem`)**:
    Specialized to LeanSVM's concrete Solana syscall semantics (`solanaSyscallSem`), discharging
    `MemsetSyscallSpec` unconditionally via `solanaSyscallSem_memsetSpec`! -/
theorem validateOptProgram_solana_sound
    (rawProg optProg : Program) (cert : OptProgramCert)
    (hValid : validateOptProgram rawProg optProg cert = true) :
    (∀ fuel inputPtr mem sp ro env rv mem' env',
      evalIRProg rawProg CompileProofs.solanaSyscallSem fuel inputPtr mem sp ro env = .halted rv mem' env' →
      ∃ fuel', evalIRProg optProg CompileProofs.solanaSyscallSem fuel' inputPtr mem sp ro env = .halted rv mem' env') ∧
    (∀ fuel inputPtr mem sp ro env rv mem' env',
      evalIRProg optProg CompileProofs.solanaSyscallSem fuel inputPtr mem sp ro env = .halted rv mem' env' →
      ∃ fuel', evalIRProg rawProg CompileProofs.solanaSyscallSem fuel' inputPtr mem sp ro env = .halted rv mem' env') ∧
    rawProg.rodata = optProg.rodata ∧
    rawProg.entry.stackAllocBytes = optProg.entry.stackAllocBytes :=
  validateOptProgram_sound CompileProofs.solanaSyscallSem solanaSyscallSem_memsetSpec rawProg optProg cert hValid

/-! ## 11. Concrete Non-Vacuity Witness Theorems (Zero Tautologies!) -/

/-- Non-trivial `SbfIR.Program` exercising `forwardOptPass` (constant prop, pow2 mul→shift,
    load-CSE, `sol_memset_` inline expansion, compare-branch fusion), `dcePass`, `cfgCleanupPass`
    (forwarding block & const-return tail merge), and `removeDeadHelpers` (prunes dead helper). -/
def witnessRawProg : Program :=
  { entry := {
      name := "witness_entry"
      labelPrefix := "witness_entry"
      params := #[0]
      nextVReg := 20
      stackAllocBytes := 16
      blocks := #[
        { id := 0, params := #[], stmts := #[
            .constImm 1 8,
            .binOp .mul64 2 0 1,        -- pow2 strength reduction → lsh64 2, 0, 3
            .constImm 3 0,
            .binOp .add64 4 2 3,        -- add 0 → mov 4, 2
            .constImm 5 42,             -- dead pure stmt → eliminated by DCE
            .constImm 6 0,
            .constImm 7 8,
            .stackAddr 8 (-8),
            .storeStackImm .b8 (-8) 0,
            .load .b8 9 0 0,
            .load .b8 10 0 0,           -- local load-CSE → mov 10, 9!
            .binOp .sub64 11 9 10       -- sub64 of equal regs → constImm 11 0!
          ], term := .br 11 2 #[] 1 #[] },
        { id := 1, params := #[], stmts := #[], term := .jmp 3 #[] },   -- forwarding trampoline
        { id := 2, params := #[], stmts := #[.constImm 12 1], term := .ret 12 },
        { id := 3, params := #[], stmts := #[.constImm 13 0], term := .ret 13 }
      ]
    }
    helpers := #[
      { name := "dead_unused_helper"
        labelPrefix := "dead_unused_helper"
        isEntry := false
        params := #[0]
        nextVReg := 2
        stackAllocBytes := 0
        blocks := #[{ id := 0, params := #[], stmts := #[.constImm 1 99], term := .ret 1 }] }
    ]
    rodata := ByteArray.empty }

/-- Concrete optimized program & multi-pass certificate witnessing:
    - Step 1 (`forwardOpt`): pow2 mul→shift (`binImm .lsh64`), `add 0 → mov`,
      local load-CSE (`load → mov`), `sub64 x x → constImm 0`, constant branch folding `br 0 → jmp 1`!
    - Step 2 (`dce`): eliminates all dead pure statements (`constImm`, `lsh64`, `mov`, etc.) while PRESERVING
      memory-effecting `storeStackImm` and trapping/aliasing `load`s!
    - Step 3 (`cfgCleanup`): collapses forwarding trampoline `0 → 1 → 3` directly to `0 → 3` and prunes unreachable blocks `1`, `2`!
    - Step 4 (`removeDeadHelpers`): prunes unreachable `dead_unused_helper`! -/
def witnessAfterFwd : Func :=
  { name := "witness_entry"
    labelPrefix := "witness_entry"
    params := #[0]
    nextVReg := 20
    stackAllocBytes := 16
    blocks := #[
      { id := 0, params := #[], stmts := #[
          .constImm 1 8,
          .binImm .lsh64 2 0 3,
          .constImm 3 0,
          .mov 4 2,
          .constImm 5 42,
          .constImm 6 0,
          .constImm 7 8,
          .stackAddr 8 (-8),
          .storeStackImm .b8 (-8) 0,
          .load .b8 9 0 0,
          .mov 10 9,
          .constImm 11 0
        ], term := .jmp 1 #[] },
      { id := 1, params := #[], stmts := #[], term := .jmp 3 #[] },
      { id := 2, params := #[], stmts := #[.constImm 12 1], term := .ret 12 },
      { id := 3, params := #[], stmts := #[.constImm 13 0], term := .ret 13 }
    ] }

def witnessAfterDce : Func :=
  { witnessAfterFwd with
    blocks := #[
      { id := 0, params := #[], stmts := #[
          .storeStackImm .b8 (-8) 0,
          .load .b8 9 0 0
        ], term := .jmp 1 #[] },
      { id := 1, params := #[], stmts := #[], term := .jmp 3 #[] },
      { id := 2, params := #[], stmts := #[.constImm 12 1], term := .ret 12 },
      { id := 3, params := #[], stmts := #[.constImm 13 0], term := .ret 13 }
    ] }

def witnessAfterCfg : Func :=
  { witnessAfterDce with
    blocks := #[
      { id := 0, params := #[], stmts := #[
          .storeStackImm .b8 (-8) 0,
          .load .b8 9 0 0
        ], term := .jmp 3 #[] },
      { id := 3, params := #[], stmts := #[.constImm 13 0], term := .ret 13 }
    ] }

def witnessOptProg : Program :=
  { entry := witnessAfterCfg, helpers := #[], rodata := ByteArray.empty }

/-- The certificate of the `forwardOpt` step of the witness. -/
def witnessFwdCert : ForwardMaskCert :=
  { table := .leaf, mentions := .leaf, blocks := .node (some
    { ids := [], mask := 0, edges := [[]], args := [] }) (.node none .leaf (.node (some
    { ids := [], mask := 0, edges := [], args := [] }) .leaf .leaf)) (.node (some
    { ids := [], mask := 0, edges := [[]], args := [] }) .leaf (.node (some
    { ids := [], mask := 0, edges := [], args := [] }) .leaf .leaf)) }

def witnessOptCert : OptProgramCert :=
  { entryTrace := [
      ({ kind := .forwardOpt, before := witnessRawProg.entry, after := witnessAfterFwd },
       .forwardMask witnessFwdCert),
      ({ kind := .dce,        before := witnessAfterFwd,      after := witnessAfterDce },
       .dce [0, 12, 13]),
      ({ kind := .cfgCleanup, before := witnessAfterDce,      after := witnessAfterCfg },
       .cfgCleanup [])
    ]
    optHelpers := witnessRawProg.helpers
    helperTraces := [[]] }

/-- **NON-VACUITY WITNESS 1 (`certifyLoweredProg`)**:
    `witnessRawProg` passes `certifyLoweredProg` in Lean's kernel (`decide`)! -/
theorem witnessRawProg_certifyLowered :
    certifyLoweredProg witnessRawProg = true := by
  decide

/-- **NON-VACUITY WITNESS 2 (`validateOptProgram` Across ForwardOpt + DCE + CFGCleanup + DeadHelperRemoval)**:
    Verifies a genuine 4-stage optimization (`forwardOpt` pow2 shift + `add 0` +
    load-CSE + branch folding → `dce` → `cfgCleanup` trampoline collapse + unreachable block pruning →
    `removeDeadHelpers`) completely inside Lean's kernel via `decide` (ZERO `ofReduceBool`/`trustCompiler`)! -/
theorem witnessRawProg_validateOpt :
    validateOptProgram witnessRawProg witnessOptProg witnessOptCert = true ∧
    witnessOptProg.helpers.size = 0 ∧
    witnessOptProg.entry.blocks.size = 2 := by
  decide

/-- **NON-VACUITY WITNESS 3 (Concrete End-to-End Semantic Equivalence Instantiation)**:
    Instantiates `validateOptProgram_solana_sound` on `witnessRawProg` and `witnessOptProg`
    with ZERO unproved hypotheses! -/
theorem witnessRawProg_opt_equiv :
    (∀ fuel inputPtr mem sp ro env rv mem' env',
      evalIRProg witnessRawProg CompileProofs.solanaSyscallSem fuel inputPtr mem sp ro env = .halted rv mem' env' →
      ∃ fuel', evalIRProg witnessOptProg CompileProofs.solanaSyscallSem fuel' inputPtr mem sp ro env = .halted rv mem' env') ∧
    (∀ fuel inputPtr mem sp ro env rv mem' env',
      evalIRProg witnessOptProg CompileProofs.solanaSyscallSem fuel inputPtr mem sp ro env = .halted rv mem' env' →
      ∃ fuel', evalIRProg witnessRawProg CompileProofs.solanaSyscallSem fuel' inputPtr mem sp ro env = .halted rv mem' env') ∧
    witnessRawProg.rodata = witnessOptProg.rodata ∧
    witnessRawProg.entry.stackAllocBytes = witnessOptProg.entry.stackAllocBytes :=
  validateOptProgram_solana_sound witnessRawProg witnessOptProg witnessOptCert witnessRawProg_validateOpt.1

/-- **NON-VACUITY REGRESSION WITNESS 4 (DAG `VRange` Join + Ascending Counting Loop)**:
    Combines:
    - A DAG join producing `v4 ∈ [3, 5]` (folding `v4 < 10` to an unconditional jump!), AND
    - An ascending counting loop `v7 := 0; while v7 < 8: call fn_body(v6, v7); v7 := v7 + 1`
      (mirroring `Percolator.LimitMatcher.handleCancelAll`'s `clearAllOrdersLoop d 0`), where
      `forwardOptPass` aliases loop-invariant `v6 ↦ v0`, fuses `cmp .ult + brCmpImm .eq 0 → brCmpImm .uge 8`,
      and folds `add64 v7 1 → binImm .add64 v7 1`.
    Regression-guards `computeForwardFactCert`'s Phase 2 `VRange` widening so exact DAG ranges are
    preserved while oscillating loop-counter ranges widen cleanly to `top` and converge! -/
def witnessLoopDagBefore : Func :=
  { name := "witnessLoopDag"
    params := #[0]
    blocks := #[
      { id := 0, params := #[], stmts := #[.constImm 1 3, .constImm 2 5],
        term := .br 0 1 #[1] 2 #[2] },
      { id := 1, params := #[3], stmts := #[],
        term := .jmp 3 #[3] },
      { id := 2, params := #[4], stmts := #[],
        term := .jmp 3 #[4] },
      { id := 3, params := #[5], stmts := #[.constImm 6 10, .cmp .ult 7 5 6, .constImm 8 0],
        term := .brCmpImm .eq 7 0 5 #[] 4 #[0, 8] },
      { id := 4, params := #[9, 10], stmts := #[.constImm 11 8, .cmp .ult 12 10 11],
        term := .brCmpImm .eq 12 0 5 #[] 6 #[] },
      { id := 5, params := #[], stmts := #[.constImm 13 0],
        term := .ret 13 },
      { id := 6, params := #[], stmts := #[.call none "fn_body" #[9, 10], .constImm 14 1, .binOp .add64 15 10 14],
        term := .jmp 4 #[9, 15] }
    ] }

def witnessLoopDagAfter : Func :=
  { witnessLoopDagBefore with
    blocks := #[
      { id := 0, params := #[], stmts := #[.constImm 1 3, .constImm 2 5],
        term := .br 0 1 #[1] 2 #[2] },
      { id := 1, params := #[3], stmts := #[],
        term := .jmp 3 #[3] },
      { id := 2, params := #[4], stmts := #[],
        term := .jmp 3 #[4] },
      { id := 3, params := #[5], stmts := #[.constImm 6 10, .constImm 7 1, .constImm 8 0],
        term := .jmp 4 #[0, 8] },
      { id := 4, params := #[9, 10], stmts := #[.constImm 11 8, .cmp .ult 12 10 11],
        term := .brCmpImm .uge 10 8 5 #[] 6 #[] },
      { id := 5, params := #[], stmts := #[.constImm 13 0],
        term := .ret 13 },
      { id := 6, params := #[], stmts := #[.call none "fn_body" #[0, 10], .constImm 14 1, .binImm .add64 15 10 1],
        term := .jmp 4 #[0, 15] }
    ] }

/-- The certificate: facts at the entries of blocks 1, 2, 3, 4 and 6. -/
def witnessLoopDagCert : ForwardMaskCert :=
  { table := .node (some (.isConst 3 3)) (.node none (.node none .leaf (.node (some (.inRange 5
    { lo := 3, hi := 5 })) .leaf .leaf)) (.node (some (.isConst 4 5)) .leaf .leaf)) (.node (some (.inRange 3
    { lo := 3, hi := 3 })) (.node none .leaf (.node (some (.isAlias 9 0)) .leaf .leaf)) (.node (some (.inRange 4
    { lo := 5, hi := 5 })) .leaf .leaf)), mentions := .node (some (.few [5])) (.node none (.node none .leaf
    (.node (some (.few [2, 3])) .leaf .leaf)) .leaf) (.node none (.node none (.node none .leaf (.node (some
    (.few [5])) .leaf .leaf)) (.node (some (.few [4])) .leaf .leaf)) (.node (some (.few [0, 1])) .leaf .leaf)),
    blocks := .node (some
    { ids := [], mask := 0, edges := [[(0, .chain []), (1, .chain [])], [(2, .chain []), (3, .chain [])]], args := [] }) (.node none
    (.node none .leaf (.node (some { ids := [5], mask := 32, edges := [[], []], args := [] }) .leaf .leaf))
    (.node (some { ids := [2, 3], mask := 12, edges := [[(4, .chain [])]], args := [[]] }) .leaf (.node (some
    { ids := [5], mask := 32, edges := [[(5, .chain [])]], args := [[5], []] }) .leaf .leaf))) (.node (some
    { ids := [0, 1], mask := 3, edges := [[(4, .chain [])]], args := [[]] }) (.node none .leaf (.node (some
    { ids := [], mask := 0, edges := [], args := [] }) .leaf .leaf)) (.node (some
    { ids := [4], mask := 16, edges := [[(5, .chain [])]], args := [] }) .leaf .leaf)) }

/-- Kernel-verified `checkForwardMaskStep` acceptance of `witnessLoopDagBefore → witnessLoopDagAfter`
    (preserves DAG range `v5 ∈ [3, 5]` while loop header `4` carries only the true invariant `v9 = v0`). -/
theorem witnessLoopDag_checkForwardOpt :
    checkForwardMaskStep witnessLoopDagBefore witnessLoopDagAfter witnessLoopDagCert = true := by
  decide

/-- Concrete end-to-end single-function semantic equivalence on `witnessLoopDagBefore → witnessLoopDagAfter`. -/
theorem witnessLoopDag_opt_equiv :
    FuncSameProgEquiv CompileProofs.solanaSyscallSem witnessLoopDagBefore witnessLoopDagAfter :=
  checkForwardMaskStep_sound CompileProofs.solanaSyscallSem solanaSyscallSem_memsetSpec
    witnessLoopDagBefore witnessLoopDagAfter witnessLoopDagCert
    witnessLoopDag_checkForwardOpt

-- Compile-time guard verifying `computeForwardFactCert` itself (the untrusted certificate producer!)
-- converges and certifies BOTH the DAG `VRange` join AND the ascending counting loop!
#guard validateOptStep { kind := .forwardOpt, before := witnessLoopDagBefore, after := witnessLoopDagAfter }
#guard (optimizeFuncWithTrace witnessLoopDagBefore).2.all validateOptStep

end LeanSVM.Compiler.OptimizeProofs
