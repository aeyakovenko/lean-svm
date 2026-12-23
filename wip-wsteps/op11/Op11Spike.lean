import Percolator.Core.Impl.TradeFill
import Percolator.Core.Impl.Portfolio
import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.PassedWalkCommand
import LeanSVM.Compiler.CertifyDriver
set_option autoImplicit false

open Lean Elab Term in
elab "unroll_reached " root:ident " [" ds:ident,* "] " t:term : term => do
  let w ← realizeGlobalConstNoOverload root
  let ids : Array Ident := ds.getElems ++ (LeanSVM.Verify.PassedWalk.reached (← getEnv) w).map mkIdent
  elabTerm (← `(unroll_entry_flat [$ids,*] $t)) none

namespace Op11Spike
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl
open LeanSVM.Verify.PassedWalk (layout findId up zeroWords checkRefs)
open LeanSVM.Verify.OfferCall (findFree)

/-! Core's records (`Percolator.Records`): a position is 96 bytes, a portfolio holds 8 from byte 136.

`run` words: 0 program id, 8 dex key, 16 markets, 24 last id, 40 and 48 records of the buyer and the seller found,
56 slot, 64 and 72 their credit, 80 and 88 their count of markets without a young price; from 224 the calculation's input and from 640 its output. -/

@[inline] def w (i : Ptr) (n : UInt64) : SolanaM UInt64 := loadU64 i (n * 8)
@[inline] def p (o : Ptr) (n v : UInt64) : SolanaM Unit := storeU64 o (n * 8) v

@[inline] def isActive (word0 : UInt64) : Bool := (word0 >>> 32) &&& 0xFF == 0

/-- A record: the side is the second byte of its first word, the units are one number. -/
@[inline] def posOf (word0 raw entryK unpaid mm im lock : UInt64) : TradeFill.Position :=
  let side := (word0 >>> 8) &&& 0xFF
  ⟨TradeFill.pick (side &&& 1) raw 0, TradeFill.pick (side &&& 2) raw 0, entryK, unpaid, mm, im, lock⟩

@[inline] def pos (i : Ptr) (n : UInt64) : SolanaM TradeFill.Position := do
  return posOf (← w i n) (← w i (n+1)) (← w i (n+2)) (← w i (n+3)) (← w i (n+4)) (← w i (n+5)) (← w i (n+6))

/-! ### A passed market: up to date, its credit, and whether its price is young -/

/-- The position is up to date in this market. An empty record passes. -/
@[inline] def upToDate (t : Settle.Terms) (long short : Settle.Side) (x : TradeFill.Position) (capital : UInt64) :
    Scalar Unit := do
  let side : Settle.Side := ⟨TradeFill.pick x.long long.k (TradeFill.pick x.short short.k 0),
    TradeFill.pick x.long long.contracts (TradeFill.pick x.short short.contracts 0),
    TradeFill.pick x.long long.units (TradeFill.pick x.short short.units 0)⟩
  let units ← checkedAdd x.long x.short
  let contracts ← Settle.contractsOf side units
  let mm ← Settle.marginFor t side units contracts t.mmBps
  let im ← Settle.marginFor t side units contracts t.imBps
  if units != 0 then Scalar.require (x.entryK == side.k) Err.invalidAccountData
  if units != 0 then Scalar.require (x.mm == mm) Err.invalidAccountData
  if units != 0 then Scalar.require (x.im == im) Err.invalidAccountData
  Scalar.require (x.lock ≤ x.mm) Err.invalidAccountData
  if capital != 0 then Scalar.require (x.lock == x.mm) Err.invalidAccountData

/-- Words of `i`: 0.. both sides, 6.. the money, 10.. the rules and the price, 17 the buyer's record, 24 the
seller's, 31 and 32 their capital, 33 the slot. `o`: the two credits and 1 if the price is not young. -/
@[inline, dsl_unroll] def lookCalc (i o : Ptr) : SolanaM Unit := do
  let long : Settle.Side := ⟨← w i 0, ← w i 1, ← w i 2⟩
  let short : Settle.Side := ⟨← w i 3, ← w i 4, ← w i 5⟩
  let money : Settle.Pool := ⟨← w i 6, ← w i 7, ← w i 8, ← w i 9⟩
  let word0 ← w i 14
  let t : Settle.Terms :=
    { mark := ← w i 10, imBps := ← w i 11, mmBps := ← w i 12, minMargin := ← w i 13, lendBps := word0 >>> 48
      active := isActive word0 }
  let x ← pos i 17
  let y ← pos i 24
  (upToDate t long short x (← w i 31)).run
  (upToDate t long short y (← w i 32)).run
  p o 0 (← (Settle.credit t money x.unpaid).run)
  p o 1 (← (Settle.credit t money y.unpaid).run)
  let young := Portfolio.young t.mark (← w i 33) (← w i 15) (← w i 16)
  p o 2 (if t.active && !young then 1 else 0)

/-! ### The trade -/

/-- Words of `i`: 0.. both sides, 6.. the money, 10 open positions, 11 fees, 12 premium, 13.. the rules, 21 and 28
the records, 35 and 39 the two purses, 43 and 44 the other credit, 45 and 46 "all other prices young", 47 quantity,
48 price, 49 and 50 "only reduce", 51 "the traded price is not young". -/
@[inline, dsl_unroll] def tradeCalc (i o : Ptr) : SolanaM Unit := do
  let word0 ← w i 17
  let feeBps ← w i 18
  let t : TradeStep.Terms :=
    { mark := ← w i 13, imBps := ← w i 14, mmBps := ← w i 15, minMargin := ← w i 16, lendBps := word0 >>> 48
      active := isActive word0, feeBps, maxContracts := ← w i 19, maxMoveBps := ← w i 20
      premium := feeBps != 0 }
  let m : TradeFill.Book := ⟨⟨← w i 0, ← w i 1, ← w i 2⟩, ⟨← w i 3, ← w i 4, ← w i 5⟩,
    ⟨← w i 6, ← w i 7, ← w i 8, ← w i 9⟩, ← w i 10, ← w i 11, ← w i 12⟩
  let x ← pos i 21
  let y ← pos i 28
  let a : TradeFill.Purse := ⟨← w i 35, ← w i 36, ← w i 37, ← w i 38, ⟨0, 0, 0, 0, false⟩⟩
  let b : TradeFill.Purse := ⟨← w i 39, ← w i 40, ← w i 41, ← w i 42, ⟨0, 0, 0, 0, false⟩⟩
  let qty ← w i 47
  let price ← w i 48
  let stale ← w i 51
  let status := (word0 >>> 32) &&& 0xFF
  (Scalar.require (t.mark != 0 && status ≤ 1) Err.invalidAccountData).run
  (Scalar.require (price ≤ 1000000000000) Err.invalidInstructionData).run
  let heldShort ← (TradeFill.worth m.short x.short).run
  let heldLong ← (TradeFill.worth m.long y.long).run
  (Scalar.require ((← w i 49) == 0 || qty ≤ heldShort) Err.invalidArgument).run
  (Scalar.require ((← w i 50) == 0 || qty ≤ heldLong) Err.invalidArgument).run
  let closes := Settle.least qty (Settle.least heldShort heldLong)
  (Scalar.require (qty ≤ closes || stale == 0) PErr.oracleStale).run
  let youngA := (← w i 45) != 0 && stale == 0
  let youngB := (← w i 46) != 0 && stale == 0
  let (m, (u, a), (v, b)) ← (TradeFill.single t youngA youngB (← w i 43) (← w i 44) ⟨4, qty, price⟩ m x y a b).run
  p o 0 m.long.contracts; p o 1 m.long.units; p o 2 m.short.contracts; p o 3 m.short.units; p o 4 m.pool.cash
  p o 5 m.pool.insurance; p o 6 m.pool.owed; p o 7 m.pool.lent; p o 8 m.openLegs; p o 9 m.fees; p o 10 m.premium
  p o 20 (1 + TradeFill.pick u.long 256 (TradeFill.pick u.short 512 0)); p o 21 (u.long + u.short); p o 22 u.entryK
  p o 23 u.unpaid; p o 24 u.mm; p o 25 u.im; p o 26 u.lock
  p o 30 (1 + TradeFill.pick v.long 256 (TradeFill.pick v.short 512 0)); p o 31 (v.long + v.short); p o 32 v.entryK
  p o 33 v.unpaid; p o 34 v.mm; p o 35 v.im; p o 36 v.lock
  p o 40 a.free; p o 41 a.locked; p o 42 a.allMm; p o 43 a.allIm
  p o 44 b.free; p o 45 b.locked; p o 46 b.allMm; p o 47 b.allIm

@[noinline] def lookF (i o : Ptr) : SolanaM Unit :=
  unroll_reached lookCalc [w, p, pos, checkedAdd, checkedSub, mulDivCeil, mulDivFloor, bpsCeil, bpsFloor]
    (lookCalc i o)

@[noinline] def tradeF (i o : Ptr) : SolanaM Unit :=
  unroll_reached tradeCalc [w, p, pos, checkedAdd, checkedSub, mulDivCeil, mulDivFloor, bpsCeil, bpsFloor]
    (tradeCalc i o)

/-! ### The accounts -/

/-- `n` words from `src` to `dst`: `(from, to)`. -/
@[inline, dsl_unroll] def copyWords (src dst : Ptr) : List (UInt64 × UInt64) → SolanaM Unit
  | [] => pure ()
  | (a, b) :: rest => do
    storeU64 dst b (← loadU64 src a)
    copyWords src dst rest

/-- Store 0 at these offsets. -/
@[inline, dsl_unroll] def zeroList (dst : Ptr) : List UInt64 → SolanaM Unit
  | [] => pure ()
  | o :: rest => do
    storeU64 dst o 0
    zeroList dst rest

/-- The position record with this id, which must hold the key; 8 if there is none. -/
@[inline, dsl_unroll] def findAt (first id : UInt64) (key : Ptr) : SolanaM UInt64 := do
  let j ← findId first 8 (layout 96 0 8) id 0
  if j < 8 then
    SolanaM.require (← pubkeyEq (first + j * 96 + 16) key) Err.invalidAccountData
  return j

/-- A record's numbers, or zeros if the portfolio holds none. -/
@[inline, dsl_unroll] def copyRecord (first j : UInt64) (dst : Ptr) : SolanaM Unit := do
  if j < 8 then
    copyWords (first + j * 96) dst [(0, 0), (48, 8), (56, 16), (64, 24), (72, 32), (80, 40), (88, 48)]
  else
    zeroList dst [0, 8, 16, 24, 32, 40, 48]

/-- A passed market: program-owned, a market of this dex, its number above the last one. -/
@[inline, dsl_unroll] def lookBody (acc dataA dataB run : UInt64) : SolanaM Unit := do
  let acc : AccountView := acc
  AccountView.requireNonDup acc Err.invalidAccountData
  SolanaM.require ((← AccountView.lamports acc) != 0) Err.accountNotRentExempt
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr acc) (← loadU64 run 0)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen acc) >= 424) Err.invalidAccountData
  let data := AccountView.dataPtr acc
  SolanaM.require ((← loadU32 data 0) == 0x50544B4D) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (data + 16) (← loadU64 run 8)) Err.invalidAccountData
  let id ← loadU64 data 8
  SolanaM.require ((← loadU64 run 24) < id) Err.invalidArgument
  storeU64 run 24 id
  let firstA := dataA + 136
  let firstB := dataB + 136
  let jA ← findAt firstA id (AccountView.keyPtr acc)
  let jB ← findAt firstB id (AccountView.keyPtr acc)
  SolanaM.require (jA < 8 || jB < 8) Err.invalidArgument
  storeU64 run 40 ((← loadU64 run 40) + LeanSVM.Verify.OfferCall.pick jA 8 1 0)
  storeU64 run 48 ((← loadU64 run 48) + LeanSVM.Verify.OfferCall.pick jB 8 1 0)
  let inp := run + 224
  let out := run + 640
  copyWords data inp
    [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 48), (368, 56), (376, 64), (384, 72),
     (280, 80), (208, 88), (216, 96), (256, 104), (0, 112), (288, 120), (264, 128)]
  copyRecord firstA jA (inp + 136)
  copyRecord firstB jB (inp + 192)
  copyWords dataA inp [(104, 248)]
  copyWords dataB inp [(104, 256)]
  copyWords run inp [(56, 264)]
  lookF inp out
  storeU64 run 64 (← checkedAdd64 (← loadU64 run 64) (← loadU64 out 0))
  storeU64 run 72 (← checkedAdd64 (← loadU64 run 72) (← loadU64 out 8))
  let stale ← loadU64 out 16
  storeU64 run 80 ((← loadU64 run 80) + stale * LeanSVM.Verify.OfferCall.pick jA 8 1 0)
  storeU64 run 88 ((← loadU64 run 88) + stale * LeanSVM.Verify.OfferCall.pick jB 8 1 0)

@[noinline] def lookOne (acc dataA dataB run : UInt64) : SolanaM Unit :=
  unroll_reached lookBody [lookBody, copyWords, copyRecord, zeroList, findAt] (lookBody acc dataA dataB run)

def lookLoop (acc dataA dataB run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    lookOne acc dataA dataB run
    lookLoop (← AccountView.nextCursor acc) dataA dataB run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

/-- The record of the traded market in one portfolio: the one found, or a free place. -/
@[inline, dsl_unroll] def placeAt (first j : UInt64) : SolanaM UInt64 := do
  if j < 8 then return j
  else
    let f ← findFree first 96 0 8 0
    SolanaM.require (f < 8) Err.invalidArgument
    return f

/-- Write a record back: the key and the number are written again, and a record with nothing left is cleared, after
all other stores. -/
@[inline, dsl_unroll] def putRecord (r id : UInt64) (key out : Ptr) : SolanaM Unit := do
  storeU64 r 8 id
  storeU64 r 16 (← loadU64 key 0)
  storeU64 r 24 (← loadU64 key 8)
  storeU64 r 32 (← loadU64 key 16)
  storeU64 r 40 (← loadU64 key 24)
  copyWords out r [(0, 0), (8, 48), (16, 56), (24, 64), (32, 72), (40, 80), (48, 88)]
  let units ← loadU64 out 8
  let unpaid ← loadU64 out 24
  let lock ← loadU64 out 48
  if (units ||| unpaid ||| lock) == 0 then zeroWords r 0 12

@[inline, dsl_unroll] def tradeBody (mkt dataA dataB run ix : UInt64) : SolanaM Unit := do
  let mkt : AccountView := mkt
  let data := AccountView.dataPtr mkt
  let key := AccountView.keyPtr mkt
  let id ← loadU64 data 8
  let firstA := dataA + 136
  let firstB := dataB + 136
  let jA ← findAt firstA id key
  let jB ← findAt firstB id key
  let usedA ← LeanSVM.Verify.PassedWalk.countUsed firstA 8 (layout 96 0 8) 0 0
  let usedB ← LeanSVM.Verify.PassedWalk.countUsed firstB 8 (layout 96 0 8) 0 0
  SolanaM.require (usedA == (← loadU64 run 40) + LeanSVM.Verify.OfferCall.pick jA 8 1 0) Err.invalidArgument
  SolanaM.require (usedB == (← loadU64 run 48) + LeanSVM.Verify.OfferCall.pick jB 8 1 0) Err.invalidArgument
  let inp := run + 224
  let out := run + 640
  copyWords data inp
    [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 48), (368, 56), (376, 64), (384, 72),
     (352, 80), (400, 88), (296, 96), (280, 104), (208, 112), (216, 120), (256, 128), (0, 136), (232, 144),
     (248, 152), (240, 160)]
  copyRecord firstA jA (inp + 168)
  copyRecord firstB jB (inp + 224)
  copyWords dataA inp [(104, 280), (112, 288), (120, 296), (128, 304)]
  copyWords dataB inp [(104, 312), (112, 320), (120, 328), (128, 336)]
  copyWords run inp [(64, 344), (72, 352)]
  storeU64 inp 360 (if (← loadU64 run 80) == 0 then 1 else 0)
  storeU64 inp 368 (if (← loadU64 run 88) == 0 then 1 else 0)
  storeU64 inp 376 (← loadU64 ix 3)
  storeU64 inp 384 (← loadU64 ix 11)
  storeU64 inp 392 (← loadU8 ix 1).toUInt64
  storeU64 inp 400 (← loadU8 ix 2).toUInt64
  let young := Portfolio.young (← loadU64 data 280) (← loadU64 run 56) (← loadU64 data 288) (← loadU64 data 264)
  let active := isActive (← loadU64 data 0)
  storeU64 inp 408 (if active && !young then 1 else 0)
  tradeF inp out
  let pA ← placeAt firstA jA
  copyWords out data
    [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40, 368), (48, 376), (56, 384), (64, 352), (72, 400),
     (80, 296)]
  putRecord (firstA + pA * 96) id key (out + 160)
  let pB ← placeAt firstB jB
  putRecord (firstB + pB * 96) id key (out + 240)
  copyWords out dataA [(320, 104), (328, 112), (336, 120), (344, 128)]
  copyWords out dataB [(352, 104), (360, 112), (368, 120), (376, 128)]

@[noinline] def tradeOne (mkt dataA dataB run ix : UInt64) : SolanaM Unit :=
  unroll_reached tradeBody [tradeBody, copyWords, copyRecord, zeroList, findAt, placeAt, putRecord] (tradeBody mkt dataA dataB run ix)

/-- dex, market, buyer, seller, their owners. -/
def specs : List (Fin 6 × AccountSpec (Fin 6)) :=
  [(0, { owner := .program, minSize := 80, tag := some (0, 0x58454450) }),
   (1, { writable := true, owner := .program, minSize := 424, tag := some (0, 0x50544B4D) }),
   (2, { writable := true, owner := .program, minSize := 904, tag := some (0, 0x4F4C4650) }),
   (3, { writable := true, owner := .program, minSize := 904, tag := some (0, 0x4F4C4650) })]

def read : Query (Fin 6) 19 Unit := do
  Query.check (← Query.signer 4) Err.missingRequiredSignature
  Query.check (← Query.signer 5) Err.missingRequiredSignature
  Query.check (!(← Query.same (.account 4) (.account 5))) Err.invalidArgument
  Query.check (← Query.same (.field 1 16) (.account 0)) Err.invalidAccountData
  Query.check (← Query.same (.field 2 8) (.account 0)) Err.invalidAccountData
  Query.check (← Query.same (.field 3 8) (.account 0)) Err.invalidAccountData
  Query.check (← Query.same (.field 2 40) (.account 4)) Err.illegalOwner
  Query.check (← Query.same (.field 3 40) (.account 5)) Err.illegalOwner

/-- The loop is passed in. -/
@[inline, dsl_unroll] def main (walk : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (input : Ptr) :
    SolanaM Unit :=
  withPrefixTrailing 6 input Err.invalidAccountData fun cur => do
    let slot ← LeanSVM.getClockSlot
    SolanaM.require (cur.ix.len == 19) Err.invalidInstructionData
    (guardedRead specs Err.invalidAccountData [(2, 3)] read).run cur
    let k := cur.rest.count
    SolanaM.require (k <= 15) Err.invalidArgument
    let run ← stackAlloc 1024
    zeroWords run 0 28
    storeU64 run 0 cur.pid
    storeU64 run 8 (AccountView.keyPtr (cur.slot 0))
    storeU64 run 16 k
    storeU64 run 56 slot
    let dataA := AccountView.dataPtr (cur.slot 2)
    let dataB := AccountView.dataPtr (cur.slot 3)
    walk cur.rest.start dataA dataB run 0
    tradeOne (cur.slot 1) dataA dataB run cur.ix.ptr

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached main [main, zeroWords] (main lookLoop input)

end Op11Spike
