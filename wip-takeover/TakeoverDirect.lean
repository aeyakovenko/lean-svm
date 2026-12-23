import Percolator.Core.Impl.Takeover
import Percolator.Core.Impl.Portfolio
import LeanSVM.Verify.OfferCallCopy
import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.PassedWalkCommand
import LeanSVM.Compiler.CertifyDriver
set_option autoImplicit false

open Lean Elab Term in
elab "unroll_reached " root:ident " [" ds:ident,* "] " t:term : term => do
  let w ← realizeGlobalConstNoOverload root
  let ids : Array Ident := ds.getElems ++ (LeanSVM.Verify.PassedWalk.reached (← getEnv) w).map mkIdent
  elabTerm (← `(unroll_entry_flat [$ids,*] $t)) none

/-! Op 12 mode 1, a takeover, as another instance of wsteps's Op 11 frame. A spike: no proofs.

Accounts: dex, taker's portfolio, the loser's portfolio, the taker's owner (signs), then every market in which either
holds a position, the traded one among them. Data: opcode, one byte, then per market `[traded : u8, 0, asks : u64, 8
unused]`. Exactly one market is traded. -/
namespace TakeoverDirect
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.OfferCall
open LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl
open LeanSVM.Verify.PassedWalk (View Table)

/-! ### The calculation, apart -/

/-! ### Core's records (core-landing, `Percolator.Records`) -/


/-- The header of both portfolios: free money, locked money and both margins; taker `T`, loser `M`. -/
structure Read where
  (capT lockT mmT imT capM lockM mmM imM : UInt64)

/-- `gains`: what the loser's unpaid gains count. `aT` has bit 32 set if a market of the taker has no young price. `aM`
holds the clock slot in its upper half. `done` counts the traded markets. -/
structure St where
  (capT lockT mmT imT capM lockM mmM imM gains aT aM done : UInt64)

structure Held where
  (lock mm raw unpaid : UInt64)

structure Sums where
  (capT lockT mmT imT capM lockM mmM imM : UInt64)

structure Top where
  (lock raw unpaid : UInt64)
  s : St

structure Order where
  (traded : UInt8)
  (asks : UInt64)

@[inline] instance : InMemory Read :=
  InMemory.iso (fun x => (x.capT, x.lockT, x.mmT, x.imT, x.capM, x.lockM, x.mmM, x.imM))
    (fun (a, b, c, d, e, f, g, h) => ⟨a, b, c, d, e, f, g, h⟩) (fun _ => rfl)
@[inline] instance : InMemory St :=
  InMemory.iso (fun x => (x.capT, x.lockT, x.mmT, x.imT, x.capM, x.lockM, x.mmM, x.imM, x.gains, x.aT, x.aM, x.done))
    (fun (a, b, c, d, e, f, g, h, i, j, k, l) => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩) (fun _ => rfl)

def holdings (account : Fin 4) : Table 4 :=
  { acc := account, first := 136, size := 96, count := 8, used := 0, id := 8, key := 16, accId := 8 }

structure MarketAsk where
  (id : UInt64)
  (long short : Settle.Side)
  (cash insurance owed lent mark imBps mmBps minMargin word0 lastSlot maxStale : UInt64)

structure Pos where
  (long short entryK unpaid mm im lock : UInt64)

/-- A record: the side is the second byte of its first word, the units are one number. -/
@[inline] def posOf (w raw entryK unpaid mm im lock : UInt64) : Pos :=
  let side := (w >>> 8) &&& 0xFF
  ⟨TradeFill.pick (side &&& 1) raw 0, TradeFill.pick (side &&& 2) raw 0, entryK, unpaid, mm, im, lock⟩

def marketAsk : View 424 MarketAsk := do
  let long : Settle.Side := ⟨← View.u64 304, ← View.u64 320, ← View.u64 336⟩
  let short : Settle.Side := ⟨← View.u64 312, ← View.u64 328, ← View.u64 344⟩
  return ⟨← View.u64 8, long, short, ← View.u64 360, ← View.u64 368, ← View.u64 376, ← View.u64 384, ← View.u64 280,
    ← View.u64 208, ← View.u64 216, ← View.u64 256, ← View.u64 0, ← View.u64 288, ← View.u64 264⟩

def posAsk : View 96 Pos := do
  return posOf (← View.u64 0) (← View.u64 48) (← View.u64 56) (← View.u64 64) (← View.u64 72) (← View.u64 80)
    (← View.u64 88)

def order : View 18 Order := do
  return ⟨← View.u8 0, ← View.u64 2⟩

@[inline] def sideOf (m : MarketAsk) (p : Pos) : Settle.Side :=
  ⟨TradeFill.pick p.long m.long.k (TradeFill.pick p.short m.short.k 0), TradeFill.pick p.long m.long.contracts (TradeFill.pick p.short m.short.contracts 0),
    TradeFill.pick p.long m.long.units (TradeFill.pick p.short m.short.units 0)⟩

@[inline] def isActive (word0 : UInt64) : Bool := (word0 >>> 32) &&& 0xFF == 0

/-- The position is up to date in this market. An empty record passes. -/
@[inline] def upToDate (m : MarketAsk) (p : Pos) (capital : UInt64) : Scalar Unit := do
  let side := sideOf m p
  let units ← checkedAdd p.long p.short
  let contracts ← Settle.contractsOf side units
  let t : Settle.Terms :=
    { mark := m.mark, imBps := m.imBps, mmBps := m.mmBps, minMargin := m.minMargin, lendBps := 0, active := true }
  let mm ← Settle.marginFor t side units contracts m.mmBps
  let im ← Settle.marginFor t side units contracts m.imBps
  if units != 0 then Scalar.require (p.entryK == side.k) Err.invalidAccountData
  if units != 0 then Scalar.require (p.mm == mm) Err.invalidAccountData
  if units != 0 then Scalar.require (p.im == im) Err.invalidAccountData
  Scalar.require (p.lock ≤ p.mm) Err.invalidAccountData
  if capital != 0 then Scalar.require (p.lock == p.mm) Err.invalidAccountData

/-- What an unpaid gain counts towards the initial margins (wmain's `Settle.credit`). -/
@[inline] def creditOf (active : Bool) (word0 cash insurance owed lent unpaid : UInt64) : Scalar UInt64 := do
  let all := insurance + Settle.least lent (Settle.most - insurance)
  let limit ← bpsFloor all (word0 >>> 48)
  let funds ← checkedAdd cash (Settle.least insurance (Settle.excess limit lent))
  Scalar.ite (!active || owed = 0) (Scalar.pure 0) (Settle.shareDown unpaid (Settle.least funds owed) owed)

/-- 1 if the market is active and has no young price. -/
@[inline] def staleOf (m : MarketAsk) (slot : UInt64) : UInt64 :=
  if isActive m.word0 && !(Portfolio.young m.mark slot m.lastSlot m.maxStale) then 1 else 0

/-- Every market: both positions are up to date, the loser's gain is added up, and the taker's price age. -/
@[inline] def lookCalc (capT capM qty slot aT gains : UInt64) (m : MarketAsk) (p q : Pos) :
    Scalar (UInt64 × UInt64) := do
  let stale := staleOf m slot
  let inT := TradeFill.pick (p.long ||| p.short ||| qty) 1 0
  let aT := aT ||| ((stale &&& inT) <<< 32)
  upToDate m p capT
  upToDate m q capM
  let k ← creditOf (isActive m.word0) m.word0 m.cash m.insurance m.owed m.lent q.unpaid
  return (aT, ← checkedAdd gains k)

def reads : Reads 4 2 96 424 18 Read MarketAsk Pos Order where
  specs := [(0, { owner := .program, minSize := 80, exactSize := some 80, tag := some (0, 0x58454450) }),
            (1, { writable := true, owner := .program, minSize := 904, exactSize := some 904, tag := some (0, 0x4F4C4650) }),
            (2, { writable := true, owner := .program, minSize := 904, exactSize := some 904, tag := some (0, 0x4F4C4650) })]
  distinct := [(1, 2)]
  read := do
    Query.check (← Query.signer 3) Err.missingRequiredSignature
    Query.check (← Query.same (.field 1 8) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 2 8) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 1 40) (.account 3)) Err.illegalOwner
    return ⟨← Query.word 1 104, ← Query.word 1 112, ← Query.word 1 120, ← Query.word 1 128,
      ← Query.word 2 104, ← Query.word 2 112, ← Query.word 2 120, ← Query.word 2 128⟩
  market := { owner := .program, writable := true, minSize := 424, exactSize := some 424, tag := some (0, 0x50544B4D) }
  backRefs := [(16, 0)]
  taker := holdings 1
  maker := holdings 2
  row := marketAsk
  position := posAsk
  legFirst := 2
  leg := order
  size o := o.traded.toUInt64

/-- Nothing is asked: the legs say which market and how much. -/
def asks : Asks 4 2 0 Read MarketAsk Pos Order Unit Unit St Unit where
  start a slot := ⟨a.capT, a.lockT, a.mmT, a.imT, a.capM, a.lockM, a.mmM, a.imM, 0, 0, slot <<< 32, 0⟩
  look s _ o m p q := do
    let (aT, gains) ← lookCalc s.capT s.capM o.traded.toUInt64 (s.aM >>> 32) s.aT s.gains m p q
    return { s with aT, gains }
  offer _ _ _ _ _ _ := Scalar.pure ()
  offerWords _ := .nil
  headSize := 0
  offerSize := 0
  head _ _ _ := .nil
  program := 0
  accounts := []
  answerSpecs := []
  answer _ := Pure.pure ()
  answers := 0
  answerFirst := 0
  record := Pure.pure ()

/-! ### The step on one traded market -/

/-- The numbers of a market that a fill reads. -/
structure Mkt where
  (kL cL uL kS cS uS : UInt64)
  (cash insurance owed lent openLegs fees premium : UInt64)
  (mark imBps mmBps minMargin word0 feeBps maxContracts maxMoveBps lastSlot maxStale liqFeeBps : UInt64)

def mktView : View 424 Mkt := do
  return ⟨← View.u64 304, ← View.u64 320, ← View.u64 336, ← View.u64 312, ← View.u64 328, ← View.u64 344,
    ← View.u64 360, ← View.u64 368, ← View.u64 376, ← View.u64 384, ← View.u64 352, ← View.u64 400, ← View.u64 296,
    ← View.u64 280, ← View.u64 208, ← View.u64 216, ← View.u64 256, ← View.u64 0, ← View.u64 232, ← View.u64 248,
    ← View.u64 240, ← View.u64 288, ← View.u64 264,
    ← View.u64 224⟩

@[inline] def positionOf (x : Pos) : TradeFill.Position :=
  ⟨x.long, x.short, x.entryK, x.unpaid, x.mm, x.im, x.lock⟩

/-- What the takeover gives: the market, the loser's position and the taker's, and the free money of both. -/
structure Filled where
  (book : TradeFill.Book) (x y : TradeFill.Position) (freeT freeM : UInt64)

/-- `x` is the loser's position, `y` the taker's. -/
@[inline] def takeCalc (slot asked aT gains capT lockT mmT imT capM lockM mmM imM : UInt64) (w : Mkt)
    (x y : TradeFill.Position) : Scalar Filled := do
  let status := (w.word0 >>> 32) &&& 0xFF
  let t : TradeStep.Terms :=
    { mark := w.mark, imBps := w.imBps, mmBps := w.mmBps, minMargin := w.minMargin, lendBps := w.word0 >>> 48
      active := isActive w.word0, feeBps := w.feeBps, maxContracts := w.maxContracts, maxMoveBps := w.maxMoveBps
      premium := false }
  let m : TradeFill.Book :=
    ⟨⟨w.kL, w.cL, w.uL⟩, ⟨w.kS, w.cS, w.uS⟩, ⟨w.cash, w.insurance, w.owed, w.lent⟩, w.openLegs, w.fees, w.premium⟩
  Scalar.require (t.mark != 0 && status ≤ 1) Err.invalidAccountData
  let young := ((aT >>> 32) &&& 1) == 0 && Portfolio.young t.mark slot w.lastSlot w.maxStale
  let none_ : TradeFill.Tally := ⟨0, 0, 0, 0, false⟩
  let (m, (x, p), (y, q)) ← Takeover.takeOver t w.liqFeeBps asked gains young m x y
    ⟨capM, lockM, mmM, imM, none_⟩ ⟨capT, lockT, mmT, imT, none_⟩
  return ⟨m, x, y, q.free, p.free⟩

/-- A record again: in use, its side, the units. -/
@[inline] def legWords (x : TradeFill.Position) : LeanSVM.Writes :=
  .put 0 (1 + TradeFill.pick x.long 256 (TradeFill.pick x.short 512 0)) <| .put 48 (x.long + x.short) <|
  .put 56 x.entryK <| .put 64 x.unpaid <| .put 72 x.mm <| .put 80 x.im <| .put 88 x.lock .nil

@[inline] def bookWords (m : TradeFill.Book) : LeanSVM.Writes :=
  .put 320 m.long.contracts <| .put 336 m.long.units <| .put 328 m.short.contracts <| .put 344 m.short.units <|
  .put 360 m.pool.cash <| .put 368 m.pool.insurance <| .put 376 m.pool.owed <| .put 384 m.pool.lent <|
  .put 352 m.openLegs <| .put 400 m.fees <| .put 296 m.premium .nil

structure Stepped where
  (filled : Filled) (next : St)

def stepCalc (s : St) (o : Order) (w : Mkt) (x y : TradeFill.Position) : Scalar Stepped := do
  let v ← takeCalc (s.aM >>> 32) o.asks s.aT s.gains s.capT s.lockT s.mmT s.imT s.capM s.lockM s.mmM s.imM w y x
  let done ← checkedAdd s.done 1
  return ⟨v, { s with capT := v.freeT, capM := v.freeM, done }⟩

def perAnswer : PerAnswer 96 424 Mkt TradeFill.Position Order Unit Unit St Stepped where
  row := mktView
  position := do return positionOf (← posAsk)
  step s _ o _ w x y := stepCalc s o w x y
  next v := v.next
  marketWords v := bookWords v.filled.book
  takerWords v := legWords v.filled.y
  makerWords v := legWords v.filled.x

def topUp : TopUp 96 St Held Top where
  view := do return ⟨← View.u64 88, ← View.u64 72, ← View.u64 48, ← View.u64 64⟩
  compute _ s p := Scalar.pure ⟨p.lock, p.raw, p.unpaid, s⟩
  next t := t.s
  words t := .put 88 t.lock .nil
  empty t := t.lock == 0 && t.raw == 0 && t.unpaid == 0

def atEnd : AtEnd 96 Read Held Unit St Top Sums where
  settle s _ _ := Scalar.pure s
  topUp := some topUp
  takerSums := [88, 72, 80]
  makerSums := [88, 72, 80]
  check s _ _ t m := do
    Scalar.require (s.done == 1) Err.invalidArgument
    match t, m with
    | [lockT, mmT, imT], [lockM, mmM, imM] => return ⟨s.capT, lockT, mmT, imT, s.capM, lockM, mmM, imM⟩
    | _, _ => return ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  takerHead c := .put 104 c.capT <| .put 112 c.lockT <| .put 120 c.mmT <| .put 128 c.imT .nil
  makerHead c := .put 104 c.capM <| .put 112 c.lockM <| .put 120 c.mmM <| .put 128 c.imM .nil

def core : OfferCall 4 2 0 96 424 18 Read MarketAsk Pos Order Unit Unit St Unit Stepped Top Sums Held Mkt TradeFill.Position :=
  ⟨reads, asks, perAnswer, atEnd⟩

/-! ### The calculation of the step, on plain memory

Words of `i`: 0.. the market, 20.. the taker's record, 30.. the maker's, 40.. the market's terms, 60.. the trade. -/

@[inline] def w (i : Ptr) (n : UInt64) : SolanaM UInt64 := loadU64 i (n * 8)
@[inline] def p (o : Ptr) (n v : UInt64) : SolanaM Unit := storeU64 o (n * 8) v
@[inline] def pos (i : Ptr) (n : UInt64) : SolanaM TradeFill.Position := do
  let x := posOf (← w i n) (← w i (n+1)) (← w i (n+2)) (← w i (n+3)) (← w i (n+4)) (← w i (n+5)) (← w i (n+6))
  return ⟨x.long, x.short, x.entryK, x.unpaid, x.mm, x.im, x.lock⟩
/-- A record again: in use, its side, the units. -/
@[inline] def putPos (o : Ptr) (n : UInt64) (x : TradeFill.Position) : SolanaM Unit := do
  p o n (1 + TradeFill.pick x.long 256 (TradeFill.pick x.short 512 0)); p o (n+1) (x.long + x.short); p o (n+2) x.entryK
  p o (n+3) x.unpaid; p o (n+4) x.mm; p o (n+5) x.im; p o (n+6) x.lock

/-- Words of `i`: 0.. the market, 20.. the taker's record, 30.. the loser's, 40.. the market's terms (52 the clock slot
in its upper half), 60 what is asked, 61.. both portfolio headers, 69 the gains, 70 the price age. -/
@[inline] def mkt (i : Ptr) : SolanaM Mkt := do
  return ⟨← w i 0, ← w i 1, ← w i 2, ← w i 3, ← w i 4, ← w i 5, ← w i 10, ← w i 11, ← w i 12, ← w i 13, ← w i 16,
    ← w i 17, ← w i 18, ← w i 40, ← w i 41, ← w i 42, ← w i 43, ← w i 44, ← w i 46, ← w i 47, ← w i 48, ← w i 50,
    ← w i 51, ← w i 53⟩

@[inline, dsl_unroll] def body (i o : Ptr) : SolanaM Unit := do
  let m ← mkt i
  let y ← pos i 20
  let x ← pos i 30
  let slot := (← w i 52) >>> 32
  let v ← (takeCalc slot (← w i 60) (← w i 70) (← w i 69) (← w i 61) (← w i 62) (← w i 63) (← w i 64) (← w i 65)
    (← w i 66) (← w i 67) (← w i 68) m x y).run
  p o 0 v.book.long.contracts; p o 1 v.book.long.units; p o 2 v.book.short.contracts; p o 3 v.book.short.units
  p o 4 v.book.pool.cash; p o 5 v.book.pool.insurance; p o 6 v.book.pool.owed; p o 7 v.book.pool.lent
  p o 8 v.book.openLegs; p o 9 v.book.fees; p o 10 v.book.premium
  putPos o 20 v.y; putPos o 30 v.x
  p o 40 v.freeT; p o 41 v.freeM

/-! ### The calculation of the first pass, on plain memory -/

@[inline, dsl_unroll] def askCalc (i o : Ptr) : SolanaM Unit := do
  let m : MarketAsk := ⟨← w i 0, ⟨← w i 1, ← w i 2, ← w i 3⟩, ⟨← w i 4, ← w i 5, ← w i 6⟩, ← w i 7, ← w i 8,
    ← w i 9, ← w i 10, ← w i 11, ← w i 12, ← w i 13, ← w i 14, ← w i 15, ← w i 16, ← w i 17⟩
  let x := posOf (← w i 20) (← w i 21) (← w i 22) (← w i 23) (← w i 24) (← w i 25) (← w i 26)
  let y := posOf (← w i 27) (← w i 28) (← w i 29) (← w i 30) (← w i 31) (← w i 32) (← w i 33)
  let slot := (← w i 40) >>> 32
  let (aT, gains) ← (lookCalc (← w i 34) (← w i 35) (← w i 43) slot (← w i 39) (← w i 41) m x y).run
  p o 0 aT; p o 1 gains

@[noinline] def askF (i o : Ptr) : SolanaM Unit :=
  unroll_entry_flat [askCalc, asks, w, p, posOf, lookCalc, upToDate, sideOf, creditOf, staleOf, isActive,
    TradeFill.pick, Portfolio.young, Settle.excess, Settle.contractsOf, Settle.marginFor, Settle.shareOfValue, Settle.shareDown,
    DslArith.bpsCeil, DslArith.bpsFloor, DslArith.mulDivCeil, DslArith.mulDivFloor, DslArith.checkedAdd,
    DslArith.checkedSub, Settle.least, Settle.greatest, Settle.most] (askCalc i o)

abbrev Core := OfferCall 4 2 0 96 424 18 Read MarketAsk Pos Order Unit Unit St Unit Stepped Top Sums Held Mkt TradeFill.Position

@[inline, dsl_unroll] def askWork (room run leg data pt pm _at : Ptr) : SolanaM Unit := do
  copyWords data room
    [(8, 0), (304, 8), (320, 16), (336, 24), (312, 32), (328, 40), (344, 48), (360, 56), (368, 64), (376, 72),
     (384, 80), (280, 88), (208, 96), (216, 104), (256, 112), (0, 120), (288, 128), (264, 136)]
  copyWords pt room [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)]
  copyWords pm room [(0, 216), (48, 224), (56, 232), (64, 240), (72, 248), (80, 256), (88, 264)]
  copyWords run room [(192, 272), (224, 280), (264, 312), (272, 320), (256, 328)]
  storeU64 room 344 (← loadU8 leg 0).toUInt64
  askF room (room + 352)
  copyWords (room + 352) run [(0, 264), (8, 256)]

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [askBody, askWork, copyWords, zeroAt, stackSize, findAt, legAt]
    (askBody core askWork acc firstT firstM run i)

@[noinline] def calcF (i o : Ptr) : SolanaM Unit := unroll_entry_flat [body, takeCalc, w, p, mkt, pos, putPos,
    posOf, creditOf, isActive, TradeFill.pick, Portfolio.young, DslArith.checkedAdd, DslArith.checkedSub,
    DslArith.mulDivCeil, DslArith.mulDivFloor, DslArith.bpsCeil, DslArith.bpsFloor,
    TradeFill.fill, TradeFill.place, TradeFill.worth, TradeFill.pickPosition,
    TradeFill.pickTally, Settle.setMargins, Settle.marginFor, Settle.greatest, Settle.shareOfValue, Settle.contractsOf,
    Settle.payGains, Settle.collect, Settle.settle, Settle.shareUp, Settle.shareDown, Settle.least, Settle.excess,
    Settle.most, TradeMoney.pay, TradeMoney.split, TradeMoney.Split.charged, TradeMoney.Split.takenOff,
    TradeStep.movePremium, TradeSides.move, TradeBook.bookBoth, TradeBook.payBoth, TradeBook.book,
    Takeover.takeOver, Takeover.allowed, Takeover.smallestPiece, Takeover.needed, Takeover.taken, Takeover.feeFor,
    Takeover.enoughFor, Takeover.contractsFor, Takeover.rounding, TradeFill.fillTaker, TradeFill.Purse.add,
    TradeFill.Purse.settled, TradeFill.Purse.check, TradeFill.topUp] (body i o)

@[inline, dsl_unroll] def stepWork (room run leg _answer d rt rm : Ptr) : SolanaM Unit := do
  copyWords d room
    [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88), (376, 96), (384, 104),
    (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352), (232, 368),
    (248, 376), (240, 384), (288, 400), (264, 408)]
  copyWords d room [(224, 424)]
  copyWords run room [(272, 416), (192, 488), (200, 496), (208, 504), (216, 512), (224, 520), (232, 528), (240, 536),
    (248, 544), (256, 552), (264, 560)]
  copyWords rt room [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)]
  copyWords rm room [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)]
  storeU64 room 480 (← loadU64 leg 2)
  let out := room + 568
  calcF room out
  copyWords out d
    [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40, 368), (48, 376), (56, 384), (64, 352), (72, 400),
    (80, 296)]
  copyWords out rt [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72), (200, 80), (208, 88)]
  copyWords out rm [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72), (280, 80), (288, 88)]
  copyWords out run [(320, 192), (328, 224)]
  storeU64 run 280 ((← loadU64 run 280) + 1)

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [stepBody, stepWork, copyWords, zeroAt, stackSize, placeAt, findAt, legAt]
    (stepBody core stepWork acc firstT firstM run i)

def askLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    askOne acc firstT firstM run i
    askLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def stepLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    stepOne acc firstT firstM run i
    stepLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

@[noinline] def topOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [topBody, topOneRun, legAt, findAt, InMemory.load, InMemory.store, InMemory.size]
    (topBody topUp core acc firstT firstM run i)

def topLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    topOne acc firstT firstM run i
    topLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached core [mainDirect, mainWith, zeroAt, stackSize, words, LeanSVM.Verify.PassedWalk.sumAll,
      LeanSVM.Verify.PassedWalk.saveKeys, InMemory.load, InMemory.store, InMemory.size]
    (mainDirect core askLoop stepLoop topLoop 944 LeanSVM.getClockSlot input)

end TakeoverDirect
