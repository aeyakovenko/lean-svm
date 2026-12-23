
/-! ### Core's records (core-landing, `Percolator.Records`) -/


structure Read where
  (capT capM seq : UInt64)

/-- `aT` is the number of adding fills of the taker, plus `2^32` if a market of the taker has no young price and
    `2^33` for the maker. `aM` holds the clock slot in its upper half. -/
structure St where
  (dT fT gT pT aT dM fM gM pM aM credT credM : UInt64)

structure Held where
  (lock mm raw unpaid : UInt64)

structure Sums where
  (capT lockT mmT imT capM lockM mmM imM : UInt64)

structure Top where
  (lock raw unpaid : UInt64)
  s : St

structure Order where
  (onlyReduce buys : UInt8)
  (qty limit : UInt64)

structure Quote where
  (price size : UInt64)

@[inline] instance : InMemory Read :=
  InMemory.iso (fun x => (x.capT, x.capM, x.seq)) (fun (a, b, c) => ⟨a, b, c⟩) (fun _ => rfl)
@[inline] instance : InMemory St :=
  InMemory.iso (fun x => (x.dT, x.fT, x.gT, x.pT, x.aT, x.dM, x.fM, x.gM, x.pM, x.aM, x.credT, x.credM))
    (fun (a, b, c, d, e, f, g, h, i, j, k, l) => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩) (fun _ => rfl)

def holdings (account : Fin 7) : Table 7 :=
  { acc := account, first := 136, size := 96, count := 8, used := 0, id := 8, key := 16, accId := 8 }

structure MarketAsk where
  (id : UInt64)
  (long short : Settle.Side)
  (cash insurance owed lent mark imBps mmBps minMargin word0 lastSlot maxStale : UInt64)

structure Pos where
  (long short entryK unpaid mm im lock : UInt64)

structure Row where
  (flags id qty mark band contracts : UInt64)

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
  return ⟨← View.u8 0, ← View.u8 1, ← View.u64 2, ← View.u64 10⟩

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
  Scalar.require (p.entryK == side.k) Err.invalidAccountData
  Scalar.require (p.mm == mm) Err.invalidAccountData
  Scalar.require (p.im == im) Err.invalidAccountData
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

/-- A market that either holds a position in, or that is traded. -/
@[inline] def lookCalc (capT capM units slot aT credT credM : UInt64) (m : MarketAsk) (p q : Pos) :
    Scalar (UInt64 × UInt64 × UInt64) := do
  upToDate m q capM
  let stale := staleOf m slot
  let inT := TradeFill.pick (p.long ||| p.short ||| units) 1 0
  let inM := TradeFill.pick (q.long ||| q.short ||| units) 1 0
  let aT := aT ||| ((stale &&& inT) <<< 32) ||| ((stale &&& inM) <<< 33)
  if units == 0 then
    upToDate m p capT
    let t ← creditOf (isActive m.word0) m.word0 m.cash m.insurance m.owed m.lent p.unpaid
    let k ← creditOf (isActive m.word0) m.word0 m.cash m.insurance m.owed m.lent q.unpaid
    return (aT, ← checkedAdd credT t, ← checkedAdd credM k)
  else return (aT, credT, credM)

@[inline] def offerCalc (buys : UInt8) (qty limit slot : UInt64) (m : MarketAsk) (q : Pos) : Scalar Row := do
  Scalar.require (limit != 0) Err.invalidInstructionData
  let side := sideOf m q
  let had ← checkedAdd q.long q.short
  let contracts ← Settle.contractsOf side had
  let old : UInt64 := if isActive m.word0 && Portfolio.young m.mark slot m.lastSlot m.maxStale then 0 else 256
  let cut := if ((m.long.units ^^^ m.long.contracts) ||| (m.short.units ^^^ m.short.contracts)) == 0 then 0 else 65536
  let makerSide := TradeFill.pick q.long 16777216 (TradeFill.pick q.short 33554432 0)
  let band ← checkedSub m.imBps m.mmBps
  return ⟨TradeFill.pick buys.toUInt64 1 0 + old + cut + makerSide, m.id, qty, m.mark, band, contracts⟩

def reads : Reads 7 2 96 424 18 Read MarketAsk Pos Order where
  specs := [(0, { owner := .program, minSize := 80, tag := some (0, 0x58454450) }),
            (1, { writable := true, owner := .program, minSize := 904, tag := some (0, 0x4F4C4650) }),
            (3, { writable := true, owner := .program, minSize := 904, tag := some (0, 0x4F4C4650) }),
            (5, { writable := true, minSize := 144 })]
  distinct := [(1, 3)]
  read := do
    Query.check (← Query.signer 2) Err.missingRequiredSignature
    Query.check (← Query.same (.field 1 8) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 3 8) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 1 40) (.account 2)) Err.illegalOwner
    Query.check (!(← Query.same (.field 3 40) (.account 2))) Err.invalidArgument
    let w0 ← Query.word 3 72
    let w1 ← Query.word 3 80
    let w2 ← Query.word 3 88
    let w3 ← Query.word 3 96
    Query.check (!((w0 ||| w1 ||| w2 ||| w3) == 0)) Err.invalidArgument
    Query.check (← Query.same (.field 3 72) (.account 5)) Err.invalidArgument
    Query.check (← Query.same (.owner 5) (.account 4)) Err.illegalOwner
    Query.requireLamports 5
    let sys ← LeanSVM.Verify.DslPubkeyQuery.readKey 6
    Query.check (sys.w0 == 0x66d17b1817d5a706) Err.invalidArgument
    Query.check (sys.w1 == 0xc0c2fd5504d4da35) Err.invalidArgument
    Query.check (sys.w2 == 0xa57556218fc624c1) Err.invalidArgument
    Query.check (sys.w3 == 0x000000085fcbbadb) Err.invalidArgument
    return ⟨← Query.word 1 104, ← Query.word 3 104, ← Query.word 5 8⟩
  market := { owner := .program, writable := true, minSize := 424, tag := some (0, 0x50544B4D) }
  backRefs := [(16, 0)]
  taker := holdings 1
  maker := holdings 3
  row := marketAsk
  position := posAsk
  legFirst := 2
  leg := order
  size o := o.qty

def asks : Asks 7 2 16 Read MarketAsk Pos Order Quote Unit St Row where
  start _ slot := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, slot <<< 32, 0, 0⟩
  look s a o m p q := do
    let (aT, credT, credM) ← lookCalc a.capT a.capM o.qty (s.aM >>> 32) s.aT s.credT s.credM m p q
    return { s with aT, credT, credM }
  offer s _ o m _ q := offerCalc o.buys o.qty o.limit (s.aM >>> 32) m q
  offerWords o := .put 0 o.flags <| .put 8 o.id <| .put 16 o.qty <| .put 24 o.mark <| .put 32 o.band <|
    .put 40 o.contracts .nil
  headSize := 16
  offerSize := 48
  head a _ count := .put 0 (count <<< (8 : UInt64) + (2 : UInt64)) <| .put 8 (a.seq + 1) .nil
  program := 4
  accounts := [(5, true), (3, false), (6, false)]
  answerSpecs := [(5, { writable := true, minSize := 144 })]
  answer a := do
    Query.check ((← Query.word 5 0) == 0x5445524D) Err.invalidAccountData
    Query.check ((← Query.word 5 8) == a.seq + 1) Err.invalidAccountData
  answers := 5
  answerFirst := 16
  record := do return ⟨← View.u64 0, ← View.u64 8⟩

def perAnswer : PerAnswer 96 424 UInt64 UInt64 Order Quote Unit St Unit where
  row := pure 0                  -- the step is written by hand below
  position := pure 0
  step _ _ _ _ _ _ _ := Scalar.pure ()
  next _ := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  marketWords _ := .nil
  takerWords _ := .nil
  makerWords _ := .nil

def settleOne (cap debt freed gets pays : UInt64) : Scalar UInt64 := do
  let f ← checkedSub cap debt Err.insufficientFunds
  let f ← checkedAdd f freed
  let f ← checkedAdd f gets
  checkedSub f pays Err.insufficientFunds

def topUp : TopUp 96 St Held Top where
  view := do return ⟨← View.u64 88, ← View.u64 72, ← View.u64 48, ← View.u64 64⟩
  compute maker s p := do
    let free := if maker then s.fM else s.fT
    let more := Settle.least (p.mm - p.lock) free
    Scalar.pure ⟨p.lock + more, p.raw, p.unpaid, ⟨s.dT, if maker then s.fT else s.fT - more, s.gT, s.pT, s.aT, s.dM,
      if maker then s.fM - more else s.fM, s.gM, s.pM, s.aM, s.credT, s.credM⟩⟩
  next t := t.s
  words t := .put 88 t.lock .nil
  empty t := t.lock == 0 && t.raw == 0 && t.unpaid == 0

/-- Who only got smaller and paid nothing may always go. Otherwise: young prices, full locks, and initial margins
    covered by cash and credit. -/
@[inline] def may (adds gets pays stale cap lock mm im credit : UInt64) : Scalar Unit := do
  let free := !(adds != 0 || gets < pays)
  let money ← checkedAdd cap lock
  Scalar.require (free || stale == 0) Err.invalidArgument
  Scalar.require (free || (lock == mm && Settle.excess im money ≤ credit)) Err.insufficientFunds

def atEnd : AtEnd 96 Read Held Unit St Top Sums where
  settle s a _ := do
    let t ← settleOne a.capT s.dT s.fT s.gT s.pT
    let m ← settleOne a.capM s.dM s.fM s.gM s.pM
    return ⟨s.dT, t, s.gT, s.pT, s.aT, s.dM, m, s.gM, s.pM, s.aM, s.credT, s.credM⟩
  topUp := some topUp
  takerSums := [88, 72, 80]
  makerSums := [88, 72, 80]
  check s _ _ t m :=
    match t, m with
    | [lockT, mmT, imT], [lockM, mmM, imM] => do
      may (s.aT &&& 0xFFFFFFFF) s.gT s.pT ((s.aT >>> 32) &&& 1) s.fT lockT mmT imT s.credT
      may (s.aM &&& 0xFFFFFFFF) s.gM s.pM ((s.aT >>> 33) &&& 1) s.fM lockM mmM imM s.credM
      return ⟨s.fT, lockT, mmT, imT, s.fM, lockM, mmM, imM⟩
    | _, _ => Scalar.pure ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  takerHead c := .put 104 c.capT <| .put 112 c.lockT <| .put 120 c.mmT <| .put 128 c.imT .nil
  makerHead c := .put 104 c.capM <| .put 112 c.lockM <| .put 120 c.mmM <| .put 128 c.imM .nil

def core : OfferCall 7 2 16 96 424 18 Read MarketAsk Pos Order Quote Unit St Row Unit Top Sums Held UInt64 UInt64 :=
  ⟨reads, asks, perAnswer, atEnd⟩

/-! ### The calculation of the step, on plain memory

Words of `i`: 0.. the market, 20.. the taker's record, 30.. the maker's, 40.. the market's terms, 60.. the trade. -/

@[inline] def w (i : Ptr) (n : UInt64) : SolanaM UInt64 := loadU64 i (n * 8)
@[inline] def p (o : Ptr) (n v : UInt64) : SolanaM Unit := storeU64 o (n * 8) v
@[inline] def pool (i : Ptr) (n : UInt64) : SolanaM Settle.Pool := do
  return ⟨← w i n, ← w i (n+1), ← w i (n+2), ← w i (n+3)⟩
@[inline] def book (i : Ptr) : SolanaM TradeFill.Book := do
  return ⟨⟨← w i 0, ← w i 1, ← w i 2⟩, ⟨← w i 3, ← w i 4, ← w i 5⟩, ← pool i 10, ← w i 16, ← w i 17, ← w i 18⟩
@[inline] def pos (i : Ptr) (n : UInt64) : SolanaM TradeFill.Position := do
  let x := posOf (← w i n) (← w i (n+1)) (← w i (n+2)) (← w i (n+3)) (← w i (n+4)) (← w i (n+5)) (← w i (n+6))
  return ⟨x.long, x.short, x.entryK, x.unpaid, x.mm, x.im, x.lock⟩
@[inline] def terms (i : Ptr) : SolanaM TradeStep.Terms := do
  let word0 ← w i 44
  let feeBps ← w i 46
  return { mark := ← w i 40, imBps := ← w i 41, mmBps := ← w i 42, minMargin := ← w i 43, lendBps := word0 >>> 48
           active := isActive word0, feeBps, maxContracts := ← w i 47, maxMoveBps := ← w i 48
           premium := feeBps != 0 }
/-- A record again: in use, its side, the units. -/
@[inline] def putPos (o : Ptr) (n : UInt64) (x : TradeFill.Position) : SolanaM Unit := do
  p o n (1 + TradeFill.pick x.long 256 (TradeFill.pick x.short 512 0)); p o (n+1) (x.long + x.short); p o (n+2) x.entryK
  p o (n+3) x.unpaid; p o (n+4) x.mm; p o (n+5) x.im; p o (n+6) x.lock

/-- The quote is within what the taker asked, and "only reduce" holds. -/
@[inline] def accept (buys onlyReduce : UInt64) (most limit price size had : UInt64) : Scalar Unit := do
  Scalar.require (0 < size && size ≤ most) Err.invalidAccountData
  Scalar.require (0 < price && price ≤ 1000000000000) Err.invalidAccountData
  Scalar.require (TradeFill.pick buys (TradeFill.pick (if price ≤ limit then 1 else 0) 1 0) (TradeFill.pick (if limit ≤ price then 1 else 0) 1 0) != 0)
    Err.invalidArgument
  Scalar.require (onlyReduce == 0 || size ≤ had) Err.invalidArgument

@[inline, dsl_unroll] def body (i o : Ptr) : SolanaM Unit := do
  let t ← terms i
  let m ← book i
  let x ← pos i 20
  let y ← pos i 30
  let buys ← w i 60
  let price ← w i 64
  let size ← w i 65
  let status := ((← w i 44) >>> 32) &&& 0xFF
  (Scalar.require (t.mark != 0 && status ≤ 1) Err.invalidAccountData).run
  let had ← (TradeFill.worth (⟨TradeFill.pick buys m.short.k m.long.k, TradeFill.pick buys m.short.contracts m.long.contracts,
    TradeFill.pick buys m.short.units m.long.units⟩) (TradeFill.pick buys x.short x.long)).run
  (accept buys (← w i 61) (← w i 62) (← w i 63) price size had).run
  let (m, (a, n), (b, k)) ← (TradeFill.fillTaker (buys != 0) t ⟨4, size, price⟩ m x y).run
  p o 0 m.long.contracts; p o 1 m.long.units; p o 2 m.short.contracts; p o 3 m.short.units; p o 4 m.pool.cash
  p o 5 m.pool.insurance; p o 6 m.pool.owed; p o 7 m.pool.lent; p o 8 m.openLegs; p o 9 m.fees; p o 10 m.premium
  putPos o 20 a; putPos o 30 b
  p o 40 n.debt; p o 41 n.freed; p o 42 n.gets; p o 43 n.pays; p o 44 (if n.adds then 1 else 0)
  p o 45 k.debt; p o 46 k.freed; p o 47 k.gets; p o 48 k.pays; p o 49 (if k.adds then 1 else 0)
  p o 50 (← (creditOf t.active (← w i 44) m.pool.cash m.pool.insurance m.pool.owed m.pool.lent a.unpaid).run)
  p o 51 (← (creditOf t.active (← w i 44) m.pool.cash m.pool.insurance m.pool.owed m.pool.lent b.unpaid).run)

/-! ### The calculation of the ask pass, on plain memory -/

@[inline, dsl_unroll] def askCalc (i o : Ptr) : SolanaM Unit := do
  let m : MarketAsk := ⟨← w i 0, ⟨← w i 1, ← w i 2, ← w i 3⟩, ⟨← w i 4, ← w i 5, ← w i 6⟩, ← w i 7, ← w i 8,
    ← w i 9, ← w i 10, ← w i 11, ← w i 12, ← w i 13, ← w i 14, ← w i 15, ← w i 16, ← w i 17⟩
  let x := posOf (← w i 20) (← w i 21) (← w i 22) (← w i 23) (← w i 24) (← w i 25) (← w i 26)
  let y := posOf (← w i 27) (← w i 28) (← w i 29) (← w i 30) (← w i 31) (← w i 32) (← w i 33)
  let slot := (← w i 40) >>> 32
  let qty ← w i 43
  let (aT, credT, credM) ← (lookCalc (← w i 34) (← w i 35) qty slot (← w i 39) (← w i 41) (← w i 42) m x y).run
  p o 0 aT; p o 1 credT; p o 2 credM
  if qty != 0 then
    let r ← (offerCalc (← w i 36).toUInt8 qty (← w i 37) slot m y).run
    p o 3 r.flags; p o 4 r.id; p o 5 r.qty; p o 6 r.mark; p o 7 r.band; p o 8 r.contracts

@[noinline] def askF (i o : Ptr) : SolanaM Unit :=
  unroll_entry_flat [askCalc, asks, w, p, posOf, lookCalc, offerCalc, upToDate, sideOf, creditOf, staleOf, isActive,
    TradeFill.pick, Portfolio.young, Settle.excess, Settle.contractsOf, Settle.marginFor, Settle.shareOfValue, Settle.shareDown,
    DslArith.bpsCeil, DslArith.bpsFloor, DslArith.mulDivCeil, DslArith.mulDivFloor, DslArith.checkedAdd,
    DslArith.checkedSub, Settle.least, Settle.greatest, Settle.most] (askCalc i o)

/-- `n` words from `src` to `dst`, one by one: `(from, to)`. -/
@[inline, dsl_unroll] def copyWords (src dst : Ptr) : List (UInt64 × UInt64) → SolanaM Unit
  | [] => pure ()
  | (a, b) :: rest => do
    storeU64 dst b (← loadU64 src a)
    copyWords src dst rest

abbrev Core := OfferCall 7 2 16 96 424 18 Read MarketAsk Pos Order Quote Unit St Row Unit Top Sums Held UInt64 UInt64

/-- The frame part of the ask pass. `work` reads the market `data` and the two records, writes the new state to `run + 192`
    and, for a traded market, the offer to `at_`. It may use `room`. -/
@[inline, dsl_unroll] def askShell (h : Core) (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit)
    (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  let acc : AccountView := acc
  AccountView.requireNonDup acc h.reads.err
  LeanSVM.Verify.PassedWalk.checkPassed h.reads.market acc (← loadU64 run 0)
  let data := AccountView.dataPtr acc
  LeanSVM.Verify.PassedWalk.checkRefs h.reads.backRefs 64 data run
  let id ← loadU64 data h.reads.taker.accId
  SolanaM.require ((← loadU64 run 24) < id) h.reads.err
  storeU64 run 24 id
  let jt ← findAt h h.reads.taker firstT id acc
  let jm ← findAt h h.reads.maker firstM id acc
  storeU64 run 48 ((← loadU64 run 48) + OfferCall.pick jt h.reads.taker.count 1 0)
  storeU64 run 56 ((← loadU64 run 56) + OfferCall.pick jm h.reads.maker.count 1 0)
  let none := run + UInt64.ofNat (zeroAt h)
  let pt := if jt < h.reads.taker.count then firstT + jt * h.reads.taker.size else none
  let pm := if jm < h.reads.maker.count then firstM + jm * h.reads.maker.size else none
  let leg := (← loadU64 run 40) + UInt64.ofNat h.reads.legFirst + i * 18
  let used ← loadU64 run 32
  -- always true; it bounds where `work` writes
  SolanaM.require (used ≤ UInt64.ofNat maxOffers) h.reads.err
  let at_ := run + UInt64.ofNat (384 + h.asks.headSize) + used * UInt64.ofNat h.asks.offerSize
  work (run + UInt64.ofNat (stackSize h)) run leg data pt pm at_
  if h.reads.size (← legAt h run i) != 0 then
    let j ← loadU64 run 32
    SolanaM.require (j < UInt64.ofNat maxOffers) h.reads.err
    storeU64 run 32 (j + 1)

@[inline, dsl_unroll] def askWork (room run leg data pt pm at_ : Ptr) : SolanaM Unit := do
  copyWords data room
    [(8, 0), (304, 8), (320, 16), (336, 24), (312, 32), (328, 40), (344, 48), (360, 56), (368, 64), (376, 72),
     (384, 80), (280, 88), (208, 96), (216, 104), (256, 112), (0, 120), (288, 128), (264, 136)]
  copyWords pt room [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)]
  copyWords pm room [(0, 216), (48, 224), (56, 232), (64, 240), (72, 248), (80, 256), (88, 264)]
  copyWords run room [(96, 272), (104, 280), (224, 312), (264, 320), (272, 328), (280, 336)]
  storeU64 room 288 (← loadU8 leg 1).toUInt64
  storeU64 room 296 (← loadU64 leg 10)
  let qty ← loadU64 leg 2
  storeU64 room 344 qty
  askF room (room + 352)
  copyWords (room + 352) run [(0, 224), (8, 272), (16, 280)]
  if qty != 0 then copyWords (room + 352) at_ [(24, 0), (32, 8), (40, 16), (48, 24), (56, 32), (64, 40)]

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [askShell, askWork, copyWords, zeroAt, stackSize, findAt, legAt]
    (askShell core askWork acc firstT firstM run i)

@[noinline] def calcF (i o : Ptr) : SolanaM Unit := unroll_entry_flat [body, w, p, pool, book, pos, terms, putPos, accept,
    posOf, creditOf, isActive, TradeFill.pick, DslArith.checkedAdd, DslArith.checkedSub,
    DslArith.mulDivCeil, DslArith.mulDivFloor, DslArith.bpsCeil, DslArith.bpsFloor,
    TradeFill.fillTaker, TradeFill.fill, TradeFill.place, TradeFill.worth, TradeFill.allowed, TradeFill.pickPosition,
    TradeFill.pickTally, Settle.setMargins, Settle.marginFor, Settle.greatest, Settle.shareOfValue, Settle.contractsOf,
    Settle.payGains, Settle.collect, Settle.settle, Settle.shareUp, Settle.shareDown, Settle.least, Settle.excess,
    Settle.most, TradeMoney.pay, TradeMoney.split, TradeMoney.Split.charged, TradeMoney.Split.takenOff,
    TradeStep.movePremium, TradeSides.move, TradeBook.bookBoth, TradeBook.payBoth, TradeBook.book] (body i o)

/-- The frame part of the pass over the answers. `work` reads the market `data`, the records `rt` and `rm`, the leg and
    the answer record, and writes all of them and the state at `run + 192`. It may use `room`. -/
@[inline, dsl_unroll] def stepShell (h : Core) (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit)
    (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  let acc : AccountView := acc
  AccountView.requireNonDup acc h.reads.err
  if h.reads.size (← legAt h run i) != 0 then
    let data := AccountView.dataPtr acc
    let used ← loadU64 run 32
    SolanaM.require (used < UInt64.ofNat maxOffers) h.reads.err
    let answer := (← loadU64 run 8) + UInt64.ofNat h.asks.answerFirst + used * 16
    let id ← loadU64 data h.reads.taker.accId
    let rt ← placeAt h h.reads.taker firstT id acc
    let rm ← placeAt h h.reads.maker firstM id acc
    let leg := (← loadU64 run 40) + UInt64.ofNat h.reads.legFirst + i * 18
    work (run + UInt64.ofNat (stackSize h)) run leg answer data rt rm
    storeU64 run 32 (used + 1)

@[inline, dsl_unroll] def stepWork (room run leg ans d rt rm : Ptr) : SolanaM Unit := do
  copyWords d room
    [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88), (376, 96), (384, 104),
    (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352), (232, 368),
    (248, 376), (240, 384), (288, 400), (264, 408)]
  copyWords rt room [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)]
  copyWords rm room [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)]
  storeU64 room 480 (← loadU8 leg 1).toUInt64
  storeU64 room 488 (← loadU8 leg 0).toUInt64
  storeU64 room 496 (← loadU64 leg 2)
  storeU64 room 504 (← loadU64 leg 10)
  copyWords ans room [(0, 512), (8, 520)]
  let out := room + 528
  calcF room out
  copyWords out d
    [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40, 368), (48, 376), (56, 384), (64, 352), (72, 400),
    (80, 296)]
  copyWords out rt [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72), (200, 80), (208, 88)]
  copyWords out rm [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72), (280, 80), (288, 88)]
  storeU64 run 192 (← checkedAdd64 (← loadU64 run 192) (← loadU64 out 320))
  storeU64 run 200 (← checkedAdd64 (← loadU64 run 200) (← loadU64 out 328))
  storeU64 run 208 (← checkedAdd64 (← loadU64 run 208) (← loadU64 out 336))
  storeU64 run 216 (← checkedAdd64 (← loadU64 run 216) (← loadU64 out 344))
  storeU64 run 232 (← checkedAdd64 (← loadU64 run 232) (← loadU64 out 360))
  storeU64 run 240 (← checkedAdd64 (← loadU64 run 240) (← loadU64 out 368))
  storeU64 run 248 (← checkedAdd64 (← loadU64 run 248) (← loadU64 out 376))
  storeU64 run 256 (← checkedAdd64 (← loadU64 run 256) (← loadU64 out 384))
  storeU64 run 272 (← checkedAdd64 (← loadU64 run 272) (← loadU64 out 400))
  storeU64 run 280 (← checkedAdd64 (← loadU64 run 280) (← loadU64 out 408))
  storeU64 run 224 (← checkedAdd64 (← loadU64 run 224) (← loadU64 out 352))
  storeU64 run 264 (← checkedAdd64 (← loadU64 run 264) (← loadU64 out 392))

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [stepShell, stepWork, copyWords, zeroAt, stackSize, placeAt, findAt, legAt]
    (stepShell core stepWork acc firstT firstM run i)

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

/-- `topOneRun` with the state stored before the branch: the values of `v` must not live across it. -/
@[inline, dsl_unroll] def topOneRun2 (maker : Bool) (t : Table 7) (first id run : UInt64) (acc : AccountView) :
    SolanaM Unit := do
  let j ← findAt core t first id acc
  if j < t.count then
    let r := first + j * t.size
    let p ← topUp.view.run r
    let v ← (topUp.compute maker (← InMemory.load (run + 192)) p).run
    (topUp.words v).emit r (pure ())
    let gone := topUp.empty v
    InMemory.store (run + 192) (topUp.next v)
    if gone then LeanSVM.Verify.PassedWalk.zeroWords r 0 (t.size >>> 3)

@[inline, dsl_unroll] def topBody2 (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  let acc : AccountView := acc
  AccountView.requireNonDup acc core.reads.err
  let leg ← legAt core run i
  if core.reads.size leg != 0 then
    let id ← loadU64 (AccountView.dataPtr acc) core.reads.taker.accId
    topOneRun2 false core.reads.taker firstT id run acc
    topOneRun2 true core.reads.maker firstM id run acc

@[noinline] def topOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [topBody2, topOneRun2, legAt, findAt, InMemory.load, InMemory.store, InMemory.size]
    (topBody2 acc firstT firstM run i)

def topLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    topOne acc firstT firstM run i
    topLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

@[noinline] def callQuoter (prog answers maker sysvar : AccountView) (data len : UInt64) : SolanaM Unit :=
  svm_invoke_signed prog { ptr := data, len := len }
    metas [(answers, 1, 0), (maker, 0, 0), (sysvar, 0, 0)]
    infos [answers, maker, sysvar]
    seeds 0 0

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached core [main, zeroAt, stackSize, words, LeanSVM.Verify.DslPubkeyQuery.readKey, loadPubkeyAt, LeanSVM.Verify.PassedWalk.sumAll,
      LeanSVM.Verify.PassedWalk.saveKeys, InMemory.load, InMemory.store, InMemory.size]
    (main core askLoop stepLoop topLoop (fun slot data len => callQuoter (slot 4) (slot 5) (slot 3) (slot 6) data len) 944
      LeanSVM.getClockSlot input)

end CoreSpike
