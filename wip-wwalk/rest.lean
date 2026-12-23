
/-! ### The instance -/

structure Read where
  (capT capM seq : UInt64)

structure St where
  (dT fT gT pT aT dM fM gM pM aM credT credM : UInt64)

structure Lock where
  (mm lock : UInt64)

structure Sums where
  (capT capM : UInt64)

structure Top where
  (lock : UInt64)
  s : St

@[inline] instance : InMemory Read :=
  InMemory.iso (fun x => (x.capT, x.capM, x.seq)) (fun (a, b, c) => ⟨a, b, c⟩) (fun _ => rfl)
@[inline] instance : InMemory St :=
  InMemory.iso (fun x => (x.dT, x.fT, x.gT, x.pT, x.aT, x.dM, x.fM, x.gM, x.pM, x.aM, x.credT, x.credM))
    (fun (a, b, c, d, e, f, g, h, i, j, k, l) => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩) (fun _ => rfl)

def holdings (account : Fin 6) : Table 6 :=
  { acc := account, first := 40, size := 104, count := 8, used := 0, id := 8, key := 16, accId := 0 }

/-- What the ask pass reads of a market. -/
structure MarketAsk where
  (id : UInt64)
  (long short : Settle.Side)
  (cash insurance owed mark imBps mmBps minMargin status : UInt64)

structure Pos where
  (long short entryK unpaid mm im lock : UInt64)

structure Row where
  (flags id qty mark band contracts : UInt64)

def marketAsk : View 240 MarketAsk := do
  let long : Settle.Side := ⟨← View.u64 8, ← View.u64 16, ← View.u64 24⟩
  let short : Settle.Side := ⟨← View.u64 32, ← View.u64 40, ← View.u64 48⟩
  return ⟨← View.u64 0, long, short, ← View.u64 88, ← View.u64 96, ← View.u64 104, ← View.u64 160, ← View.u64 168,
    ← View.u64 176, ← View.u64 184, ← View.u64 200⟩

def posAsk : View 104 Pos := do
  return ⟨← View.u64 48, ← View.u64 56, ← View.u64 64, ← View.u64 72, ← View.u64 80, ← View.u64 88, ← View.u64 96⟩

@[inline] def sideOf (m : MarketAsk) (p : Pos) : Settle.Side :=
  ⟨TradeFill.pick p.long m.long.k (TradeFill.pick p.short m.short.k 0),
    TradeFill.pick p.long m.long.contracts (TradeFill.pick p.short m.short.contracts 0),
    TradeFill.pick p.long m.long.units (TradeFill.pick p.short m.short.units 0)⟩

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

/-- The part of an unpaid gain that its market can pay now. -/
@[inline] def backed (cash insurance owed unpaid : UInt64) : Scalar UInt64 := do
  let funds ← checkedAdd cash insurance
  if owed == 0 then return 0 else mulDivFloor unpaid (Settle.least funds owed) owed

def reads : Reads 6 0 104 240 8 Read MarketAsk Pos UInt64 where
  specs := [(0, { writable := true, owner := .program, minSize := 872 }),
            (1, { writable := true, owner := .program, minSize := 872 }),
            (3, { writable := true, minSize := 72 })]
  distinct := [(0, 1)]
  read := do
    Query.check (← Query.signer 4) Err.missingRequiredSignature
    Query.check (← Query.same (.owner 3) (.account 2)) Err.illegalOwner
    return ⟨← Query.word 0 0, ← Query.word 1 0, ← Query.word 3 0⟩
  market := { owner := .program, writable := true, minSize := 240 }
  taker := holdings 0
  maker := holdings 1
  row := marketAsk
  position := posAsk
  legFirst := 0
  leg := View.u64 0
  size units := units

def asks : Asks 6 0 8 Read MarketAsk Pos UInt64 UInt64 Unit St Row where
  start _ _ := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  look s a units m p q := do
    upToDate m q a.capM
    if units == 0 then
      upToDate m p a.capT
      let t ← backed m.cash m.insurance m.owed p.unpaid
      let k ← backed m.cash m.insurance m.owed q.unpaid
      return { s with credT := ← checkedAdd s.credT t, credM := ← checkedAdd s.credM k }
    else return s
  offer _ _ units m _ q := do
    let side := sideOf m q
    let had ← checkedAdd q.long q.short
    let contracts ← Settle.contractsOf side had
    let old := if m.status == 1 then 0 else 256
    let cut := if ((m.long.units ^^^ m.long.contracts) ||| (m.short.units ^^^ m.short.contracts)) == 0 then 0 else 65536
    let makerSide := TradeFill.pick q.long 16777216 (TradeFill.pick q.short 33554432 0)
    let band ← checkedSub m.imBps m.mmBps
    return ⟨1 + old + cut + makerSide, m.id, units, m.mark, band, contracts⟩
  offerWords o := .put 0 o.flags <| .put 8 o.id <| .put 16 o.qty <| .put 24 o.mark <| .put 32 o.band <|
    .put 40 o.contracts .nil
  headSize := 16
  offerSize := 48
  head a _ count := .put 0 count <| .put 8 (a.seq + 1) .nil
  program := 2
  accounts := [(3, true), (1, false), (5, false)]
  answerSpecs := [(3, { writable := true, minSize := 72 })]
  answer a := do
    Query.check ((← Query.word 3 0) == a.seq + 1) Err.invalidAccountData
  answers := 3
  answerFirst := 8
  record := View.u64 0

def perAnswer : PerAnswer 104 240 UInt64 UInt64 UInt64 UInt64 Unit St Unit where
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

def topUp : TopUp 104 St Lock Top where
  view := do return ⟨← View.u64 80, ← View.u64 96⟩
  compute maker s p := do
    let free := if maker then s.fM else s.fT
    let more := Settle.least (p.mm - p.lock) free
    Scalar.pure ⟨p.lock + more, ⟨s.dT, if maker then s.fT else s.fT - more, s.gT, s.pT, s.aT, s.dM,
      if maker then s.fM - more else s.fM, s.gM, s.pM, s.aM, s.credT, s.credM⟩⟩
  next t := t.s
  words t := .put 96 t.lock .nil
  empty _ := false

def atEnd : AtEnd 104 Read Lock Unit St Top Sums where
  settle s a _ := do
    let t ← settleOne a.capT s.dT s.fT s.gT s.pT
    let m ← settleOne a.capM s.dM s.fM s.gM s.pM
    return ⟨s.dT, t, s.gT, s.pT, s.aT, s.dM, m, s.gM, s.pM, s.aM, s.credT, s.credM⟩
  topUp := some topUp
  takerSums := [96, 80, 88]
  makerSums := [96, 80, 88]
  check s _ _ t m :=
    match t, m with
    | [lockT, mmT, imT], [lockM, mmM, imM] => do
      let free := lockT == mmT && lockM == mmM
      -- not `||`: that does not certify (join refused)
      if s.aT != 0 then Scalar.require free Err.insufficientFunds
      Scalar.require (imT ≤ s.fT + lockT + s.credT) Err.insufficientFunds
      Scalar.require (imM ≤ s.fM + lockM + s.credM) Err.insufficientFunds
      return ⟨s.fT, s.fM⟩
    | _, _ => Scalar.pure ⟨0, 0⟩
  takerHead c := .put 0 c.capT .nil
  makerHead c := .put 0 c.capM .nil

def core : OfferCall 6 0 8 104 240 8 Read MarketAsk Pos UInt64 UInt64 Unit St Row Unit Top Sums Lock UInt64 UInt64 :=
  ⟨reads, asks, perAnswer, atEnd⟩

/-! ### The loops -/

/-- The ask pass's calculation on plain memory: `look` and `offer` in one function. -/
@[inline, dsl_unroll] def askCalc (i o : Ptr) : SolanaM Unit := do
  let a : Read := ⟨(← loadU64 i 0), (← loadU64 i 8), 0⟩
  let units ← loadU64 i 16
  let m : MarketAsk := ⟨(← loadU64 i 24), ⟨(← loadU64 i 32), (← loadU64 i 40), (← loadU64 i 48)⟩, ⟨(← loadU64 i 56), (← loadU64 i 64), (← loadU64 i 72)⟩, (← loadU64 i 80), (← loadU64 i 88), (← loadU64 i 96),
    (← loadU64 i 104), (← loadU64 i 112), (← loadU64 i 120), (← loadU64 i 128), (← loadU64 i 136)⟩
  let p : Pos := ⟨(← loadU64 i 144), (← loadU64 i 152), (← loadU64 i 160), (← loadU64 i 168), (← loadU64 i 176), (← loadU64 i 184), (← loadU64 i 192)⟩
  let q : Pos := ⟨(← loadU64 i 200), (← loadU64 i 208), (← loadU64 i 216), (← loadU64 i 224), (← loadU64 i 232), (← loadU64 i 240), (← loadU64 i 248)⟩
  let credT ← loadU64 i 256
  let credM ← loadU64 i 264
  let st : St := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  upToDate m q a.capM |>.run
  (if units == 0 then upToDate m p a.capT else Scalar.pure ()).run
  let t ← (backed m.cash m.insurance m.owed p.unpaid).run
  let k ← (backed m.cash m.insurance m.owed q.unpaid).run
  let newT ← (checkedAdd credT t).run
  let newM ← (checkedAdd credM k).run
  storeU64 o 0 (TradeFill.pick units credT newT)
  storeU64 o 8 (TradeFill.pick units credM newM)
  let r ← (asks.offer st a units m p q).run
  storeU64 o 16 r.flags
  storeU64 o 24 r.id
  storeU64 o 32 r.qty
  storeU64 o 40 r.mark
  storeU64 o 48 r.band
  storeU64 o 56 r.contracts

@[noinline] def askF (i o : Ptr) : SolanaM Unit :=
  unroll_entry_flat [askCalc, asks, upToDate, sideOf, backed, TradeFill.pick, Settle.contractsOf, Settle.marginFor,
    Settle.shareOfValue, DslArith.bpsCeil, DslArith.mulDivCeil, DslArith.mulDivFloor, DslArith.checkedAdd,
    DslArith.checkedSub, Settle.least, Settle.greatest] (askCalc i o)

@[inline, dsl_unroll] def askRaw (h : OfferCall 6 0 8 104 240 8 Read MarketAsk Pos UInt64 UInt64 Unit St Row Unit Top Sums Lock UInt64 UInt64)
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
  storeU64 run 48 ((← loadU64 run 48) + pick jt h.reads.taker.count 1 0)
  storeU64 run 56 ((← loadU64 run 56) + pick jm h.reads.maker.count 1 0)
  let none := run + UInt64.ofNat (zeroAt h)
  let pt := if jt < h.reads.taker.count then firstT + jt * h.reads.taker.size else none
  let pm := if jm < h.reads.maker.count then firstM + jm * h.reads.maker.size else none
  let leg ← legAt h run i
  let buf ← stackAlloc 336
  storeU64 buf 0 (← loadU64 run 96)
  storeU64 buf 8 (← loadU64 run 104)
  storeU64 buf 16 leg
  storeU64 buf 24 (← loadU64 data 0)
  storeU64 buf 32 (← loadU64 data 8)
  storeU64 buf 40 (← loadU64 data 16)
  storeU64 buf 48 (← loadU64 data 24)
  storeU64 buf 56 (← loadU64 data 32)
  storeU64 buf 64 (← loadU64 data 40)
  storeU64 buf 72 (← loadU64 data 48)
  storeU64 buf 80 (← loadU64 data 88)
  storeU64 buf 88 (← loadU64 data 96)
  storeU64 buf 96 (← loadU64 data 104)
  storeU64 buf 104 (← loadU64 data 160)
  storeU64 buf 112 (← loadU64 data 168)
  storeU64 buf 120 (← loadU64 data 176)
  storeU64 buf 128 (← loadU64 data 184)
  storeU64 buf 136 (← loadU64 data 200)
  storeU64 buf 144 (← loadU64 pt 48)
  storeU64 buf 152 (← loadU64 pt 56)
  storeU64 buf 160 (← loadU64 pt 64)
  storeU64 buf 168 (← loadU64 pt 72)
  storeU64 buf 176 (← loadU64 pt 80)
  storeU64 buf 184 (← loadU64 pt 88)
  storeU64 buf 192 (← loadU64 pt 96)
  storeU64 buf 200 (← loadU64 pm 48)
  storeU64 buf 208 (← loadU64 pm 56)
  storeU64 buf 216 (← loadU64 pm 64)
  storeU64 buf 224 (← loadU64 pm 72)
  storeU64 buf 232 (← loadU64 pm 80)
  storeU64 buf 240 (← loadU64 pm 88)
  storeU64 buf 248 (← loadU64 pm 96)
  storeU64 buf 256 (← loadU64 run 272)
  storeU64 buf 264 (← loadU64 run 280)
  askF buf (buf + 272)
  storeU64 run 272 (← loadU64 buf 272)
  storeU64 run 280 (← loadU64 buf 280)
  if leg != 0 then
    let j ← loadU64 run 32
    SolanaM.require (j < 8) 2
    let at_ := run + 400 + j * 48
    storeU64 at_ 0 (← loadU64 buf 288)
    storeU64 at_ 8 (← loadU64 buf 296)
    storeU64 at_ 16 (← loadU64 buf 304)
    storeU64 at_ 24 (← loadU64 buf 312)
    storeU64 at_ 32 (← loadU64 buf 320)
    storeU64 at_ 40 (← loadU64 buf 328)
    storeU64 run 32 (j + 1)

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [askRaw, zeroAt, stackSize, findAt, legAt] (askRaw core acc firstT firstM run i)

@[inline, dsl_unroll] def stepRaw (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  let acc : AccountView := acc
  AccountView.requireNonDup acc 1
  let qty ← loadU64 ((← loadU64 run 40) + i * 8) 0
  if qty == 0 then return ()
  let d := AccountView.dataPtr acc
  let used ← loadU64 run 32
  SolanaM.require (used < 8) 2
  let price ← loadU64 ((← loadU64 run 8) + 8 + used * 8) 0
  let id ← loadU64 d 0
  let rt ← placeAt core core.reads.taker firstT id acc
  let rm ← placeAt core core.reads.maker firstM id acc
  let buf ← stackAlloc 1104
  let inp := buf
  let out := buf + 600
--COPYIN
  storeU64 inp 560 4
  storeU64 inp 568 qty
  storeU64 inp 576 price
  calcF inp out
--BACK
--TALLY
  storeU64 run 32 (used + 1)

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [stepRaw, placeAt, findAt, InMemory.load, InMemory.store, InMemory.size] (stepRaw acc firstT firstM run i)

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

@[noinline] def callQuoter (prog answers maker sysvar : AccountView) (data len : UInt64) : SolanaM Unit :=
  svm_invoke_signed prog { ptr := data, len := len }
    metas [(answers, 1, 0), (maker, 0, 0), (sysvar, 0, 0)]
    infos [answers, maker, sysvar]
    seeds 0 0

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached core [main, zeroAt, stackSize, words, LeanSVM.Verify.PassedWalk.sumAll,
      LeanSVM.Verify.PassedWalk.saveKeys, InMemory.load, InMemory.store, InMemory.size]
    (main core askLoop stepLoop topLoop (fun slot data len => callQuoter (slot 2) (slot 3) (slot 1) (slot 5) data len) 0
      LeanSVM.getClockSlot input)

end CoreSpike
