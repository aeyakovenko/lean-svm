import Percolator.Core.Impl.TradeFill
import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.PassedWalkCommand
import LeanSVM.Compiler.CertifyDriver
set_option autoImplicit false

/-! Spike: Core's trade with a matcher as an `OfferCall`, with the real `fill`. Not Core's source yet. -/

open Lean Elab Term in
elab "unroll_reached " root:ident " [" ds:ident,* "] " t:term : term => do
  let w ← realizeGlobalConstNoOverload root
  let ids : Array Ident := ds.getElems ++ (LeanSVM.Verify.PassedWalk.reached (← getEnv) w).map mkIdent
  elabTerm (← `(unroll_entry_flat [$ids,*] $t)) none

namespace CoreSpike
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.OfferCall
open LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl
open LeanSVM.Verify.InMemory (iso)
open LeanSVM.Verify.PassedWalk (View Table)

/-! ### Records in memory: their fields in order -/

@[inline] instance : InMemory Settle.Side :=
  iso (fun x => (x.k, x.contracts, x.units)) (fun (a, b, c) => ⟨a, b, c⟩) (fun _ => rfl)
@[inline] instance : InMemory Settle.Pool :=
  iso (fun x => (x.cash, x.insurance, x.owed, x.lent, x.lentEver, x.repaidEver))
    (fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩) (fun _ => rfl)
@[inline] instance : InMemory TradeStep.Terms :=
  iso (fun x => (x.mark, x.imBps, x.mmBps, x.minMargin, x.lendBps, x.active, x.feeBps, x.maxContracts, x.maxMoveBps,
      x.premium))
    (fun (a, b, c, d, e, f, g, h, i, j) => ⟨⟨a, b, c, d, e, f⟩, g, h, i, j⟩) (fun _ => rfl)
@[inline] instance : InMemory TradeFill.Order :=
  iso (fun x => (x.mode, x.qty, x.price)) (fun (a, b, c) => ⟨a, b, c⟩) (fun _ => rfl)
@[inline] instance : InMemory TradeFill.Book :=
  iso (fun x => (x.long, x.short, x.pool, x.openLegs, x.fees, x.premium))
    (fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩) (fun _ => rfl)
@[inline] instance : InMemory TradeFill.Position :=
  iso (fun x => (x.long, x.short, x.entryK, x.unpaid, x.mm, x.im, x.lock))
    (fun (a, b, c, d, e, f, g) => ⟨a, b, c, d, e, f, g⟩) (fun _ => rfl)

/-! ### The calculation, apart -/

/-- What one fill leaves: the words that are written, and the two tallies. -/
structure Out where
  (longContracts longUnits shortContracts shortUnits : UInt64)
  pool : Settle.Pool
  (openLegs fees premium : UInt64)
  (taker maker : TradeFill.Position)
  (debtT freedT getsT paysT addsT debtM freedM getsM paysM addsM : UInt64)

@[inline] instance : InMemory Out :=
  iso (fun x => (x.longContracts, x.longUnits, x.shortContracts, x.shortUnits, x.pool, x.openLegs, x.fees, x.premium,
      x.taker, x.maker, x.debtT, x.freedT, x.getsT, x.paysT, x.addsT, x.debtM, x.freedM, x.getsM, x.paysM, x.addsM))
    (fun (a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t) =>
      ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t⟩) (fun _ => rfl)

abbrev Arg := TradeStep.Terms × TradeFill.Order × TradeFill.Book × TradeFill.Position × TradeFill.Position

@[inline] def coreFill (x : Arg) : Scalar Out := do
  let (m, (a, n), (b, k)) ← TradeFill.fill x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  return ⟨m.long.contracts, m.long.units, m.short.contracts, m.short.units, m.pool, m.openLegs, m.fees, m.premium,
    a, b, n.debt, n.freed, n.gets, n.pays, if n.adds then 1 else 0,
    k.debt, k.freed, k.gets, k.pays, if k.adds then 1 else 0⟩

@[noinline] def fillFn (i o : Ptr) : SolanaM Unit :=
  unroll_entry_flat [Apart.body, coreFill, InMemory.load, InMemory.store, InMemory.size,
    TradeFill.fill, TradeFill.place, TradeFill.allowed, TradeFill.worth, Settle.setMargins, Settle.marginFor,
    Settle.greatest, Settle.shareOfValue, DslArith.bpsCeil, DslArith.mulDivCeil, Settle.contractsOf,
    TradeMoney.pay, TradeStep.movePremium, Settle.excess, TradeMoney.Split.charged, TradeMoney.Split.takenOff,
    TradeSides.move, DslArith.mulDivFloor, TradeBook.bookBoth, TradeBook.payBoth, Settle.payGains,
    DslArith.bpsFloor, TradeBook.book, Settle.collect, Settle.settle, Settle.shareUp, Settle.shareDown,
    TradeMoney.split, Settle.least, Settle.most, TradeFill.topUp, TradeFill.fillTaker, TradeFill.Purse.check,
    TradeFill.Purse.settled, TradeFill.Purse.add, DslArith.checkedAdd, DslArith.checkedSub]
    (Apart.body coreFill i o)

/-! ### The instance -/

structure Read where
  (capT capM seq : UInt64)

structure St where
  (dT fT gT pT aT dM fM gM pM aM : UInt64)

structure Lock where
  (mm lock : UInt64)

structure Sums where
  (capT capM : UInt64)

structure Top where
  (lock : UInt64)
  s : St

structure Stepped where
  o : Out
  s : St

@[inline] instance : InMemory Read :=
  iso (fun x => (x.capT, x.capM, x.seq)) (fun (a, b, c) => ⟨a, b, c⟩) (fun _ => rfl)
@[inline] instance : InMemory St :=
  iso (fun x => (x.dT, x.fT, x.gT, x.pT, x.aT, x.dM, x.fM, x.gM, x.pM, x.aM))
    (fun (a, b, c, d, e, f, g, h, i, j) => ⟨a, b, c, d, e, f, g, h, i, j⟩) (fun _ => rfl)

def holdings (account : Fin 5) : Table 5 :=
  { acc := account, first := 40, size := 104, count := 8, used := 0, id := 8, key := 16, accId := 0 }

def reads : Reads 5 0 104 240 8 Read UInt64 UInt64 UInt64 where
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
  row := View.u64 160            -- the mark price
  position := pure 0             -- the ask pass does not read it yet
  legFirst := 0
  leg := View.u64 0
  size units := units

def asks : Asks 5 0 8 Read UInt64 UInt64 UInt64 UInt64 Unit St (UInt64 × UInt64) where
  start _ _ := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  look s _ _ _ _ _ := Scalar.pure s
  offer _ _ units mark _ _ := Scalar.pure (mark, units)
  offerWords o := .put 0 o.1 <| .put 8 o.2 .nil
  headSize := 16
  offerSize := 16
  head a _ count := .put 0 count <| .put 8 (a.seq + 1) .nil
  program := 2
  accounts := [(3, true)]
  answerSpecs := [(3, { writable := true, minSize := 72 })]
  answer a := do
    Query.check ((← Query.word 3 0) == a.seq + 1) Err.invalidAccountData
  answers := 3
  answerFirst := 8
  record := View.u64 0

/-- The market as one fill reads it. -/
def marketView : View 240 (TradeStep.Terms × TradeFill.Book) := do
  let t : TradeStep.Terms :=
    { mark := ← View.u64 160, imBps := ← View.u64 168, mmBps := ← View.u64 176, minMargin := ← View.u64 184
      lendBps := ← View.u64 192, active := (← View.u64 200) == 1, feeBps := ← View.u64 208
      maxContracts := ← View.u64 216, maxMoveBps := ← View.u64 224, premium := (← View.u64 232) == 1 }
  let long : Settle.Side := ⟨← View.u64 8, ← View.u64 16, ← View.u64 24⟩
  let short : Settle.Side := ⟨← View.u64 32, ← View.u64 40, ← View.u64 48⟩
  let pool : Settle.Pool :=
    ⟨← View.u64 88, ← View.u64 96, ← View.u64 104, ← View.u64 112, ← View.u64 120, ← View.u64 128⟩
  return (t, ⟨long, short, pool, ← View.u64 136, ← View.u64 144, ← View.u64 152⟩)

def positionView : View 104 TradeFill.Position := do
  return ⟨← View.u64 48, ← View.u64 56, ← View.u64 64, ← View.u64 72, ← View.u64 80, ← View.u64 88, ← View.u64 96⟩

@[inline] def tally (s : St) (o : Out) : Scalar St := do
  return ⟨← checkedAdd s.dT o.debtT, ← checkedAdd s.fT o.freedT, ← checkedAdd s.gT o.getsT,
    ← checkedAdd s.pT o.paysT, ← checkedAdd s.aT o.addsT, ← checkedAdd s.dM o.debtM, ← checkedAdd s.fM o.freedM,
    ← checkedAdd s.gM o.getsM, ← checkedAdd s.pM o.paysM, ← checkedAdd s.aM o.addsM⟩

@[inline] def argument (units price : UInt64) (row : TradeStep.Terms × TradeFill.Book) (p q : TradeFill.Position) :
    Arg := (row.1, ⟨4, units, price⟩, row.2, p, q)

def positionWords (x : TradeFill.Position) : LeanSVM.Writes :=
  .put 48 x.long <| .put 56 x.short <| .put 64 x.entryK <| .put 72 x.unpaid <| .put 80 x.mm <| .put 88 x.im <|
    .put 96 x.lock .nil

def perAnswer : PerAnswer 104 240 (TradeStep.Terms × TradeFill.Book) TradeFill.Position UInt64 UInt64 Unit St
    Stepped where
  row := marketView
  position := positionView
  step s _ units price row p q := do
    let o ← coreFill (argument units price row p q)
    return ⟨o, ← tally s o⟩
  next v := v.s
  marketWords v :=
    let o := v.o
    .put 16 o.longContracts <| .put 24 o.longUnits <| .put 40 o.shortContracts <| .put 48 o.shortUnits <|
    .put 88 o.pool.cash <| .put 96 o.pool.insurance <| .put 104 o.pool.owed <| .put 112 o.pool.lent <|
    .put 120 o.pool.lentEver <| .put 128 o.pool.repaidEver <| .put 136 o.openLegs <| .put 144 o.fees <|
    .put 152 o.premium .nil
  takerWords v := positionWords v.o.taker
  makerWords v := positionWords v.o.maker

/-- `perAnswer.step` with `fill` in a function of its own. -/
@[inline, dsl_unroll] def work (buf : Ptr) (s : St) (_ : Unit) (units price : UInt64)
    (row : TradeStep.Terms × TradeFill.Book) (p q : TradeFill.Position) : SolanaM Stepped := do
  let o ← Apart.call (β := Out) fillFn buf (argument units price row p q)
  return ⟨o, ← (tally s o).run⟩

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
      if maker then s.fM - more else s.fM, s.gM, s.pM, s.aM⟩⟩
  next t := t.s
  words t := .put 96 t.lock .nil
  empty _ := false

def atEnd : AtEnd 104 Read Lock Unit St Top Sums where
  settle s a _ := do
    let t ← settleOne a.capT s.dT s.fT s.gT s.pT
    let m ← settleOne a.capM s.dM s.fM s.gM s.pM
    return ⟨s.dT, t, s.gT, s.pT, s.aT, s.dM, m, s.gM, s.pM, s.aM⟩
  topUp := some topUp
  takerSums := [96, 80, 88]
  makerSums := [96, 80, 88]
  check s _ _ t m :=
    match t, m with
    | [lockT, mmT, imT], [lockM, mmM, imM] => do
      let free := lockT == mmT && lockM == mmM
      -- not `||`: that does not certify
      if s.aT != 0 then Scalar.require free Err.insufficientFunds
      Scalar.require (imT ≤ s.fT + lockT) Err.insufficientFunds
      Scalar.require (imM ≤ s.fM + lockM) Err.insufficientFunds
      return ⟨s.fT, s.fM⟩
    | _, _ => Scalar.pure ⟨0, 0⟩
  takerHead c := .put 0 c.capT .nil
  makerHead c := .put 0 c.capM .nil

def core : OfferCall 5 0 8 104 240 8 Read UInt64 UInt64 UInt64 UInt64 Unit St (UInt64 × UInt64) Stepped Top Sums Lock
    (TradeStep.Terms × TradeFill.Book) TradeFill.Position :=
  ⟨reads, asks, perAnswer, atEnd⟩

/-! ### The loops and the call -/

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [askBody, zeroAt, stackSize, InMemory.load, InMemory.store, InMemory.size]
    (askBody core acc firstT firstM run i)

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [stepBody, work, placeAt, findAt, legAt, zeroAt, stackSize, Apart.call,
      InMemory.load, InMemory.store, InMemory.size]
    (stepBody core work acc firstT firstM run i)

@[noinline] def topOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [topBody, topOneRun, legAt, findAt, InMemory.load, InMemory.store, InMemory.size]
    (topBody topUp core acc firstT firstM run i)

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

def topLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    topOne acc firstT firstM run i
    topLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

@[noinline] def callQuoter (prog answers : AccountView) (data len : UInt64) : SolanaM Unit :=
  svm_invoke_signed prog { ptr := data, len := len }
    metas [(answers, 1, 0)]
    infos [answers]
    seeds 0 0

/-- Argument and result of `fill`. -/
def room : Nat := 632

example : (InMemory.size Arg + InMemory.size Out).toNat = room := rfl

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached core [main, zeroAt, stackSize, words, room, LeanSVM.Verify.PassedWalk.sumAll,
      LeanSVM.Verify.PassedWalk.saveKeys, InMemory.load, InMemory.store, InMemory.size]
    (main core askLoop stepLoop topLoop (fun slot data len => callQuoter (slot 2) (slot 3) data len) room
      LeanSVM.getClockSlot input)

end CoreSpike
