import Percolator.Core.Impl.TradeFill
import Percolator.Core.Impl.Portfolio
import LeanSVM.Verify.OfferCallDirect
set_option autoImplicit false

/-! Op 11 from OfferCall's parts: the same frame, passes, step, top-up, sums and check as a call with a quoter, only
with quantity and price in the legs and nothing between the passes. A spike: no proofs.

Accounts: dex, buyer, seller, their owners (sign), then every market that is traded or in which either holds a
position. Data: opcode, one byte, then per market `[buyer only reduces, seller only reduces, quantity : u64,
price : u64]`; quantity 0: the market is only looked at. Written from wwalk's spike 2. -/
namespace Op11Direct
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.OfferCall
open LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl
open LeanSVM.Verify.PassedWalk (View Table)

/-! ### The calculation, apart -/

/-! ### Core's records (core-landing, `Percolator.Records`) -/


structure Read where
  (capT capM : UInt64)

/-- `aT` counts the fills for which the buyer needs initial margin, plus `2^32` if a market of the taker has no young price and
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
  (buyerOnly sellerOnly : UInt8)
  (qty price : UInt64)

@[inline] instance : InMemory Read :=
  InMemory.iso (fun x => (x.capT, x.capM)) (fun (a, b) => ⟨a, b⟩) (fun _ => rfl)
@[inline] instance : InMemory St :=
  InMemory.iso (fun x => (x.dT, x.fT, x.gT, x.pT, x.aT, x.dM, x.fM, x.gM, x.pM, x.aM, x.credT, x.credM))
    (fun (a, b, c, d, e, f, g, h, i, j, k, l) => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩) (fun _ => rfl)

def holdings (account : Fin 5) : Table 5 :=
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

/-- A market that either holds a position in, or that is traded. A traded one needs no freshness: the step books it,
and adds its credit. -/
@[inline] def lookCalc (capT capM qty slot aT credT credM : UInt64) (m : MarketAsk) (p q : Pos) :
    Scalar (UInt64 × UInt64 × UInt64) := do
  let stale := staleOf m slot
  let inT := TradeFill.pick (p.long ||| p.short ||| qty) 1 0
  let inM := TradeFill.pick (q.long ||| q.short ||| qty) 1 0
  let aT := aT ||| ((stale &&& inT) <<< 32) ||| ((stale &&& inM) <<< 33)
  if qty == 0 then
    upToDate m p capT
    upToDate m q capM
    let t ← creditOf (isActive m.word0) m.word0 m.cash m.insurance m.owed m.lent p.unpaid
    let k ← creditOf (isActive m.word0) m.word0 m.cash m.insurance m.owed m.lent q.unpaid
    return (aT, ← checkedAdd credT t, ← checkedAdd credM k)
  else return (aT, credT, credM)

def reads : Reads 5 2 96 424 18 Read MarketAsk Pos Order where
  specs := [(0, { owner := .program, minSize := 80, tag := some (0, 0x58454450) }),
            (1, { writable := true, owner := .program, minSize := 904, tag := some (0, 0x4F4C4650) }),
            (2, { writable := true, owner := .program, minSize := 904, tag := some (0, 0x4F4C4650) })]
  distinct := [(1, 2)]
  read := do
    Query.check (← Query.signer 3) Err.missingRequiredSignature
    Query.check (← Query.signer 4) Err.missingRequiredSignature
    Query.check (!(← Query.same (.account 3) (.account 4))) Err.invalidArgument
    Query.check (← Query.same (.field 1 8) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 2 8) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 1 40) (.account 3)) Err.illegalOwner
    Query.check (← Query.same (.field 2 40) (.account 4)) Err.illegalOwner
    return ⟨← Query.word 1 104, ← Query.word 2 104⟩
  market := { owner := .program, writable := true, minSize := 424, tag := some (0, 0x50544B4D) }
  backRefs := [(16, 0)]
  taker := holdings 1
  maker := holdings 2
  row := marketAsk
  position := posAsk
  legFirst := 2
  leg := order
  size o := o.qty

/-- Nothing is asked: the legs say quantity and price. -/
def asks : Asks 5 2 0 Read MarketAsk Pos Order Unit Unit St Unit where
  start _ slot := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, slot <<< 32, 0, 0⟩
  look s a o m p q := do
    let (aT, credT, credM) ← lookCalc a.capT a.capM o.qty (s.aM >>> 32) s.aT s.credT s.credM m p q
    return { s with aT, credT, credM }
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

def perAnswer : PerAnswer 96 424 UInt64 UInt64 Order Unit Unit St Unit where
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
      TradeFill.Purse.check ⟨s.fT, lockT, mmT, imT, ⟨0, 0, s.gT, s.pT, (s.aT &&& 0xFFFFFFFF) != 0⟩⟩
        (((s.aT >>> 32) &&& 1) == 0) s.credT
      TradeFill.Purse.check ⟨s.fM, lockM, mmM, imM, ⟨0, 0, s.gM, s.pM, (s.aM &&& 0xFFFFFFFF) != 0⟩⟩
        (((s.aT >>> 33) &&& 1) == 0) s.credM
      return ⟨s.fT, lockT, mmT, imT, s.fM, lockM, mmM, imM⟩
    | _, _ => Scalar.pure ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  takerHead c := .put 104 c.capT <| .put 112 c.lockT <| .put 120 c.mmT <| .put 128 c.imT .nil
  makerHead c := .put 104 c.capM <| .put 112 c.lockM <| .put 120 c.mmM <| .put 128 c.imM .nil

def core : OfferCall 5 2 0 96 424 18 Read MarketAsk Pos Order Unit Unit St Unit Unit Top Sums Held UInt64 UInt64 :=
  ⟨reads, asks, perAnswer, atEnd⟩

open LeanSVM.Verify.OfferCall in
example : Rep.Fits core 0 where
  read := by decide
  state := by decide
  answer := by decide
  backRefs := by decide
  most := by decide
  legs := by decide
  signer := rfl
  magic := rfl
  tag := fun off v eq => by
    cases eq
    decide
  refsIn := by decide
  stack := by decide
  taker := by
    refine ⟨?_, by decide, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, by decide⟩
    constructor
    all_goals decide
  maker := by
    refine ⟨?_, by decide, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl, by decide⟩
    constructor
    all_goals decide
  tables := by decide
  notPassed := by decide
  market := ⟨rfl, rfl, by decide, by decide⟩
  listed := by decide
  answerBounded := fun a y long =>
    VerifiedHandler.guardedRead_bounded _ _ _ _ (by decide) (fun _ _ _ _ => trivial) y long
  offer := fun _ _ no => nomatch no
  head := fun _ _ _ _ no => nomatch no
  marketWords := fun _ => ⟨fun _ no => (nomatch no), fun _ no => (nomatch no)⟩
  takerWords := fun _ _ no => nomatch no
  makerWords := fun _ _ no => nomatch no
  topWords := fun u eq v => by
    cases eq
    refine ⟨fun p at_ => ?_, fun p at_ => ?_⟩
    all_goals
      obtain rfl := List.mem_singleton.mp at_
      change 88 + 8 ≤ 96
      decide
  takerSums := by decide
  makerSums := by decide
  takerHead := fun v p at_ => by
    change p ∈ [(104, v.capT), (112, v.lockT), (120, v.mmT), (128, v.imT)] at at_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
    rcases at_ with rfl | rfl | rfl | rfl
    all_goals exact Nat.le_of_ble_eq_true rfl
  makerHead := fun v p at_ => by
    change p ∈ [(104, v.capM), (112, v.lockM), (120, v.mmM), (128, v.imM)] at at_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
    rcases at_ with rfl | rfl | rfl | rfl
    all_goals exact Nat.le_of_ble_eq_true rfl
end Op11Direct
