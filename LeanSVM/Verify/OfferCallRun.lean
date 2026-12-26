import LeanSVM.Verify.OfferCall
import LeanSVM.Verify.Apart
import LeanSVM.Verify.PassedWalkRun
import LeanSVM.Verify.DslGenericEntry

/-!
# The compiled form of an `OfferCall`

Stack words of `run`: 0 program id, 8 the answer account's data, 16 markets, 24 last id, 32 offers or answers used,
40 instruction data, 48 and 56 records found in the taker's and the maker's table, 64.. the keys of `backRefs`,
96.. what `read` gave, 192.. the carried state, 288.. what `answer` gave, 384.. the call data, then one record of zeros.

An `AccountSpec` with `signer := true` has not certified here. Check the signer in `read` (`Query.signer`).

Table pointers go to the loops as arguments: a store through a pointer read back from the stack is refused. A loop
body that writes a passed account checks `requireNonDup` on it first.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.PassedWalk (View Table up layout countUsed findId sumAll zeroWords checkPassed checkRefs saveKeys)

/-- Nothing, kept in no words. -/
@[inline] instance : InMemory Unit where
  size := 0
  bytes := 0
  size_eq := rfl
  load _ := pure ()
  store _ _ := pure ()
  read _ _ := ()
  write s _ _ := s
  load_eq _ _ := rfl
  store_eq _ _ _ := rfl
  read_write _ _ _ _ := rfl
  read_local _ _ _ _ _ := rfl
  frame _ _ _ := rfl
  outside _ _ _ _ _ _ := rfl

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]

/-- The position record with this id that holds the key, or `count`. -/
@[inline] def findAt (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) (t : Table n) (first id : UInt64)
    (acc : AccountView) : SolanaM UInt64 := do
  let j ← findId first t.count (layout t.size t.used t.id) id 0
  if j < t.count then
    SolanaM.require (← pubkeyEq (first + j * t.size + t.key) (AccountView.keyPtr acc)) h.reads.err
  return j

def findFree (first size used count i : UInt64) : SolanaM UInt64 := do
  if hi : i ≥ count then return count
  else
    if (← loadU8 (first + i * size) used) == 0 then return i
    findFree first size used count (i + 1)
termination_by (count - i).toNat
decreasing_by exact up hi

/-- The record of a position, taking a free one if there is none. -/
@[inline] def placeAt (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) (t : Table n) (first id : UInt64)
    (acc : AccountView) : SolanaM Ptr := do
  let j ← findAt h t first id acc
  if j < t.count then return first + j * t.size
  else
    let f ← findFree first t.size t.used t.count 0
    SolanaM.require (f < t.count) h.reads.err
    let r := first + f * t.size
    storeU8 r t.used 1
    storeU64 r t.id id
    let key := AccountView.keyPtr acc
    storeU64 r t.key (← loadU64 key 0)
    storeU64 r (t.key + 8) (← loadU64 key 8)
    storeU64 r (t.key + 16) (← loadU64 key 16)
    storeU64 r (t.key + 24) (← loadU64 key 24)
    return r

/-- `p`, refused unless it can be the address of `room` bytes in the input. -/
@[inline] def inputAddr (p room : UInt64) : SolanaM UInt64 := do
  SolanaM.require (p >= 0x400000000) Err.invalidAccountData
  SolanaM.require (p < 0 - room) Err.invalidAccountData
  return p

@[inline] def legAt (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) (run i : UInt64) : SolanaM L := do
  h.reads.leg.run (← inputAddr ((← loadU64 run 40) + UInt64.ofNat h.reads.legFirst + i * UInt64.ofNat ll) (UInt64.ofNat ll))

@[inline, dsl_unroll] def zeroAt (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) : Nat :=
  384 + h.asks.headSize + maxOffers * h.asks.offerSize

@[inline, dsl_unroll] def stackSize (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) : Nat :=
  (zeroAt h + lr + 7) / 8 * 8

/-- `l` as `(from, to)`: the word at `src + from` to `dst + to`, one by one. For a `work` that brings what it reads
into its room. -/
@[inline, dsl_unroll] def copyWords (src dst : Ptr) : List (UInt64 × UInt64) → SolanaM Unit
  | [] => pure ()
  | (a, b) :: rest => do
    storeU64 dst b (← loadU64 src a)
    copyWords src dst rest

/-- `l` as `(total, more)`: the word at `src + more` added to the one at `dst + total`, one by one. For a `work` that
adds what its calculation gives to the state. -/
@[inline, dsl_unroll] def addWords (dst src : Ptr) : List (UInt64 × UInt64) → SolanaM Unit
  | [] => pure ()
  | (a, b) :: rest => do
    storeU64 dst a (← checkedAdd64 (← loadU64 dst a) (← loadU64 src b))
    addWords dst src rest

/-- `x` if `j < count`, else `y`. Not inlined: every `if` in a loop body is a join, which the certifier replays. -/
@[noinline] def pick (j count x y : UInt64) : UInt64 := if j < count then x else y

/-- First pass over one market: check it and find its records. `work room run leg data taker maker at` looks at it: it
writes the new state to `run + 192` and, for a traded market, the offer to `at`. `leg` is the market's leg in the
instruction data, `data` the market's data, `taker` and `maker` its records, or zeros. It may use `room`. It returns no
values: several words that live across the branch for a traded market do not certify. -/
@[inline, dsl_unroll] def askBody (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit)
    (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  let acc : AccountView := acc
  AccountView.requireNonDup acc h.reads.err
  checkPassed h.reads.market acc (← inputAddr (← loadU64 run 0) 32)
  let data := AccountView.dataPtr acc
  checkRefs h.reads.backRefs 64 data run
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
  let used ← loadU64 run 32
  -- always true. It bounds where `work` writes
  SolanaM.require (used <= UInt64.ofNat maxOffers) h.reads.err
  let at_ := run + UInt64.ofNat (384 + h.asks.headSize) + used * UInt64.ofNat h.asks.offerSize
  let legPtr ← inputAddr ((← loadU64 run 40) + UInt64.ofNat h.reads.legFirst + i * UInt64.ofNat ll) (UInt64.ofNat ll)
  work (run + UInt64.ofNat (stackSize h)) run legPtr data pt pm at_
  if h.reads.size (← legAt h run i) != 0 then
    let j ← loadU64 run 32
    SolanaM.require (j < UInt64.ofNat maxOffers) h.reads.err
    storeU64 run 32 (j + 1)

/-- `work` of `askBody` for a small calculation: in the loop body itself. -/
@[inline, dsl_unroll] def askInPlace (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    (_room run legPtr data pt pm at_ : Ptr) : SolanaM Unit := do
  let leg ← h.reads.leg.run legPtr
  let a ← InMemory.load (α := α) (run + 96)
  let row ← h.reads.row.run data
  let p ← h.reads.position.run pt
  let q ← h.reads.position.run pm
  let s ← (h.asks.look (← InMemory.load (run + 192)) a leg row p q).run
  InMemory.store (run + 192) s
  if h.reads.size leg != 0 then
    let v ← (h.asks.offer s a leg row p q).run
    (h.asks.offerWords v).emit at_ (pure ())

/-- Pass over the answers, for one market: find or make its records. `work room run leg answer data taker maker` does
the step: it writes the market, both records and the new state at `run + 192`. It may use `room`. -/
@[inline, dsl_unroll] def stepBody (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit)
    (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  let acc : AccountView := acc
  AccountView.requireNonDup acc h.reads.err
  if h.reads.size (← legAt h run i) != 0 then
    let data := AccountView.dataPtr acc
    let used ← loadU64 run 32
    SolanaM.require (used < UInt64.ofNat maxOffers) h.reads.err
    let answer ← inputAddr ((← loadU64 run 8) + UInt64.ofNat h.asks.answerFirst + used * UInt64.ofNat la) (UInt64.ofNat la)
    let id ← loadU64 data h.reads.taker.accId
    let rt ← placeAt h h.reads.taker firstT id acc
    let rm ← placeAt h h.reads.maker firstM id acc
    let legPtr ← inputAddr ((← loadU64 run 40) + UInt64.ofNat h.reads.legFirst + i * UInt64.ofNat ll) (UInt64.ofNat ll)
    work (run + UInt64.ofNat (stackSize h)) run legPtr answer data rt rm
    storeU64 run 32 (used + 1)

/-- `work` of `stepBody` for a small calculation: in the loop body itself. -/
@[inline, dsl_unroll] def inPlace (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    (_room run legPtr answerPtr data rt rm : Ptr) : SolanaM Unit := do
  let leg ← h.reads.leg.run legPtr
  let answer ← h.asks.record.run answerPtr
  let row ← h.perAnswer.row.run data
  let p ← h.perAnswer.position.run rt
  let q ← h.perAnswer.position.run rm
  let g ← InMemory.load (α := γ) (run + 288)
  let v ← (h.perAnswer.step (← InMemory.load (run + 192)) g leg answer row p q).run
  (h.perAnswer.marketWords v).emit data (pure ())
  (h.perAnswer.takerWords v).emit rt (pure ())
  (h.perAnswer.makerWords v).emit rm (pure ())
  InMemory.store (run + 192) (h.perAnswer.next v)

@[inline, dsl_unroll] def topOneRun (u : TopUp lr σ π τ) (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    (maker : Bool) (t : Table n) (first id run : UInt64) (acc : AccountView) : SolanaM Unit := do
  let j ← findAt h t first id acc
  if j < t.count then
    let r := first + j * t.size
    let p ← u.view.run r
    let v ← (u.compute maker (← InMemory.load (run + 192)) p).run
    (u.words v).emit r (pure ())
    let gone := u.empty v
    InMemory.store (run + 192) (u.next v)
    if gone then zeroWords r 0 (t.size >>> 3)

@[inline, dsl_unroll] def topBody (u : TopUp lr σ π τ) (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  let acc : AccountView := acc
  AccountView.requireNonDup acc h.reads.err
  let leg ← legAt h run i
  if h.reads.size leg != 0 then
    let id ← loadU64 (AccountView.dataPtr acc) h.reads.taker.accId
    topOneRun u h false h.reads.taker firstT id run acc
    topOneRun u h true h.reads.maker firstM id run acc

@[inline, dsl_unroll] def words : List Nat → List UInt64
  | [] => []
  | o :: rest => UInt64.ofNat o :: words rest

/-- The call: its head behind the offers, the call itself, the header of the answer. -/
@[inline, dsl_unroll] def send (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) (slot : UInt64) (a : α) (cur : Cursor (Fin n))
    (run : UInt64) : SolanaM Unit := do
  let offers ← loadU64 run 32
  SolanaM.require (offers <= UInt64.ofNat maxOffers) h.reads.err
  let data := run + 384
  (h.asks.head a slot offers).emit data (pure ())
  let program := cur.slot h.asks.program
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr program) cur.pid)) Err.incorrectProgramId
  call cur.slot data (UInt64.ofNat h.asks.headSize + offers * UInt64.ofNat h.asks.offerSize)
  let g ← (guardedRead h.asks.answerSpecs Err.invalidAccountData [] (h.asks.answer a)).run cur
  InMemory.store (run + 288) g

/-- The sums, the check, and the two table headers. -/
@[inline, dsl_unroll] def finish (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) (a : α) (g : γ)
    (taker maker firstT firstM run : UInt64) : SolanaM Unit :=
  sumAll firstT h.reads.taker.size h.reads.taker.count (words h.atEnd.takerSums) fun ts =>
    sumAll firstM h.reads.maker.size h.reads.maker.count (words h.atEnd.makerSums) fun ms => do
      let s ← InMemory.load (α := σ) (run + 192)
      let v ← (h.atEnd.check s a g ts ms).run
      (h.atEnd.takerHead v).emit taker (pure ())
      (h.atEnd.makerHead v).emit maker (pure ())

/-- All but where the answers come from. `reply` runs between the two passes, `main` passes `send`. A handler that
needs no quoter, because the legs of the instruction data say the prices, passes a `reply` that does nothing: the steps
and all that follows are the same. -/
@[inline, dsl_unroll] def mainWith (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit)
    (reply : α → Cursor (Fin n) → UInt64 → Ptr → SolanaM Unit) (room : Nat)
    (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input h.reads.err fun cur => do
    let slot ← clock
    SolanaM.require (cur.ix.len >= len) Err.invalidInstructionData
    let a ← (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).run cur
    let k := cur.rest.count
    SolanaM.require (k <= UInt64.ofNat h.reads.max) h.reads.err
    SolanaM.require (cur.ix.len >= UInt64.ofNat h.reads.legFirst + k * UInt64.ofNat ll) Err.invalidInstructionData
    let taker := AccountView.dataPtr (cur.slot h.reads.taker.acc)
    let maker := AccountView.dataPtr (cur.slot h.reads.maker.acc)
    let firstT := taker + h.reads.taker.first
    let firstM := maker + h.reads.maker.first
    let run ← stackAlloc (UInt64.ofNat (stackSize h + room))
    zeroWords run 0 (UInt64.ofNat (stackSize h / 8))
    storeU64 run 0 cur.pid
    storeU64 run 8 (AccountView.dataPtr (cur.slot h.asks.answers))
    storeU64 run 16 k
    storeU64 run 40 cur.ix.ptr
    saveKeys cur.slot h.reads.backRefs 64 run
    InMemory.store (run + 96) a
    InMemory.store (run + 192) (h.asks.start a slot)
    ask cur.rest.start firstT firstM run 0
    if h.reads.takerAll then
      let used ← countUsed firstT h.reads.taker.count
        (layout h.reads.taker.size h.reads.taker.used h.reads.taker.id) 0 0
      SolanaM.require (used == (← loadU64 run 48)) h.reads.err
    if h.reads.makerAll then
      let used ← countUsed firstM h.reads.maker.count
        (layout h.reads.maker.size h.reads.maker.used h.reads.maker.id) 0 0
      SolanaM.require (used == (← loadU64 run 56)) h.reads.err
    reply a cur slot run
    storeU64 run 32 0
    step cur.rest.start firstT firstM run 0
    let g ← InMemory.load (α := γ) (run + 288)
    let s ← (h.atEnd.settle (← InMemory.load (run + 192)) a g).run
    InMemory.store (run + 192) s
    match h.atEnd.topUp with
    | Option.none => pure ()
    | Option.some _ => top cur.rest.start firstT firstM run 0
    finish h a g taker maker firstT firstM run

/-- The loops and the call are passed in, one copy per instance: `loop acc takerFirst makerFirst run i`, and
`call slot data len`, the call of `asks.program` with `asks.accounts`. `room` bytes after the frame are for the `work`
of `askBody` and `stepBody`, which say what `look`, `offer` and `step` say. -/
@[inline, dsl_unroll] def main (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit)
    (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) (room : Nat)
    (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  mainWith h ask step top (fun a cur slot run => send h call slot a cur run) room clock input

/-- The same with no quoter: the offers are the trades, and the passes over the markets follow at once. -/
@[inline, dsl_unroll] def mainDirect (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (room : Nat)
    (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  mainWith h ask step top (fun _ _ _ _ => Pure.pure ()) room clock input

end LeanSVM.Verify.OfferCall
