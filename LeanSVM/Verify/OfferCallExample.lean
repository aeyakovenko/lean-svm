import LeanSVM.Verify.OfferCall
import LeanSVM.Verify.DslArith

/-!
# A basket order (example for `OfferCall`)

A user buys up to 8 assets from one quoting program in one instruction, all or nothing.

Accounts: 0 the user's portfolio, 1 the quoter's inventory, 2 the quoting program, 3 the quoting program's answer
account, 4 the user (signs). Then one account per asset, in rising order of the asset's id.

* Asset: id at 0, the most that one order may buy at 8.
* Portfolio and inventory: cash at 0, a key at 8 (the user, in the inventory the answer account), then 8 records from
  40: used byte at 0, asset id at 8, asset account at 16, units at 48.
* Instruction data: for the `i`-th asset account, the number of units to buy, 8 bytes at `8 * i`. 0 buys nothing.
* Answer account: the request number at 0, then one price per bought asset from 8.

The quoter is asked `count, request number` and, per bought asset, `id, units`. It answers with a price for each.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Example
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM.Verify.PassedWalk (View Table)

def holdings (account : Fin 5) : Table 5 :=
  { acc := account, first := 40, size := 56, count := 8, used := 0, id := 8, key := 16, accId := 0 }

structure Read where
  (cash quoterCash seq : UInt64)

structure Cash where
  (user quoter : UInt64)

structure Asset where
  (id most : UInt64)

def reads : Reads 5 0 56 16 8 Read Asset UInt64 UInt64 where
  specs := [(0, { writable := true, owner := .program, minSize := 488 }),
            (1, { writable := true, owner := .program, minSize := 488 }),
            (3, { writable := true, minSize := 72 })]
  distinct := [(0, 1)]
  read := do
    Query.check (← Query.signer 4) Err.missingRequiredSignature   -- not as a spec: that does not certify here
    Query.check (← Query.same (.field 0 8) (.account 4)) Err.illegalOwner
    Query.check (← Query.same (.field 1 8) (.account 3)) Err.invalidAccountData
    Query.check (← Query.same (.owner 3) (.account 2)) Err.illegalOwner
    return ⟨← Query.word 0 0, ← Query.word 1 0, ← Query.word 3 0⟩
  market := { owner := .program, writable := true, minSize := 16 }
  backRefs := []
  taker := holdings 0
  maker := holdings 1
  row := do return ⟨← View.u64 0, ← View.u64 8⟩    -- the asset's id and the most one order may buy
  position := View.u64 48        -- units
  legFirst := 0
  leg := View.u64 0              -- units to buy
  size units := units
  max := 8                       -- assets in one order
  takerAll := false              -- an order need not name what the user or the quoter holds besides
  makerAll := false

def asks : Asks 5 0 8 Read Asset UInt64 UInt64 UInt64 Unit UInt64 (UInt64 × UInt64) where
  start _ _ := 0                                  -- carried: what the user has to pay so far
  look spent _ units asset _ _ := do
    Scalar.require (units ≤ asset.most) Err.invalidArgument
    return spent
  offer _ _ units asset _ _ := Scalar.pure (asset.id, units)
  offerWords o := .put 0 o.1 <| .put 8 o.2 .nil
  headSize := 16
  offerSize := 16
  head a _ count := .put 0 count <| .put 8 (a.seq + 1) .nil
  program := 2
  accounts := [(3, true)]
  answerSpecs := [(3, { writable := true, minSize := 72 })]
  answer a := do
    Query.check (← Query.same (.owner 3) (.account 2)) Err.illegalOwner
    Query.check ((← Query.word 3 0) == a.seq + 1) Err.invalidAccountData   -- not an old answer
  answers := 3
  answerFirst := 8
  record := View.u64 0           -- the price of one unit

/-- What one bought asset does: the user gets the units, the inventory gives them up, the cost is added. -/
structure Bought where
  (spent userUnits quoterUnits : UInt64)

def perAsset : PerAnswer 56 16 UInt64 UInt64 UInt64 UInt64 Unit UInt64 Bought where
  row := pure 0                   -- nothing of the asset is needed again
  position := View.u64 48
  step spent _ units price _ mine theirs := do
    let cost ← checkedMul units price
    return ⟨← checkedAdd spent cost, ← checkedAdd mine units, ← checkedSub theirs units⟩
  next b := b.spent
  marketWords _ := .nil
  takerWords b := .put 48 b.userUnits .nil
  makerWords b := .put 48 b.quoterUnits .nil

def atEnd : AtEnd 56 Read UInt64 Unit UInt64 Unit Cash where
  check spent a _ _ _ := do      -- the user can pay
    Scalar.require (spent ≤ a.cash) Err.insufficientFunds
    return ⟨a.cash - spent, ← checkedAdd a.quoterCash spent⟩
  takerHead c := .put 0 c.user .nil
  makerHead c := .put 0 c.quoter .nil

def basket : OfferCall 5 0 8 56 16 8 Read Asset UInt64 UInt64 UInt64 Unit UInt64 (UInt64 × UInt64)
    Bought Unit Cash UInt64 UInt64 UInt64 :=
  ⟨reads, asks, perAsset, atEnd⟩

end LeanSVM.Verify.OfferCall.Example
