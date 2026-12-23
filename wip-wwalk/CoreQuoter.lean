import LeanSVM
import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.PassedWalkCommand
import LeanSVM.Verify.DslArith
set_option autoImplicit false
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.OfferCall
namespace CoreQuoter

/-! Quotes every offer at the price offered. Data: count, request number, then `(price, units)` per offer. -/

def quoteLoop (answer ix count i : UInt64) : SolanaM Unit := do
  if h : i ≥ 8 then return ()
  else
    if i ≥ count then return ()
    let mark ← loadU64 (ix + 16 + i * 48 + 24) 0
    storeU64 (answer + 8 + i * 8) 0 (mark + mark / 200)   -- 50 bps above the mark: the premium moves
    quoteLoop answer ix count (i + 1)
termination_by (8 - i).toNat
decreasing_by exact LeanSVM.Verify.PassedWalk.up h

@[inline, dsl_unroll] def quoterMain (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing 1 input 1 fun cur => do
    let answer := AccountView.dataPtr (cur.slot 0)
    quoteLoop answer cur.ix.ptr (← loadU64 cur.ix.ptr 0) 0
    storeU64 answer 0 (← loadU64 cur.ix.ptr 8)

def quoter (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat [quoterMain] (quoterMain input)

end CoreQuoter
