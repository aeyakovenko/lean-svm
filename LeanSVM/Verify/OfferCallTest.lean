import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.OfferCallExample
import LeanSVM.Verify.PassedWalkCommand
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Compiler.CertifyDriver

/-!
# The basket order, compiled

`entry` is the program; `LeanSVM/Verify/OfferCall` says what it is meant to do (not proved). `quoter` is a stand-in: it
answers each offer with the offer's first word as the price, and writes the request number back.

Written by hand until there is a command for it: the two loops, the call, and the lists of `unroll_reached`.
-/
set_option autoImplicit false

open Lean Elab Term in
/-- `unroll_entry_flat` over the given names and every definition that `root` reaches. -/
elab "unroll_reached " root:ident " [" ds:ident,* "] " t:term : term => do
  let w ← realizeGlobalConstNoOverload root
  let ids : Array Ident := ds.getElems ++ (LeanSVM.Verify.PassedWalk.reached (← getEnv) w).map mkIdent
  elabTerm (← `(unroll_entry_flat [$ids,*] $t)) none

namespace LeanSVM.Verify.OfferCall.Test
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.OfferCall.Example

@[inline, dsl_unroll] def saveRead (p : Ptr) (r : Read) : SolanaM Unit := do
  storeU64 p 0 r.cash
  storeU64 p 8 r.quoterCash
  storeU64 p 16 r.seq

@[inline, dsl_unroll] def loadRead (p : Ptr) : SolanaM Read :=
  return ⟨← loadU64 p 0, ← loadU64 p 8, ← loadU64 p 16⟩

@[reducible] instance storedRead : Stored Read := ⟨saveRead, loadRead⟩

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached basket [askBody, zeroAt, stackSize, storedRead, saveRead, loadRead, instStoredUInt64]
    (askBody basket acc firstT firstM run i)

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached basket [stepBody, storedRead, saveRead, loadRead, instStoredUInt64, instStoredUnit]
    (stepBody basket acc firstT firstM run i)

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

@[noinline] def callQuoter (prog answers : AccountView) (data len : UInt64) : SolanaM Unit :=
  svm_invoke_signed prog { ptr := data, len := len }
    metas [(answers, 1, 0)]
    infos [answers]
    seeds 0 0

def topLoop (_acc _firstT _firstM _run _i : UInt64) : SolanaM Unit := pure ()

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached basket [main, zeroAt, stackSize, words,
      LeanSVM.Verify.PassedWalk.sumAll, LeanSVM.Verify.PassedWalk.saveKeys, storedRead, saveRead, loadRead, instStoredUInt64, instStoredUnit]
    (main basket askLoop stepLoop topLoop (fun slot data len => callQuoter (slot 2) (slot 3) data len)
      LeanSVM.getClockSlot input)

/-! The called program. Data: count and request number, then `(id, units)` per offer. -/

def quoteLoop (answer ix count i : UInt64) : SolanaM Unit := do
  if h : i ≥ 8 then return ()
  else
    if i ≥ count then return ()
    storeU64 (answer + 8 + i * 8) 0 (← loadU64 (ix + 16 + i * 16) 0)
    quoteLoop answer ix count (i + 1)
termination_by (8 - i).toNat
decreasing_by exact PassedWalk.up h

@[inline, dsl_unroll] def quoterMain (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing 1 input 1 fun cur => do
    let answer := AccountView.dataPtr (cur.slot 0)
    quoteLoop answer cur.ix.ptr (← loadU64 cur.ix.ptr 0) 0
    storeU64 answer 0 (← loadU64 cur.ix.ptr 8)

def quoter (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat [quoterMain] (quoterMain input)

end LeanSVM.Verify.OfferCall.Test
