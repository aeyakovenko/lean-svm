import LeanSVM.Verify.Arguments
import LeanSVM.Verify.AskHandlerForm
import LeanSVM.Verify.QueryTrailing
import LeanSVM.Verify.DslArith
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry

/-!
Trade ONE market per instruction against a matcher, with a margin check over two markets (`lean-svm#191`,
Percolator's Op 23 in small). The traded market is a declared account. The other market of the portfolio is passed
after the declared accounts and only read.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.AskHandlerTradeTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslArith

structure Read where
  maxSize : UInt64
  mark : UInt64        -- of the traded market
  other : UInt64       -- value of the position in the other market, at its mark
  position : UInt64
  capital : UInt64
  openInterest : UInt64
  seq : UInt64

arguments TradeArgs where
  maxSize : u64 @ 0

/-- Account 0, the portfolio: matcher program (0), key of market A (32), key of market B (64), position in A (96),
position in B (104), capital (112), request number (120). Account 1, market A: mark price (8), open interest (16).
Account 2: the matcher's account with the answer: request number (0), price (8), size (16). Account 3: the matcher
program. Passed: market B. -/
@[inline] def trade (_now : UInt64) : AskHandler 0 2 (Fin 4) 8 Read Unit (UInt64 × UInt64 × UInt64)
    (UInt64 × UInt64 × UInt64) where
  targets := nofun
  specs := [(0, { writable := true, owner := .program, minSize := 128 }),
            (1, { writable := true, owner := .program, minSize := 24 })]
  distinct := [(0, 1)]
  read := do
    Query.check (← Query.same (.field 0 32) (.account 1)) Err.invalidAccountData
    let maxSize ← TradeArgs.arg.maxSize
    let mark ← Query.word 1 8
    let openInterest ← Query.word 1 16
    let position ← Query.word 0 96
    let otherPosition ← Query.word 0 104
    let capital ← Query.word 0 112
    let seq ← Query.word 0 120
    let otherMark ← Query.withTrailing (.field 0 64) Err.notEnoughAccountKeys Err.invalidAccountData (do
      Query.check (← Query.same (.owner none) .program) Err.illegalOwner
      Query.word none 8)
    let other ← (checkedMul otherPosition otherMark).query
    Query.pure { maxSize, mark, other, position, capital, openInterest, seq }
  compute := fun _ _ => Pure.pure ()
  fields := nofun
  call := BoundCpiSpecExt.unsigned (.field 0 0) 3 112 24
    (fun r _ _ => IxBytes.u8 2 (IxBytes.u64 r.seq (IxBytes.u64 r.maxSize IxBytes.nil)))
    (fun _ _ _ => BoundEntries.cons 2 true false BoundEntries.nil)
  answerSpecs := [(2, { owner := .account 3, minSize := 24 })]
  answer := fun _ _ => do
    let seq ← Query.word 2 0
    let price ← Query.word 2 8
    let size ← Query.word 2 16
    Query.pure (seq, price, size)
  settle := fun r _ _ (seq, price, size) => do
    Scalar.require (seq == r.seq && price > 0 && size > 0 && size <= r.maxSize) Err.invalidAccountData
    let position ← Scalar.add r.position size
    let openInterest ← Scalar.add r.openInterest size
    let cost ← checkedMul price size
    let capital ← Scalar.sub r.capital cost
    let value ← checkedMul position r.mark
    let total ← Scalar.add value r.other
    Scalar.require (total / 10 <= capital) Err.insufficientFunds
    Pure.pure (position, openInterest, capital)
  replyTargets := fun i => if i = 0 then 0 else 1
  replies := fun i r _ _ _ (position, openInterest, capital) =>
    if i = 0 then Writes.put 96 position (Writes.put 112 capital (Writes.put 120 (r.seq + 1) Writes.nil))
    else Writes.put 16 openInterest Writes.nil
  event := fun _ _ _ (_, price, size) _ => ⟨1, price, size, 0, 0⟩

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat [trade] (AskHandler.entry trade LeanSVM.getClockSlot Err.invalidAccountData input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] one market, two-market margin: insns={res.insnCount} stack={res.stackBytes}"
  | .error err => throwError "does not certify: {err}"

end LeanSVM.Verify.AskHandlerTradeTest
