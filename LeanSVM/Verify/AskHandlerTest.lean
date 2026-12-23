import LeanSVM.Verify.AskHandler
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslArith

/-!
A one-leg matcher trade written with `AskHandler` (`lean-svm#191`, Percolator's Op 23 in small): ask the book's
matcher for a quote, read it from the matcher's account, check it, and book the trade.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.AskHandlerTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt

/-- Account 0 is our book: the matcher program (0..32), position (32), cash spent (40), request number (48).
Account 1 is the matcher's account: the answer's request number (0), price (8), size (16). Account 2 is the
matcher program. -/
@[inline] def trade (_now : UInt64) : AskHandler 0 1 (Fin 3) 8 (UInt64 × UInt64 × UInt64 × UInt64) Unit
    (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  targets := nofun
  specs := [(0, { writable := true, owner := .program, minSize := 56 })]
  read := do
    let maxSize ← Query.arg 0
    let position ← Query.word 0 32
    let spent ← Query.word 0 40
    let seq ← Query.word 0 48
    Query.pure (maxSize, position, spent, seq)
  compute := fun _ _ => Pure.pure ()
  fields := nofun
  call := BoundCpiSpecExt.unsigned (.field 0 0) 2 112 16
    (fun (_, _, _, seq) _ _ => IxBytes.u8 2 (IxBytes.u64 seq IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 1 true false BoundEntries.nil)
  answerSpecs := [(1, { owner := .account 2, minSize := 24 })]
  answer := fun _ _ => do
    let seq ← Query.word 1 0
    let price ← Query.word 1 8
    let size ← Query.word 1 16
    Query.pure (seq, price, size)
  settle := fun (maxSize, position, spent, seq) _ _ (answered, price, size) => do
    Scalar.require (answered == seq && price > 0 && size > 0 && size <= maxSize) Err.invalidAccountData
    let cost ← LeanSVM.Verify.DslArith.checkedMul price size
    let spent' ← Scalar.add spent cost
    let position' ← Scalar.add position size
    Pure.pure (position', spent')
  replyTargets := fun _ => 0
  replies := fun _ (_, _, _, seq) _ _ _ (position, spent) =>
    Writes.put 32 position (Writes.put 40 spent (Writes.put 48 (seq + 1) Writes.nil))
  event := fun _ _ _ (_, price, size) _ => ⟨1, price, size, 0, 0⟩

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry [trade] (AskHandler.entry trade LeanSVM.getClockSlot Err.invalidAccountData input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] ask then write: insns={res.insnCount} stack={res.stackBytes}"
  | .error err => throwError "does not certify: {err}"

end LeanSVM.Verify.AskHandlerTest
