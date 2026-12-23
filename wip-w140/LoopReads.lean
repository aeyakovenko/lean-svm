import LeanSVM.Verify.HandlerReads
import LeanSVM.Verify.StepHandler

/-! Statement only (lean-svm#136): the loop of a `StepHandler` ignores the bytes behind the accounts' data. -/
set_option autoImplicit false

namespace LeanSVM.Verify.StepHandler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open TxForward
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.PassedWalk LeanSVM.Verify.Handler LeanSVM.Verify.HandlerContract

variable {n : Nat} {len : UInt64} {α β : Type}

/-- What a handler with a loop makes of the accounts and data `x`: an error, or the last table. Memory is not named. -/
def outcome (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) (x : Inputs (Fin n)) (slot : UInt64) :
    Except UInt64 ByteArray := do
  let (a, new) ← (withLoop h l slot).decision x slot
  l.result a x.ix (startTable h l x a slot new)

/-- The bytes behind the data of the accounts change nothing in what the checks and all steps of the loop do.

`t` is any memory that holds the transaction, with anything at all in the free bytes behind the accounts' data. The run
is refused with the error that `outcome` gives, or the table account holds the table that `outcome` gives and no other
byte above the stack has changed. `outcome` does not know `t`.

It does not say that no such byte is read: a step may read one and drop it. It says nothing about the log. -/
def IgnoresBehind (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) : Prop :=
  ∀ {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (count : n ≤ ms.length)
    (_ : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true) (slot : UInt64) {t : SvmState},
    MemStackOr b.sPre t (BehindData c ms sg) →
    let at_ := b.dataPtr (prefixIndex n count l.table)
    let size := (b.acct (prefixIndex n count l.table)).data.size
    StepLoop.Runs
      (fun table post => table.size = size ∧ readByteArray post at_ size = table ∧
        MemStackOr t post (inSpanNat at_ size))
      ((withLoop h l slot).run (pure slot) (trailingCursor b (prefixIndex n count) n)) t
      ((outcome h l (trailingInputs c ms sg ix pid (prefixIndex n count) n) slot).map (((), ·)))

/-- The premises are those of `ran` and `works`, so a program that has these has nothing more to prove. -/
theorem behind_ignored (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α)
    (safe : ∀ slot, (withLoop h l slot).toUpdateN.Safe) (bound : ∀ slot, (withLoop h l slot).toUpdateN.Bounded)
    (refines : l.Refines) (checked : Checked h l) : IgnoresBehind h l := sorry

end LeanSVM.Verify.StepHandler
