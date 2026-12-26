import LeanSVM.Compiler.CpiSafe
import LeanSVM.Verify.CpiSafeBound
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.Hygiene

/-!
# A whole entry of the SDK runs the same under the guard (`lean-svm#173`), statements

What a handler with calls owes the certificate is `RunsSameGuarded` of its entry. Here it follows from the handler's
declaration: between the start and the call the entry reads, takes stack for the clock, and writes account data, so at
the call the state is still as `Standing` says. A form of call is then proved once against `Standing`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeEntry

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerStackCell LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiSafeBound

/-- What an entry leaves true up to its call. `stack`: only the clock was taken. `recorded`: the runtime's record of
the accounts. `slots`: each parsed account is still as that record says. -/
structure Standing {n : Nat} (p : Query.Cursor (Fin n)) (s : SvmState) : Prop where
  stack : s.stackSp = STACK_MEM_HI - 40
  recorded : ∀ cs ∈ s.callerSlots, Account cs.info
  slots : ∀ i, InputAccount s (p.slot i)

/-- A step after the writes that runs the same under the guard, wherever the entry can reach it. -/
def GuardedAfter [GuardCode] (C : Clear) {n : Nat} (p : Query.Cursor (Fin n)) (step : SolanaM Unit) : Prop :=
  ∀ s : SvmState, Standing p s →
    step { s with cpiHandler := guardHandler C s.cpiHandler } = withCpi (guardHandler C s.cpiHandler) (step s)

/-- **The entry, for any form of call.** `safe` and `bounded` are the handler's own, as `TransactionHandler.ran`
takes them: its writes lie in its accounts' data, and its reads lie in the accounts. -/
theorem entry_runsSame (C : Input → Clear) {k n : Nat} {len : UInt64} {α β : Type}
    (h : UInt64 → Handler k (Fin n) len α β)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bounded : ∀ now, (h now).toUpdateN.Bounded)
    (after : ∀ (x : Input) [GuardCode] now a slot new p, GuardedAfter (C x) p ((h now).after a slot new p))
    (dupErr : UInt64) :
    RunsSameGuarded C (Handler.entry h getClockSlot dupErr) := by
  sorry

/-- What a handler with calls of a `BoundCpiSpecExt` declares: its step is that call, signed or not, or none. -/
def Declares {k n : Nat} {len : UInt64} {α β : Type} (h : Handler k (Fin n) len α β)
    (spec : BoundCpiSpecExt (Fin n) α β) : Prop :=
  ∀ a slot new p, h.after a slot new p = Pure.pure () ∨ h.after a slot new p = spec.toAfter a slot new p ∨
    ∃ signer : PdaSigner (Fin n), h.after a slot new p = spec.toAfterSigned signer a slot new p

/-- **Form 2, a whole entry.** Besides `safe` and `bounded`, all premises are the declaration and numbers of the
specification. -/
theorem bound_entry_runsSame (C : Input → Clear)
    (covers : ∀ x m inv, Seen (CellByte true) m inv → C x m inv)
    {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (spec : BoundCpiSpecExt (Fin n) α β) (declared : ∀ now, Declares (h now) spec)
    (sized : ∀ a slot new, Sized spec a slot new)
    (stack : STACK_MEM_LO.toNat + need spec + 40 ≤ STACK_MEM_HI.toNat)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bounded : ∀ now, (h now).toUpdateN.Bounded) (dupErr : UInt64) :
    RunsSameGuarded C (Handler.entry h getClockSlot dupErr) := by
  refine entry_runsSame C h safe bounded (fun x _ now a slot new p s standing => ?_) dupErr
  have ready : Ready p (spec.entries a slot new) spec.progSlot (need spec) s := by
    have cell : (STACK_MEM_HI - 40).toNat ≤ stackCell.toNat := by decide
    have top : (STACK_MEM_HI - 40).toNat + 40 = STACK_MEM_HI.toNat := by decide
    refine ⟨?_, ?_, standing.recorded, standing.slots _, fun e _ => standing.slots _⟩ <;>
      rw [standing.stack] <;> omega
  rcases declared now a slot new p with none | call | ⟨signer, call⟩
  · rw [none]
    rfl
  · rw [call]
    exact toAfter_guarded (covers x) (sized a slot new) ready
  · rw [call]
    exact toAfterSigned_guarded (covers x) (sized a slot new) ready

end LeanSVM.Verify.CpiSafeEntry
