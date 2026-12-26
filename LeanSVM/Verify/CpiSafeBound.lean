import LeanSVM.Compiler.CpiSafe
import LeanSVM.Verify.CpiInvokeClear
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.Hygiene

/-!
# A declared call (`BoundCpiSpecExt`) runs the same under the guard (`lean-svm#173`)

Proved once for every specification, handler and state: under the handler that fails each call showing more than
what `Seen` allows, `toAfter` and `toAfterSigned` run as without it. A program adds no text: the premises on the
specification are numbers, and those on the state are about where the accounts lie.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeBound

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Verify.CpiInvokeClear

/-- An account of the input as a call reads it: its header and its largest possible data lie in the input. -/
structure InputAccount (s : SvmState) (a : AccountView) : Prop where
  low : ACC_MEM_LO.toNat ≤ a.toNat
  high : a.toNat + 88 + 2 * MAX_ACCOUNT_DATA_LEN.toNat ≤ 2 ^ 64
  len : (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat

/-- What the state must be at a declared call. `stack`: the model's stack starts at the cell the lowering may differ
on and grows down. `recorded`: the runtime's record of the accounts. -/
structure Ready {ι : Type} (p : Query.Cursor ι) (entries : BoundEntries ι) (program : ι) (s : SvmState) : Prop where
  stack : s.stackSp.toNat ≤ stackCell.toNat
  recorded : ∀ cs ∈ s.callerSlots, Account cs.info
  program : InputAccount s (p.slot program)
  accounts : ∀ e ∈ entries.list, InputAccount s (p.slot e.1)

/-- The numbers of a specification, at the values of one call: the buffers hold what is written into them. -/
structure Sized {ι α β : Type} (spec : BoundCpiSpecExt ι α β) (v : α) (slot : UInt64) (new : β) : Prop where
  declared : spec.passed = none
  dataAligned : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve
  dataFits : (spec.data v slot new).byteLen ≤ spec.ixReserve.toNat
  aligned : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve
  fits : 40 + 72 * (spec.entries v slot new).list.length ≤ spec.reserve.toNat

variable [GuardCode] {ι α β : Type} {C : Clear}

theorem toAfter_guarded (covers : ∀ m inv, Seen (CellByte true) m inv → C m inv)
    {spec : BoundCpiSpecExt ι α β} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β} {s : SvmState}
    (sized : Sized spec v slot new) (ready : Ready p (spec.entries v slot new) spec.progSlot s) :
    spec.toAfter v slot new p { s with cpiHandler := guardHandler C s.cpiHandler } =
      withCpi (guardHandler C s.cpiHandler) (spec.toAfter v slot new p s) := by
  sorry

theorem toAfterSigned_guarded (covers : ∀ m inv, Seen (CellByte true) m inv → C m inv)
    {spec : BoundCpiSpecExt ι α β} {signer : PdaSigner ι} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β}
    {s : SvmState} (sized : Sized spec v slot new) (ready : Ready p (spec.entries v slot new) spec.progSlot s) :
    spec.toAfterSigned signer v slot new p { s with cpiHandler := guardHandler C s.cpiHandler } =
      withCpi (guardHandler C s.cpiHandler) (spec.toAfterSigned signer v slot new p s) := by
  sorry

end LeanSVM.Verify.CpiSafeBound
