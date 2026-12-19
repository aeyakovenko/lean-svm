import LeanSVM.Input

/-!
Minimal dispatch prelude: `OpcodeInput` and `bind_ok` without compiler or certificate imports.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.CheckedDispatch
open LeanSVM LeanSVM.Input

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

end LeanSVM.Verify.CheckedDispatch
