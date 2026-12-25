import LeanSVM.Compiler.SyscallSemantics
import LeanSVM.Verify.Hygiene

/-!
# No syscall reads the host's stack pointer (`lean-svm#173`)

`SvmState.stackSp` is the source model's allocation cursor. The raw machine and the syscalls only carry it, so two
runs that differ in it alone stay so.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.StackHostFree

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs

/-- A syscall result with another stack pointer in its state. -/
def withSp {α : Type} (sp : UInt64) : SvmStep α → SvmStep α
  | .ok a s => .ok a { s with stackSp := sp }
  | .err c s => .err c { s with stackSp := sp }

variable (s : SvmState) (h : UInt64)

theorem log (m : String) : sysLog m { s with stackSp := h } = withSp h (sysLog m s) := rfl

theorem log64 (a b c d e : UInt64) :
    sysLog64 a b c d e { s with stackSp := h } = withSp h (sysLog64 a b c d e s) := rfl

theorem logUnits : sysLogComputeUnits { s with stackSp := h } = withSp h (sysLogComputeUnits s) := rfl

theorem nullSlice (p : UInt64) (n : Nat) :
    SvmState.hasNullSlice { s with stackSp := h } p n = s.hasNullSlice p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.hasNullSlice, ih]
    rfl

theorem sliceVec (p : UInt64) (n : Nat) :
    SvmState.readSliceVec { s with stackSp := h } p n = s.readSliceVec p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.readSliceVec, ih, SvmState.readBytes_eq_memReadBytes]
    rfl

theorem writeBytes (p : UInt64) (bytes : List UInt8) :
    SvmState.writeBytes { s with stackSp := h } p bytes = { s.writeBytes p bytes with stackSp := h } := by
  induction bytes generalizing p s with
  | nil => rfl
  | cons b bs ih => exact ih (s.writeU8 p b) (p + 1)

theorem sha256 (a b c : UInt64) : sysSha256 a b c { s with stackSp := h } = withSp h (sysSha256 a b c s) := by
  unfold sysSha256
  simp only [nullSlice, sliceVec, writeBytes]
  split
  all_goals rfl

theorem setReturn (a b : UInt64) :
    sysSetReturnData a b { s with stackSp := h } = withSp h (sysSetReturnData a b s) := by
  have bytes : SvmState.readBytes { s with stackSp := h } a b.toNat = s.readBytes a b.toNat := by
    simp only [SvmState.readBytes_eq_memReadBytes]
  unfold sysSetReturnData
  simp only [bytes]
  split
  all_goals rfl

end LeanSVM.Compiler.StackHostFree

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.StackHostFree."
