import LeanSVM.Compiler.SpillReachability
import LeanSVM.Compiler.LowerStackCell

/-! The bytes a program that calls another program must not show it: one region, the same for every program. -/

namespace LeanSVM.Compiler

open LeanSVM LeanSVM.Verify LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.SpillReachability
open LeanSVM.Compiler.ExecutionContract

/-- The nested calls of which the region holds the stack frames. -/
def callDepthCpi : Nat := 32

/-- The stack frames of up to `callDepthCpi` (32) nested calls, and the count of allocated bytes. A program that
calls another and whose frames go deeper is refused by `certify`. -/
def cpiPriv (a : Ptr) : Prop :=
  (STACK_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < AllocBound.frameTop callDepthCpi) ∨ CellByte true a

instance : DecidablePred cpiPriv := fun a => by unfold cpiPriv; infer_instance

theorem cpiPriv_below_acc (a : Ptr) (h : cpiPriv a) : a.toNat < ACC_MEM_LO.toNat := by
  have top : AllocBound.frameTop callDepthCpi ≤ ACC_MEM_LO.toNat := by decide
  have cell : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  rcases h with h | h
  · omega
  · have := h.2.2
    omega

/-- The spill slots of the compiled frames are in the region. -/
theorem cpiPriv_of_frameSpill {p fcert ec hs a} (maxF : fcert.maxFrameBytes ≤ 4096)
    (certs : RuntimeFrameSafety.checkCertFrames fcert ec hs = true) (depth : fcert.maxDepth ≤ callDepthCpi)
    (spill : frameSpillPrivate p fcert ec hs sbpfInitStackSp a) : cpiPriv a := by
  have start : sbpfInitStackSp.toNat = 0x200001000 := by decide
  have low : STACK_MEM_LO.toNat = 0x200000000 := by decide
  have high : STACK_MEM_HI.toNat = 0x20003FFF8 := by decide
  have deep : fcert.maxDepth ≤ 32 := depth
  have bounds := frameSpillPrivate_bounds maxF certs (by omega) (by omega) spill
  have top : AllocBound.frameTop callDepthCpi = 0x200000000 + 4096 * (32 + 1) := rfl
  exact .inl ⟨bounds.1, by omega⟩

end LeanSVM.Compiler
