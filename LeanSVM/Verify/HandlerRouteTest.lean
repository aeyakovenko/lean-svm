import LeanSVM.Verify.HandlerMeets

/-!
`Attempt.Routes` for an entry point that compares the first data byte by hand, without a dispatch table.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.HandlerRouteTest
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.CheckedDispatch

def first (_ : Ptr) : SolanaM Unit := SolanaM.fail 1
def second (_ : Ptr) : SolanaM Unit := pure ()

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == (3 : UInt8) then first input
  else if op == (7 : UInt8) then second input
  else SolanaM.fail 9

theorem routes_seven : Attempt.Routes dispatch 7 second := by
  intro c ms sg ix pid st bounds same nonEmpty byte
  obtain ⟨_, _, _, _, hP, hR, hL⟩ :=
    opcode_prefix_ok (byte ▸ Handler.opcodeInput_at bounds same nonEmpty)
  simp only [dispatch, bind_ok hP, bind_ok hR, bind_ok hL]
  rfl

end LeanSVM.Verify.HandlerRouteTest
