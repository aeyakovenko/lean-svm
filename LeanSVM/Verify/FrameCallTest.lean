import LeanSVM.Verify.FrameCall

/-! The call as a program writes it, with `svm_invoke_signed`, is a `frameCall`. -/
set_option autoImplicit false

namespace LeanSVM.Verify.FrameCall.Test
open LeanSVM LeanSVM.Verify

def callQuoter (prog answers : AccountView) (data len : UInt64) : SolanaM Unit :=
  svm_invoke_signed prog { ptr := data, len := len }
    metas [(answers, 1, 0)]
    infos [answers]
    seeds 0 0

example (p : Query.Cursor (Fin 5)) (data len : UInt64) :
    callQuoter (p.slot 2) (p.slot 3) data len = frameCall 112 2 [(3, true)] p data len := rfl

end LeanSVM.Verify.FrameCall.Test
