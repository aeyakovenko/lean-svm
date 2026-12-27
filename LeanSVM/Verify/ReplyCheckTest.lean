import LeanSVM.Verify.ReplyCheck

set_option autoImplicit false
namespace LeanSVM.Verify.ReplyCheckTest
open LeanSVM

-- Read the return slot twice into the same destinations. Only the contents
-- of the slot change between reads. No particular callee is assumed.
private def first : SvmState :=
  let before := (SvmState.empty.writeU8 200 9).writeBytes 240 [1, 2]
  { before with returnData := [1, 2], returnDataProgramId := 9 :: List.replicate 31 0 }

private def after (bs : List UInt8) (producer : UInt8) : SvmState :=
  match sysGetReturnData 100 2 128 first with
  | .ok _ old => { old with returnData := bs, returnDataProgramId := producer :: List.replicate 31 0 }
  | .err _ _ => SvmState.empty

-- A short second reply can leave the preceding reply's last byte in place.
private def check (s : SvmState) (n : Ptr) : Bool :=
  match sysGetReturnData 100 n 128 s with
  | .err _ _ => false
  | .ok got t =>
    got == n && (match pubkeyEq 128 200 t with
    | .ok true _ =>
      match sysMemcmp 100 240 n 256 t with
      | .ok _ u => u.readU32 256 == 0
      | .err _ _ => false
    | _ => false)

example : (match sysGetReturnData 100 2 128 (after [1] 9) with
  | .ok n t => (n, t.readBytes 100 2)
  | .err _ _ => (0, [])) = (1, [1, 2]) := by decide +kernel

example : check (after [1, 2] 9) 2 = true := by decide +kernel
example : check (after [1, 2] 8) 2 = false := by decide +kernel
example : check (after [1, 3] 9) 2 = false := by decide +kernel
example : check (after [1] 9) 2 = false := by decide +kernel
example : check (after [1, 2, 3] 9) 2 = false := by decide +kernel
example : check (after [] 9) 2 = false := by decide +kernel

end LeanSVM.Verify.ReplyCheckTest
