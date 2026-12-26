import LeanSVM.Runtime

/-! A program account reaches a callee as the runtime holds it: neither an `AccountInfo` for it nor what the caller
wrote over its own input changes what the callee reads (lean-svm#267). -/

namespace LeanSVM.Verify.CpiShownTest

private def key : List UInt8 := List.replicate 32 7

/-- The record of one program account, serialized with its owner at 1040 and one byte of data. -/
private def record : CpiCallerSlot :=
  { info := { infoPtr := 2000, keyPtr := 1008, lamportsPtr := 1072, dataLen := 1, dataPtr := 1088,
              ownerPtr := 1040, isSigner := false, isWritable := false }
    isExecutable := true
    key := key }

/-- The memory of a call that names the account read-only: the instruction at 100, its one meta at 200, the key at
1008, and `owner`, the first byte of the owner, at 1040. -/
private def memory (owner : UInt8) : UInt64 → UInt8 := fun a =>
  if 100 ≤ a && a < 108 then if a == 100 then 0xf0 else if a == 101 then 3 else 0
  else if a == 108 then 200
  else if a == 116 then 1
  else if a == 200 then 0xf0 else if a == 201 then 3
  else if 1008 ≤ a && a < 1040 then 7
  else if a == 1040 then owner
  else 0

/-- A callee that accepts the call only if it reads 1 as the first byte of the account's owner. -/
private def callee (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  match resolveDefaultCpiInfos mem inv with
  | some [info] => (if mem info.ownerPtr == 1 then 0 else 7, mem)
  | _ => (9, mem)

/-- The state after the caller wrote 2 over the owner byte it was serialized with, which was 1. -/
private def state (shown : List (UInt64 × ByteArray)) : SvmState :=
  { mem := memory 2
    stackSp := 0x20003FFF8
    cpiHandler := callee
    callerSlots := [record]
    executableShown := shown }

private def answer (shown : List (UInt64 × ByteArray)) : UInt64 :=
  match sysInvokeSignedC 100 0 0 0 0 (state shown) with
  | .ok _ _ => 0
  | .err code _ => code

-- The callee reads what was serialized.
#guard answer (cpiExecutableShown (memory 1) [record]) = 0
-- Without the record it would read what the caller wrote.
#guard answer [] = 7
-- An info for the account is ignored.
#guard (resolveCpiMetaInfos (memory 1) [{ record.info with ownerPtr := 5000, keyPtr := 1008 }]
    [{ pubkeyPtr := 1008, isWritable := false, isSigner := false }] [record]).map (·.map (·.ownerPtr))
  = some [1040]

end LeanSVM.Verify.CpiShownTest
