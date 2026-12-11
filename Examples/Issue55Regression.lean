/-
Examples.Issue55Regression

Build-time regression suite for lean-svm#55. The CPI privilege guard must
check each `SolAccountMeta` against the caller privileges recorded for that
account slot, never against the caller-mutable `SolAccountInfo` flag bytes
48 and 49 that Agave ignores.

Covered here, all by kernel-checked `rfl` over concrete `sysInvokeSignedC`
SystemProgram transfer states:

1. Info flags zeroed (`isSigner = 0` / `isWritable = 0` in the
   `SolAccountInfo` bytes) while the caller really holds signer and writable
   privileges (serialized header bytes `acc+1` / `acc+2`, or the ghost
   `callerSlotPrivileges` table) still succeeds and moves lamports.
2. Info flags forged (`isSigner = 1` / `isWritable = 1`) while the caller
   does NOT hold those privileges still fails with `rc = 1`.
3. Overwriting the serialized input header bytes `acc+1` / `acc+2` cannot
   escalate privileges once `callerSlotPrivileges` is populated, because the
   ghost table keyed by `lamportsPtr` wins over the mutable header bytes.
-/
import LeanSVM

open LeanSVM

namespace Examples.Issue55Regression

/-- Little-endian byte `off` of a concrete `UInt64` word. -/
private def leB (v : UInt64) (off : UInt64) : UInt8 :=
  (v >>> (off * 8)).toUInt8

/-- Byte `off` of a 16-byte `SolAccountMeta` for `keyPtr` with writable byte
    `w` and signer byte `s`. -/
private def metaB (keyPtr : UInt64) (w s : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then leB keyPtr off
  else if off == 8 then w
  else if off == 9 then s
  else 0

/-- Byte `off` of a 56-byte `SolAccountInfo` for account slot `acc` whose
    caller-mutable flag bytes 48 and 49 are `sig` and `w`. -/
private def infoB (acc len : UInt64) (sig w : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then leB (acc + 8) off
  else if off < 16 then leB (acc + 72) (off - 8)
  else if off < 24 then leB len (off - 16)
  else if off < 32 then leB (acc + 88) (off - 24)
  else if off < 40 then leB (acc + 40) (off - 32)
  else if off == 48 then sig
  else if off == 49 then w
  else 0

/-- Concrete memory image for a two-account SystemProgram transfer CPI.
    Instruction at `0x200000040`, metas at `0x2000000C0`, data at
    `0x200000080`, infos at `0x200000100`. Payer slot at `0x400000100` with
    5000 lamports, payee slot at `0x400000300` with 100 lamports, both owned
    by the System Program and with empty data. The parameters are, in order,
    the serialized header bytes `acc+1` / `acc+2` of payer and payee, the
    `SolAccountInfo` flag bytes 48 / 49 of payer and payee, and the meta
    writable / signer bytes of payer and payee. -/
private def mkMem (hs0 hw0 hs1 hw1 is0 iw0 is1 iw1 mw0 ms0 mw1 ms1 : UInt8) :
    UInt64 → UInt8 := fun a =>
  let page := a >>> 8
  let off := a &&& 0xFF
  if page == 0x2000000 then
    if off >= 64 && off < 72 then leB 0x200000000 (off - 64)
    else if off >= 72 && off < 80 then leB 0x2000000C0 (off - 72)
    else if off >= 80 && off < 88 then leB 2 (off - 80)
    else if off >= 88 && off < 96 then leB 0x200000080 (off - 88)
    else if off >= 96 && off < 104 then leB 12 (off - 96)
    else if off >= 128 && off < 132 then leB 2 (off - 128)
    else if off >= 132 && off < 140 then leB 1000 (off - 132)
    else if off >= 192 && off < 208 then metaB 0x400000108 mw0 ms0 (off - 192)
    else if off >= 208 && off < 224 then metaB 0x400000308 mw1 ms1 (off - 208)
    else 0
  else if page == 0x2000001 then
    if off < 56 then infoB 0x400000100 0 is0 iw0 off
    else if off < 112 then infoB 0x400000300 0 is1 iw1 (off - 56)
    else 0
  else if page == 0x4000001 then
    if off == 1 then hs0
    else if off == 2 then hw0
    else if off >= 8 && off < 16 then leB 1 (off - 8)
    else if off >= 72 && off < 80 then leB 5000 (off - 72)
    else 0
  else if page == 0x4000003 then
    if off == 1 then hs1
    else if off == 2 then hw1
    else if off >= 8 && off < 16 then leB 2 (off - 8)
    else if off >= 72 && off < 80 then leB 100 (off - 72)
    else 0
  else 0

/-- Concrete CPI state with the given memory image and ghost caller slot
    privilege table. -/
private def mkState (hs0 hw0 hs1 hw1 is0 iw0 is1 iw1 mw0 ms0 mw1 ms1 : UInt8)
    (priv : UInt64 → Option (Bool × Bool)) : SvmState :=
  { SvmState.empty with
    mem := mkMem hs0 hw0 hs1 hw1 is0 iw0 is1 iw1 mw0 ms0 mw1 ms1
    callerSlotPrivileges := priv }

/-- Ghost privileges matching a signer writable payer and a writable payee,
    keyed by slot `lamportsPtr` exactly as `serializeTx` installs them. -/
private def ghostGood : UInt64 → Option (Bool × Bool) := fun p =>
  if p == 0x400000148 then some (true, true)
  else if p == 0x400000348 then some (false, true)
  else none

/-- Ghost privileges for a caller holding no signer and no writable rights
    on either slot, keyed by slot `lamportsPtr`. -/
private def ghostPoor : UInt64 → Option (Bool × Bool) := fun p =>
  if p == 0x400000148 then some (false, false)
  else if p == 0x400000348 then some (false, false)
  else none

/-- Payer `SolAccountInfo` with both flag bytes forged on. -/
private def payerInfoForged : CpiAccountInfo :=
  { infoPtr := 0x200000100
    keyPtr := 0x400000108
    lamportsPtr := 0x400000148
    dataLen := 0
    dataPtr := 0x400000158
    ownerPtr := 0x400000128
    isSigner := true
    isWritable := true }

/-- Payer `SolAccountInfo` with both flag bytes zeroed. -/
private def payerInfoZeroed : CpiAccountInfo :=
  { payerInfoForged with isSigner := false, isWritable := false }

/-- Successful transfer outcome: `rc = 0`, payer 4000, payee 1100. -/
private def moved1000 (r : SvmStep UInt64) : Bool :=
  match r with
  | .ok 0 s' => s'.readU64 (0x400000100 + 72) == 4000 &&
      s'.readU64 (0x400000300 + 72) == 1100
  | _ => false

/-- Rejected CPI outcome: `rc = 1`. -/
private def rejected (r : SvmStep UInt64) : Bool :=
  match r with
  | .err 1 _ => true
  | _ => false

/-! ### Requirement 1: zeroed info flags still succeed with real privileges -/

/-- Tag 1 of the issue: payer info `isSigner = 0`, real header privileges. -/
theorem tag1_infoSignerZero_succeeds :
    moved1000 (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 1 0 1 0 1 0 1 1 1 1 0 (fun _ => none))) = true := rfl

/-- Tag 2 of the issue: payee info `isWritable = 0`, real header privileges. -/
theorem tag2_infoWritableZero_succeeds :
    moved1000 (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 1 0 1 1 1 0 0 1 1 1 0 (fun _ => none))) = true := rfl

/-- Every info flag byte zeroed, real header privileges still succeed. -/
theorem allInfoFlagsZero_succeeds :
    moved1000 (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 1 0 1 0 0 0 0 1 1 1 0 (fun _ => none))) = true := rfl

/-- Zeroed info flags and zeroed header bytes still succeed when the ghost
    `callerSlotPrivileges` table holds the real privileges. -/
theorem ghostPrivilegesZeroedInfo_succeeds :
    moved1000 (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 0 0 0 0 0 0 0 0 1 1 1 0 ghostGood)) = true := rfl

/-- Header fallback reads `acc+1` / `acc+2`, never info bytes 48 / 49. -/
theorem callerPriv_headerFallback_ignoresInfoFlags :
    cpiCallerPrivileges (fun _ => none)
      (mkMem 1 1 0 1 0 0 0 0 1 1 1 0) payerInfoZeroed = (true, true) := rfl

/-- The decoded privilege guard accepts zeroed info flags with real headers. -/
theorem privValid_zeroedInfo_realHeaders :
    cpiPrivilegesValid (mkMem 1 1 0 1 0 0 0 0 1 1 1 0)
      (decodeCpiInvocation (mkMem 1 1 0 1 0 0 0 0 1 1 1 0)
        0x200000040 0x200000100 2 0 0 [] 0 (fun _ => none)) = true := rfl

/-! ### Requirement 2: forged info flags still fail without real privileges -/

/-- Tag 3 of the issue: payee meta asks for a signer, info flags forged on,
    caller holds neither signer right, so the CPI is rejected. -/
theorem tag3_forgedInfoSigner_rejected :
    rejected (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 0 1 0 1 1 1 1 1 1 1 1 1 (fun _ => none))) = true := rfl

/-- Forged info flags cannot manufacture writable rights the caller lacks. -/
theorem forgedInfoWritable_rejected :
    rejected (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 0 0 1 1 1 1 1 1 1 1 0 (fun _ => none))) = true := rfl

/-- Forged info flags on every account cannot manufacture any rights. -/
theorem forgedInfoAll_rejected :
    rejected (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 0 0 0 0 1 1 1 1 1 1 1 1 (fun _ => none))) = true := rfl

/-- Header fallback with forged info flags and no real rights is `(false, false)`. -/
theorem callerPriv_headerFallback_forgedInfo :
    cpiCallerPrivileges (fun _ => none)
      (mkMem 0 0 0 0 1 1 1 1 1 1 1 1) payerInfoForged = (false, false) := rfl

/-- The decoded privilege guard rejects forged info flags with no real rights. -/
theorem privValid_forgedInfo_noRights :
    cpiPrivilegesValid (mkMem 0 0 0 0 1 1 1 1 1 1 1 1)
      (decodeCpiInvocation (mkMem 0 0 0 0 1 1 1 1 1 1 1 1)
        0x200000040 0x200000100 2 0 0 [] 0 (fun _ => none)) = false := rfl

/-! ### Requirement 3: forged header bytes cannot escalate past the ghost table -/

/-- With `callerSlotPrivileges` populated, forged header bytes `acc+1` /
    `acc+2` and forged info flags still cannot escalate any privilege. -/
theorem ghostPoor_forgedHeaders_rejected :
    rejected (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 1 1 1 1 1 1 1 1 1 1 1 ghostPoor)) = true := rfl

/-- With `callerSlotPrivileges` populated, a signer-only escalation attempt
    over forged header bytes is still rejected. -/
theorem ghostPoor_forgedHeadersSigner_rejected :
    rejected (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 1 1 1 1 1 1 1 1 1 1 0 ghostPoor)) = true := rfl

/-- The ghost table wins over an all-ones memory image. -/
theorem callerPriv_ghostWinsOverForgedHeader :
    cpiCallerPrivileges ghostPoor (fun _ => 1) payerInfoForged =
      (false, false) := rfl

/-- The ghost table wins over an all-zero memory image too. -/
theorem callerPriv_ghostWinsOverZeroHeader :
    cpiCallerPrivileges ghostPoor (fun _ => 0) payerInfoForged =
      (false, false) := rfl

/-- The decoded privilege guard rejects forged headers under a poor ghost table. -/
theorem privValid_ghostPoor_forgedHeaders :
    cpiPrivilegesValid (mkMem 1 1 1 1 1 1 1 1 1 1 1 1)
      (decodeCpiInvocation (mkMem 1 1 1 1 1 1 1 1 1 1 1 1)
        0x200000040 0x200000100 2 0 0 [] 0 ghostPoor) = false := rfl

/-- The decoded privilege guard accepts zeroed headers under a good ghost table. -/
theorem privValid_ghostGood_zeroedHeaders :
    cpiPrivilegesValid (mkMem 0 0 0 0 0 0 0 0 1 1 1 0)
      (decodeCpiInvocation (mkMem 0 0 0 0 0 0 0 0 1 1 1 0)
        0x200000040 0x200000100 2 0 0 [] 0 ghostGood) = true := rfl

/-- Bundle of every regression check above. -/
theorem issue55_regressions :
    moved1000 (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 1 0 1 0 1 0 1 1 1 1 0 (fun _ => none))) = true ∧
    moved1000 (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 1 0 1 1 1 0 0 1 1 1 0 (fun _ => none))) = true ∧
    moved1000 (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 1 0 1 0 0 0 0 1 1 1 0 (fun _ => none))) = true ∧
    moved1000 (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 0 0 0 0 0 0 0 0 1 1 1 0 ghostGood)) = true ∧
    rejected (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 0 1 0 1 1 1 1 1 1 1 1 1 (fun _ => none))) = true ∧
    rejected (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 0 0 1 1 1 1 1 1 1 1 0 (fun _ => none))) = true ∧
    rejected (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 0 0 0 0 1 1 1 1 1 1 1 1 (fun _ => none))) = true ∧
    rejected (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 1 1 1 1 1 1 1 1 1 1 1 ghostPoor)) = true ∧
    rejected (sysInvokeSignedC 0x200000040 0x200000100 2 0 0
      (mkState 1 1 1 1 1 1 1 1 1 1 1 0 ghostPoor)) = true ∧
    cpiCallerPrivileges ghostPoor (fun _ => 1) payerInfoForged =
      (false, false) ∧
    cpiCallerPrivileges (fun _ => none)
      (mkMem 1 1 0 1 0 0 0 0 1 1 1 0) payerInfoZeroed = (true, true) :=
  ⟨tag1_infoSignerZero_succeeds, tag2_infoWritableZero_succeeds,
   allInfoFlagsZero_succeeds, ghostPrivilegesZeroedInfo_succeeds,
   tag3_forgedInfoSigner_rejected, forgedInfoWritable_rejected,
   forgedInfoAll_rejected, ghostPoor_forgedHeaders_rejected,
   ghostPoor_forgedHeadersSigner_rejected,
   callerPriv_ghostWinsOverForgedHeader,
   callerPriv_headerFallback_ignoresInfoFlags⟩

end Examples.Issue55Regression
