import LeanSVM.SBPF.V3Machine
import LeanSVM.Verify.World

/-!
Two explicit rent snapshots. Pass the same sBPF program two different host states,
then check the minimum funding for a new account using the values the program read.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.RentSnapshotTest

open LeanSVM LeanSVM.Verify LeanSVM.SBPF LeanSVM.SBPF.V3Machine
open LeanSVM.SBPF.RequisiteVerifier

private def historical : RentSysvar :=
  { lamportsPerByteYear := 3480, exemptionThresholdBits := 0x4000000000000000, burnPercent := 50 }

/-- Solana mainnet-beta, finalized slots 484748582 and 484748583 on 2026-12-22. -/
private def snapshot : RentSysvar :=
  { lamportsPerByteYear := 2575, exemptionThresholdBits := 0x3ff0000000000000, burnPercent := 50 }

/-- Read all 24 bytes into registers. The last word includes seven bytes of zero padding. -/
private def probe (rent : RentSysvar) : Option RentSysvar := do
  let .ok text := assemble #[.callSyscall "sol_get_rent_sysvar",
    .ldx .b8 .r2 .r1 0, .ldx .b8 .r3 .r1 8, .ldx .b8 .r4 .r1 16, .exit] | none
  let .ok () := verifyProgram text.bytes | none
  let buf : UInt64 := 0x200000000
  let chain : Chain := { accts := fun _ => none, rent := rent }
  let state := serializeTx chain [] [] ByteArray.empty Pubkey.zero
  let start : V3MachineState :=
    { pc := 0, cuRemaining := 1000, status := .running, frames := [], host := state.toMeta
      regs := fun r => if r == .r1 then buf else if r == .r10 then buf + 4096 else 0
      mem := fun _ => 0xaa, regions := [⟨buf, 4096, true⟩], rodataBase := 0, textBase := 0 }
  let done := v3MachineRun text.bytes 5 start
  guard (done.status == .halted && done.regs .r0 == 0 && decide (done.regs .r4 ≤ 255))
  return {
    lamportsPerByteYear := done.regs .r2
    exemptionThresholdBits := done.regs .r3
    burnPercent := (done.regs .r4).toUInt8 }

theorem historical_vm : probe historical = some historical := by decide +kernel
theorem snapshot_vm : probe snapshot = some snapshot := by decide +kernel

private def fundedAt (rent : RentSysvar) (size minimum : Nat) : Bool :=
  let pre : ChainAcct :=
    { key := ⟨1, 0, 0, 0⟩, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty }
  let post := { pre with data := ByteArray.mk (Array.replicate size 0), lamports := UInt64.ofNat minimum }
  rentExemptMinBalance rent size == minimum &&
    rentStateTransitionValid rent pre post &&
    !rentStateTransitionValid rent pre { post with lamports := post.lamports - 1 }

/-- Expected balances from the historical fixture and mainnet RPC, respectively. -/
theorem historical_funding :
    (probe historical).any (fun r => fundedAt r 0 890880 && fundedAt r 165 2039280) = true := by
  rw [historical_vm]
  decide +kernel

theorem snapshot_funding :
    (probe snapshot).any (fun r => fundedAt r 0 329600 && fundedAt r 82 540750 &&
      fundedAt r 165 754475 && fundedAt r 1024 2966400) = true := by
  rw [snapshot_vm]
  decide +kernel

end LeanSVM.Svm.RentSnapshotTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.RentSnapshotTest."
