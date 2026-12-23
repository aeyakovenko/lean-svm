import LeanSVM.Verify.CallOurs
import LeanSVM.Verify.DslPassedTest

/-!
`Attempt.calls_keep_ours`, and `Handler.ran_signed_ours` with accounts passed on: whatever program is called, the other
accounts of the calling program keep owner and data, and lose no lamports.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallOursTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPassedTest LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.TxForward LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler

def rows : OpcodeRows := [(1, exactly 4 (Handler.entry recordAndForward getClockSlot Err.invalidAccountData))]

/-- Unsigned, behind a dispatch table: every account of the program but the record. -/
theorem others_keep (d : Attempt (dispatchRows rows Err.invalidInstructionData) 1 4) (ok : d.ok)
    (other : d.inputs.key 3 ≠ d.pid) {q : Pubkey} (apart : q ≠ d.inputs.key 0)
    (own : (d.c.acctOrEmpty q).owner = d.pid) :
    d.committed.acctOrEmpty q = { d.c.acctOrEmpty q with lamports := (d.committed.acctOrEmpty q).lamports } ∧
      (d.c.acctOrEmpty q).lamports ≤ (d.committed.acctOrEmpty q).lamports := by
  obtain ⟨⟨-, -, -, v, new, read, computed⟩, -⟩ := d.met_calls recordAndForward (spec := forward)
    (when_ := fun a _ _ => a != 0) rfl (List.Mem.head _) (record_safe _) (record_bounded _) forward_sized
    (fun _ _ _ _ => rfl) ok
  exact (d.calls_keep_ours recordAndForward (spec := forward) (when_ := fun a _ _ => a != 0) rfl (List.Mem.head _)
    (record_safe _) (record_bounded _) forward_sized (fun _ _ _ _ => rfl) other ok read computed).others d
      (fun _ => apart) own

/-- The same call, to a program other than System and SPL Token: an account that was not the program's, and is after
the call, holds zeros. -/
theorem given_is_zero (d : Attempt (dispatchRows rows Err.invalidInstructionData) 1 4) (ok : d.ok)
    (other : d.inputs.key 3 ≠ d.pid) (system : d.inputs.key 3 ≠ systemProgId)
    (token : d.inputs.key 3 ≠ splTokenProgId) {q : Pubkey} (apart : q ≠ d.inputs.key 0)
    (notOurs : (d.c.acctOrEmpty q).owner ≠ d.pid) (ours : (d.committed.acctOrEmpty q).owner = d.pid)
    (inside : 0 < (d.committed.acctOrEmpty q).data.size) : (d.committed.acctOrEmpty q).data.get! 0 = 0 := by
  obtain ⟨⟨-, -, -, v, new, read, computed⟩, -⟩ := d.met_calls recordAndForward (spec := forward)
    (when_ := fun a _ _ => a != 0) rfl (List.Mem.head _) (record_safe _) (record_bounded _) forward_sized
    (fun _ _ _ _ => rfl) ok
  exact (d.calls_keep_ours recordAndForward (spec := forward) (when_ := fun a _ _ => a != 0) rfl (List.Mem.head _)
    (record_safe _) (record_bounded _) forward_sized (fun _ _ _ _ => rfl) other ok read computed).given d system token
      (fun _ => apart) notOurs ours inside (by decide)

/-- Signed, with further accounts passed on: after the write of the record nothing of the program is lost. -/
theorem signed_keeps {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling signedForward c ms sg ix pid c' calls) :
    ∃ count : 4 ≤ ms.length, let x := trailingInputs c ms sg ix pid (prefixIndex 4 count) 4
      x.key 3 ≠ pid → ∃ c₁ words, Wrote c c₁ pid [(x.key 0, words)] ∧ OursKept pid c₁ c' := by
  rw [signedForward_eq] at success
  obtain ⟨count, v, new, -, -, kept⟩ := Handler.ran_signed_ours (fun _ => record) (call := forward)
    (when_ := fun a _ _ => a != 0) (unsigned := fun _ _ _ => rfl) (fun _ => record_safe c.slot)
    (fun _ => record_bounded c.slot) forward_sized bounds success
  refine ⟨count, fun other => ?_⟩
  obtain ⟨c₁, wrote, rest⟩ := kept other
  exact ⟨c₁, _, wrote, rest.1⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallOursTest."

end LeanSVM.Verify.CallOursTest
