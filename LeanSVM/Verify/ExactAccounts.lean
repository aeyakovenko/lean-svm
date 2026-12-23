import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.ConstructiveChainAuto

/-!
What `CheckedDispatch.exactly` does on a serialized instruction. It holds for any entry, so for every kind of handler:
take the entry out with `exactly_ok`, then use the theorem of the handler on it, such as `holds_of_entry`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CheckedDispatch
open LeanSVM LeanSVM.Verify

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
  {entry : Ptr → SolanaM Unit} {tooMany : UInt64} {st : SvmState}

/-- What `exactly` does on a serialized instruction, for any entry, so for every kind of handler. -/
theorem exactly_run (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (fits : n < 2 ^ 64 := by decide) :
    exactly n entry tooMany ACC_MEM_LO st =
      if ms.length < n then .err Err.notEnoughAccountKeys st
      else if n < ms.length then .err tooMany st
      else entry ACC_MEM_LO st := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  have small : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt bounds.1 (by decide)
  have num : st.readU64 ACC_MEM_LO = UInt64.ofNat ms.length := by rw [valid.numAccsEq, txAccSpecs_length]
  have ge : (UInt64.ofNat ms.length ≥ UInt64.ofNat n) ↔ ¬ ms.length < n := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' fits, UInt64.toNat_ofNat_of_lt' small]
    omega
  have le : (UInt64.ofNat ms.length ≤ UInt64.ofNat n) ↔ ¬ n < ms.length := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' fits, UInt64.toNat_ofNat_of_lt' small]
    omega
  unfold exactly Input.numAccounts rawLoadU64
  simp only [Bind.bind, SolanaM.bind, num, SolanaM.require, ge, le, decide_not, Bool.not_eq_true',
    decide_eq_false_iff_not]
  by_cases few : ms.length < n
  · simp [few, SolanaM.fail]
  by_cases many : n < ms.length
  · simp [few, many, SolanaM.fail, SolanaM.pure]
  · simp [few, many, SolanaM.pure]

/-- An instruction that succeeds passed exactly `n` accounts, and `entry` succeeded on it with the same result. -/
theorem exactly_ok (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    {post : SvmState} (run : exactly n entry tooMany ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ms.length = n ∧ entry ACC_MEM_LO st = .ok () post := by
  rw [exactly_run bounds same fits] at run
  split at run
  · cases run
  split at run
  · cases run
  exact ⟨by omega, run⟩

end LeanSVM.Verify.CheckedDispatch
