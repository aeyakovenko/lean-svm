import LeanSVM.Verify.CalleeEntry

namespace LeanSVM.Verify.CpiCallerTransport

/-- A nested call reads the same instruction bytes as its caller, including variable-length payloads. -/
theorem marshal_packet {pid mem inv inner linked ret s}
    (run : marshalCpiCalleeStateWith pid mem inv inner linked ret = some s)
    {n : Nat} (fit : n ≤ inv.dataLen.toNat) :
    memReadBytes s.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8) n =
      memReadBytes mem inv.dataPtr n := by
  generalize hx : afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 = x
  have get (j : Nat) (hj : j < n) :
      s.mem (x + UInt64.ofNat j) = mem (inv.dataPtr + UInt64.ofNat j) :=
    hx ▸ marshalCpiCalleeState_ix_byte run (Nat.lt_of_lt_of_le hj fit)
  suffices ∀ i k : Nat, i + k ≤ n →
      memReadBytes s.mem (x + UInt64.ofNat i) k = memReadBytes mem (inv.dataPtr + UInt64.ofNat i) k by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using this 0 n (by omega)
  intro i k
  induction k generalizing i with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro h
    rw [memReadBytes, memReadBytes, get i (by omega)]
    simpa only [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_assoc] using
      congrArg (List.cons (mem (inv.dataPtr + UInt64.ofNat i))) (ih (i + 1) (by omega))

end LeanSVM.Verify.CpiCallerTransport
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport."
