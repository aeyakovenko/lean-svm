/- LeanSVM.Compiler.LowerReachBoundary (`lean-svm#76`): the load-node list of the source-simulation
   tactics, the account-memory range predicate and the byte-visibility lemmas of the syscall witnesses. -/
import LeanSVM.Compiler.LowerProgramReplay
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerReachEndToEnd
open LeanSVM Compiler

/-- Permitted account-memory load/SHA nodes, extra syscall symbols, and live `rawStackAlloc` load/SHA nodes. -/
structure BoundaryLoadCert where
  allowedLoadNodes : List Nat
  allowedShaNodes : List Nat
  extraSyscallSyms : List String := []
  allowedStackLoadNodes : List Nat := []
  allowedStackShaNodes : List Nat := []
  deriving DecidableEq, Repr
/-- Half-open byte span `[p, p + n)` lying strictly in observable account/input memory without wrap. -/
def BytesInAccountMem (p : Ptr) (n : Nat) : Prop := ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + n ≤ 2 ^ 64
theorem addr_add_toNat_bound {p : Ptr} {i n : Nat} (hNW : p.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    (p + UInt64.ofNat i).toNat = p.toNat + i := by
  have hiMod : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  change (p.toNat + i % 2 ^ 64) % 2 ^ 64 = p.toNat + i
  rw [hiMod]
  exact Nat.mod_eq_of_lt (by omega)
theorem bytesVisible_of_bounds {R : Ptr → Prop} :
    ∀ {n : Nat} {p : Ptr}, p.toNat + n ≤ 2 ^ 64 →
      (∀ i < n, ¬ R (p + UInt64.ofNat i)) → LowerSyscallFraming.BytesVisible R p n
  | 0, _, _, _ => trivial
  | 1, p, _, hVis => ⟨by simpa using hVis 0 (by decide), trivial⟩
  | n + 2, p, hHi, hVis => by
    have h1 : (p + 1).toNat = p.toNat + 1 := addr_add_toNat_bound (i := 1) hHi (by omega)
    refine ⟨by simpa using hVis 0 (by omega), bytesVisible_of_bounds (n := n + 1) (p := p + 1)
      (by omega) fun i hi => ?_⟩
    have hAdd : (p + 1) + UInt64.ofNat i = p + UInt64.ofNat (i + 1) := by
      rw [UInt64.add_assoc]
      exact congrArg (p + ·) (UInt64.toNat_inj.mp (by
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
        have h1M : (1 : UInt64).toNat = 1 := rfl
        rw [h1M, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega))
    rw [hAdd]
    exact hVis (i + 1) (by omega)
theorem wordVisible_of_bounds {R : Ptr → Prop} {p : Ptr}
    (hHi : p.toNat + 8 ≤ 2 ^ 64) (hVis : ∀ i < 8, ¬ R (p + UInt64.ofNat i)) :
    LowerSyscallFraming.WordVisible R p := by
  have h1 : (p + 1).toNat = p.toNat + 1 := addr_add_toNat_bound (i := 1) hHi (by decide)
  have h2 : (p + 2).toNat = p.toNat + 2 := addr_add_toNat_bound (i := 2) hHi (by decide)
  have h3 : (p + 3).toNat = p.toNat + 3 := addr_add_toNat_bound (i := 3) hHi (by decide)
  have h4 : (p + 4).toNat = p.toNat + 4 := addr_add_toNat_bound (i := 4) hHi (by decide)
  have h5 : ((p + 4) + 1).toNat = p.toNat + 5 := by
    rw [show ((p + 4) + 1 : Ptr) = (p + 4) + UInt64.ofNat 1 from rfl,
      addr_add_toNat_bound (n := 4) (by omega) (by decide), h4]
  have h6 : ((p + 4) + 2).toNat = p.toNat + 6 := by
    rw [show ((p + 4) + 2 : Ptr) = (p + 4) + UInt64.ofNat 2 from rfl,
      addr_add_toNat_bound (n := 4) (by omega) (by decide), h4]
  have h7 : ((p + 4) + 3).toNat = p.toNat + 7 := by
    rw [show ((p + 4) + 3 : Ptr) = (p + 4) + UInt64.ofNat 3 from rfl,
      addr_add_toNat_bound (n := 4) (by omega) (by decide), h4]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by simpa using hVis 0 (by decide)
  · exact by simpa using hVis 1 (by decide)
  · exact by simpa using hVis 2 (by decide)
  · exact by simpa using hVis 3 (by decide)
  · exact by simpa using hVis 4 (by decide)
  · rw [show ((p + 4) + 1 : Ptr) = p + UInt64.ofNat 5 from by
      apply UInt64.toNat_inj.mp
      rw [h5, addr_add_toNat_bound hHi (by decide)]]
    exact hVis 5 (by decide)
  · rw [show ((p + 4) + 2 : Ptr) = p + UInt64.ofNat 6 from by
      apply UInt64.toNat_inj.mp
      rw [h6, addr_add_toNat_bound hHi (by decide)]]
    exact hVis 6 (by decide)
  · rw [show ((p + 4) + 3 : Ptr) = p + UInt64.ofNat 7 from by
      apply UInt64.toNat_inj.mp
      rw [h7, addr_add_toNat_bound hHi (by decide)]]
    exact hVis 7 (by decide)

end LeanSVM.Compiler.LowerReachEndToEnd

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReachEndToEnd.")
