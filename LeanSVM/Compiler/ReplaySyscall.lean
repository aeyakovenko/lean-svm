/- Shared source and backend checks for log64 and fixed-size sysvar outputs. -/
import LeanSVM.Compiler.LowerCursorDisplaced
import LeanSVM.Compiler.RuntimeHostSafety

set_option autoImplicit false
namespace LeanSVM.Compiler.ReplaySyscall
open LeanSVM LeanSVM.Verify LowerProofs ProgramRefinement LowerSyscallFraming RuntimeHostSafety

private def width (sym : String) : Nat :=
  if sym == "sol_get_clock_sysvar" then 40 else if sym == "sol_get_rent_sysvar" then 24 else 0

def writes (sym : String) (p : Ptr) : List Ptr :=
  (List.range (width sym)).map fun i => p + UInt64.ofNat i

/-- Log events have no memory footprint. Sysvar outputs must fit in a live stack frame. -/
def check (allowed : Ptr → Bool) (sym : String) (p : Ptr) : Bool :=
  sym == "sol_log_64_" ||
    ((sym == "sol_get_clock_sysvar" || sym == "sol_get_rent_sysvar") &&
      decide (p ≠ 0 ∧ p.toNat < ACC_MEM_LO.toNat ∧ p.toNat % 8 = 0 ∧
        STACK_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + width sym ≤ STACK_MEM_HI.toNat ∧
        p.toNat + width sym ≤ 2^64) && (writes sym p).all allowed)

private theorem written {sym} {p a : Ptr} (nw : p.toNat + width sym ≤ 2^64) :
    a ∈ writes sym p ↔ Buffer p (width sym) a := by
  simp only [writes, List.mem_map, List.mem_range, Buffer]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    refine ⟨a.toNat - p.toNat, by omega, UInt64.toNat_inj.mp ?_⟩
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show a.toNat - p.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- A checked clock output covers the entire non-wrapping span, including all fields. -/
theorem clock {v p} (ok : check v "sol_get_clock_sysvar" p = true) :
    p ≠ 0 ∧ p.toNat < ACC_MEM_LO.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 40 ≤ 2^64 ∧
      ∀ a, inSpan p 40 a → v a = true := by
  simp [check] at ok
  obtain ⟨⟨nz, lo, al, _, _, nw⟩, out⟩ := ok
  exact ⟨nz, lo, al, nw, fun a ha => out a ((written nw).mpr ha)⟩

theorem respects {v sym p} (ok : check v sym p = true) (region : Ptr → Prop) :
    LowerEffects.Respects region sym := by
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with rfl | ⟨⟨rfl | rfl, _⟩, _⟩
  · exact LowerEffects.respects_log64 _
  · exact LowerCursorDisplaced.respects_clock _
  · exact LowerCursorDisplaced.respects_rent _

theorem argsSafe {v A D priv sym env irMem mem} {args : Args}
    (live : ∀ a, v a = true → ¬ A a) (ok : check v sym args.1 = true) :
    SyscallArgsSafe D A priv sym args env irMem mem := by
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  rcases ok with rfl | ⟨⟨sys, _, _, _, _, _, nw⟩, out⟩
  · exact True.intro
  have sep : BufferSeparated args.1 (width sym) A :=
    fun a ha => live a (List.all_eq_true.mp out a ((written nw).mpr ha))
  rcases sys with rfl | rfl
  all_goals exact fun _ _ _ => ⟨nw, sep⟩

theorem cleared {v sym ir args a} (ok : check v sym (evalCallArgs ir args).1 = true)
    (ha : a ∈ writes sym (evalCallArgs ir args).1) : syscallCleared ir sym args a := by
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  rcases ok with rfl | ⟨⟨sys, nz, lo, al, _, _, nw⟩, _⟩
  · cases ha
  have buf := (written nw).mp ha
  rcases sys with rfl | rfl
  all_goals exact ⟨nz, lo, al, buf⟩

end LeanSVM.Compiler.ReplaySyscall
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReplaySyscall.")
