/- Local facts about the spill-access abstraction. No whole-interpreter simulation is claimed. -/
import LeanSVM.Compiler.SpillSafe
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler

/-- Integer addresses describe half-open regions without silently wrapping the endpoint. -/
def spillRegionDisjointFromSpills (_sp frameLo : Int) (addr : UInt64) (n : Nat) : Prop :=
  ∀ i : Nat, i < n → (addr.toNat : Int) + i < 0x200000000 ∨
    frameLo ≤ (addr.toNat : Int) + i

/-- Frame coordinates are relative to `sp`. A box must start above the caller's spill region.
    Unknown values impose no constraint. Account provenance is projected by `spillAddr`.
    This local model records address bounds, rather than serialized-layout invariants. -/
def SpillVal.Models (sp frameLo : Int) (v : SpillVal) (w : UInt64) : Prop :=
  match spillAddr v with
  | .bot => False
  | .const c => w = c
  | .inputPtr l h => 0x400000000 + l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ 0x400000000 + h
  | .stackPtr bl bh l h => frameLo ≤ sp + bl ∧ bl ≤ l ∧ h ≤ bh ∧
      sp + l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ sp + h
  | .purePtrBox n => frameLo ≤ (w.toNat : Int) ∧ (w.toNat : Int) + n ≤ 2^64
  | .range l h | .header _ _ l h | .numAccsSub _ l h | .stride _ _ _ l h =>
      l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ h
  | .bits l h mask value => l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ h ∧
      w &&& mask = value &&& mask
  | .numAccs l h => l ≤ w.toNat ∧ w.toNat ≤ h
  | _ => True

namespace SpillSafeProofs

/-- Accepted input offsets lie strictly above the entire SVM stack mapping. -/
theorem spillInput_disjoint_stack (l h : Int) (w : UInt64)
    (safe : spillInput l h = true)
    (bounds : 0x400000000 + l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ 0x400000000 + h) :
    0x300000000 < (w.toNat : Int) := by
  simp only [spillInput, Bool.and_eq_true, decide_eq_true_eq] at safe
  omega

/-- A checked writable region cannot overlap any caller spill slot. -/
theorem spillWritable_disjoint_spills (sp frameLo : Int) (p : SpillVal) (w : UInt64) (n : Nat)
    (frame : frameLo ≤ 0x300000000) (model : p.Models sp frameLo w)
    (safe : spillWritable p n = true) : spillRegionDisjointFromSpills sp frameLo w n := by
  unfold SpillVal.Models at model
  unfold spillWritable at safe
  cases hv : spillAddr p
  all_goals rw [hv] at model safe
  all_goals simp_all [spillRegionDisjointFromSpills, spillInput]
  all_goals omega

/-- Bounded addition is ordinary integer addition whenever its upper endpoint cannot wrap. -/
theorem spillBin_bounded_sound (sp frameLo l h : Int) (c w : UInt64)
    (lo : 0 ≤ l) (_order : l ≤ h) (hi : h + c.toNat < 2^64)
    (model : (SpillVal.range l h).Models sp frameLo w) :
    (spillBin .add64 (.range l h) (.const c)).Models sp frameLo (w + c) := by
  have bounds : l ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ h := model
  have wrap : w.toNat + c.toNat < 2^64 := by omega
  have good : 0 ≤ l + c.toNat ∧ l + c.toNat ≤ h + c.toNat ∧
      h + c.toNat < 18446744073709551616 := by omega
  have result : spillBin .add64 (.range l h) (.const c) = .range (l + c.toNat) (h + c.toNat) := by
    simp [spillBin, spillRange, good, show (BinOp.add64 == BinOp.add64) = true from rfl]
  rw [result]
  change l + c.toNat ≤ ((w + c).toNat : Int) ∧ ((w + c).toNat : Int) ≤ h + c.toNat
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt wrap]
  omega

/-- Singleton comparisons agree with the concrete evaluator, including signed comparisons. -/
theorem spillCmp_const_sound (op : CmpOp) (a b : UInt64) :
    spillCmp op (.const a) (.const b) = some (op.evalU64 a b) := by
  simp [spillCmp, spillRange]

/-- Every modeled word lies in the scalar projection, including pointer constructors. -/
theorem spillRange_models (sp frameLo : Int) (v : SpillVal) (w : UInt64)
    (model : v.Models sp frameLo w) :
    (spillRange v).1 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ (spillRange v).2 := by
  have size := w.toNat_lt
  cases v
  all_goals simp_all [SpillVal.Models, spillRange, spillAddr]
  all_goals omega

/-- Interval decisions are valid for every pair of concrete words in those intervals.
    `none` deliberately makes no claim about the comparison. -/
theorem spillCmp_sound (sp frameLo : Int) (op : CmpOp) (a b : SpillVal) (w z : UInt64) (r : Bool)
    (modelA : a.Models sp frameLo w) (modelB : b.Models sp frameLo z)
    (result : spillCmp op a b = some r) : op.evalU64 w z = r := by
  have ha := spillRange_models sp frameLo a w modelA
  have hb := spillRange_models sp frameLo b z modelB
  unfold spillCmp at result
  dsimp only at result
  split at result
  · rename_i single
    simp only [Bool.and_eq_true, beq_iff_eq] at single
    have aw : (spillRange a).1 = (w.toNat : Int) := by omega
    have bz : (spillRange b).1 = (z.toNat : Int) := by omega
    simpa [aw, bz] using result
  · cases op
    all_goals simp only [CmpOp.evalU64] at result ⊢
    all_goals try split at result
    all_goals try simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    all_goals try split at result
    all_goals try simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    all_goals try
      have hc : (CmpOp.eq == CmpOp.ne) = false := rfl
      rw [hc] at result
    all_goals try
      have hc : (CmpOp.ne == CmpOp.ne) = true := rfl
      rw [hc] at result
    all_goals try simp_all [← UInt64.toNat_inj]
    all_goals omega

/-- Joining two scalar intervals includes both original intervals. -/
theorem spillVal_join_sound (sp frameLo l h x y : Int) (w : UInt64)
    (model : (SpillVal.range l h).Models sp frameLo w ∨
      (SpillVal.range x y).Models sp frameLo w) :
    ((SpillVal.range l h).join (.range x y)).Models sp frameLo w := by
  by_cases same : l = x ∧ h = y
  · rcases same with ⟨rfl, rfl⟩
    simpa [SpillVal.join] using model
  · have neq : (SpillVal.range l h == SpillVal.range x y) = false := by simp_all
    simp only [SpillVal.join, SpillVal.slot, neq]
    simp [SpillVal.Models, spillAddr, spillRange] at model ⊢
    omega

/-- Empty writes are disjoint even when the destination is an arbitrary word. -/
theorem emptyRegion_disjoint (sp frameLo : Int) (w : UInt64) :
    spillRegionDisjointFromSpills sp frameLo w 0 := by
  intro i hi
  omega

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillSafeProofs.")

end SpillSafeProofs

end LeanSVM.Compiler
