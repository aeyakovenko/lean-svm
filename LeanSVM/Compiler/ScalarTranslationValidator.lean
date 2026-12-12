import LeanSVM.Compiler.LoweringScalarFragment
import LeanSVM.Compiler.LowerExtract
import LeanSVM.Compiler.Lower

/-! Strict, deliberately incomplete translation validation. No hashes,
pretty printers, or unchecked BEq instances stand in for equality.
A successful checker result implies semantic refinement for the supplied raw
IR and extracted source. Unsupported source/IR shapes fail closed. -/
namespace LeanSVM.Compiler.ScalarTranslationValidator

open LowerSource LowerSemantics LowerObservation LoweringScalarFragment

deriving instance DecidableEq for Stmt, Term, Block, Func, Program

/-- Recognize only the exact reference source syntax; the returned witness
    carries a kernel-checked equality, including the entire declaration list. -/
def recognize (m : MonoProgram) : Option { f : ScalarFragment // m = source f } :=
  match m with
  | ⟨n, [⟨dn, [0], .letBind 1 (.atom (.lit (.uint64 v))) (.ret 1)⟩]⟩ =>
    if h : n = `entry ∧ dn = `entry then
      some ⟨.literal v, by rcases h with ⟨rfl, rfl⟩; rfl⟩
    else none
  | ⟨n, [⟨dn, [0], .letBind 1 (.atom (.lit (.uint64 a)))
      (.letBind 2 (.atom (.lit (.uint64 b)))
        (.letBind 3 (.app fn [.var 1, .var 2]) (.ret 3)))⟩]⟩ =>
    if h : n = `entry ∧ dn = `entry ∧ fn = `UInt64.add then
      some ⟨.add a b, by rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩
    else none
  | ⟨n, [⟨dn, [0], .letBind 1 (.atom (.lit (.uint64 b)))
      (.letBind 2 (.app fn [.var 0, .var 1]) (.ret 2))⟩]⟩ =>
    if h : n = `entry ∧ dn = `entry ∧ fn = `UInt64.add then
      some ⟨.inputAdd b, by rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩
    else none
  | _ => none

def check (m : MonoProgram) (p : Program) : Bool :=
  match recognize m with
  | none => false
  | some w => decide (p = lower w.val)

theorem check_sound (m : MonoProgram) (p : Program) (h : check m p = true) :
    LowerRefines m [] p := by
  cases hr : recognize m with
  | none => simp [check, hr] at h
  | some w =>
    have hp : p = lower w.val := by
      simpa [check, hr] using h
    rw [w.property, hp]
    exact lower_refines w.val

/-- Execute both real production lowering and source extraction against the
same environment and entrypoint. Never accept without the structural gate.
This is an opt-in research entrypoint, not the default certify driver. -/
def checkedLower (env : Lean.Environment) (entry : Lean.Name) :
    Except String (MonoProgram × Program) :=
  match LowerExtract.extractMono env entry with
  | .error msg => .error msg
  | .ok m =>
    match lowerEntrypoint env entry with
    | .error msg => .error msg
    | .ok p =>
      if check m p then .ok (m, p)
      else .error "scalar translation validator: unsupported or nonmatching source/IR"

/-- A successful production wrapper result binds both outputs to the exact
    environment/entrypoint calls and carries the semantic checker guarantee.
    Extraction's semantic adequacy to the Lean entrypoint remains separate. -/
theorem checkedLower_sound (env : Lean.Environment) (entry : Lean.Name)
    (m : MonoProgram) (p : Program)
    (h : checkedLower env entry = .ok (m, p)) :
    LowerExtract.extractMono env entry = .ok m ∧
    lowerEntrypoint env entry = .ok p ∧ LowerRefines m [] p := by
  unfold checkedLower at h
  cases hs : LowerExtract.extractMono env entry with
  | error msg => simp [hs] at h
  | ok src =>
    simp only [hs] at h
    cases hp : lowerEntrypoint env entry with
    | error msg => simp [hp] at h
    | ok raw =>
      simp only [hp] at h
      split at h
      · rename_i hc
        cases h
        exact ⟨rfl, rfl, check_sound _ _ hc⟩
      · cases h

theorem literal_accepts :
    check (source (.literal 42)) (lower (.literal 42)) = true := by decide

theorem changed_literal_rejected :
    check (source (.literal 42)) (lower (.literal 43)) = false := by decide

theorem unsupported_source_rejected :
    check unboundVarProg (lower (.literal 42)) = false := by decide

theorem input_add_accepts :
    check (source (.inputAdd 7)) (lower (.inputAdd 7)) = true := by decide

theorem changed_input_add_rejected :
    check (source (.inputAdd 7)) (lower (.inputAdd 8)) = false := by decide

end LeanSVM.Compiler.ScalarTranslationValidator

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ScalarTranslationValidator.")
