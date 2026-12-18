import LeanSVM.Compiler.RuntimeHostSafety

set_option autoImplicit false
namespace LeanSVM.Compiler.HostCompatibility
open LeanSVM LeanSVM.Verify LeanSVM.Compiler Proofs CompileProofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility LowerSyscallFraming ProgramEndToEnd RuntimeHostSafety

/-- The host field of RuntimeAdmissibility before dirty sets (d3694c1). -/
def LegacyHost (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  ∀ f fc d saved dst sym args ss ir env,
    Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
    ∀ mem rv mem' env', MemAgreeOutside x.privateRegion ir.mem mem →
      SpillFrame x.privateRegion x.privateRegion
        (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env) ir.mem mem rv mem' env'

/-- A byte removed from the dirty set cannot be live, even on abort. On success, a host
that preserves private bytes cannot also synchronize a previously dirty byte. -/
def CompatibleClears (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  ∀ f fc d saved dst sym args ss D ir env,
    ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env →
    (∀ a, ActiveAndSaved fc ir.stackPtr saved a → D a) →
    (∀ a, D a → x.privateRegion a) →
    ∀ a, D a → syscallCleared ir sym args a →
      ¬ ActiveAndSaved fc ir.stackPtr saved a ∧
      solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = none

variable {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}

/-- Exact difference between the two obligations on hosts satisfying the original one. -/
theorem host_iff (old : LegacyHost p ec hs x) :
    HostSafe p ec hs x ↔ CompatibleClears p ec hs x := by
  constructor
  · intro new f fc d saved dst sym args ss D ir env hr active sub a ha clear
    obtain ⟨keep, frame⟩ := new _ _ _ _ _ _ _ _ _ _ _ hr active sub
    refine ⟨fun live => (keep a live).2 clear, ?_⟩
    cases run : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env with
    | none => rfl
    | some result =>
      obtain ⟨v, out, host⟩ := result
      let m : Memory := fun b => if b = a then ir.mem a + 1 else ir.mem b
      have eq : MemAgreeOutside D ir.mem m := fun b hb =>
        (ite_eq_right (show b ≠ a from fun e => hb (e ▸ ha))).symm
      have oldFrame := old _ _ _ _ _ _ _ _ _ _ hr.toReach
      have both := frame m v out host eq
      obtain ⟨out', run'⟩ := both.1 run
      have left := ((oldFrame ir.mem v out host (fun _ _ => rfl)).2 run out run).2 a (sub a ha)
      have right := ((oldFrame m v out host (fun b h => eq b (mt (sub b) h))).2 run out' run').2 a (sub a ha)
      have same := (both.2 run out' run').1 a (fun h => h.2 clear)
      rw [left, right] at same
      simp [m] at same
  · intro compat f fc d saved dst sym args ss D ir env hr active sub
    have bound := compat _ _ _ _ _ _ _ _ _ _ _ hr active sub
    refine ⟨fun a h => ⟨active a h, fun c => (bound a (active a h) c).1 h⟩, ?_⟩
    intro m v out host eq
    have frame := old _ _ _ _ _ _ _ _ _ _ hr.toReach
    have both := frame m v out host (fun b h => eq b (mt (sub b) h))
    refine ⟨both.1, fun run out' run' => ?_⟩
    obtain ⟨agree, fixed⟩ := both.2 run out' run'
    refine ⟨?_, fun a h => fixed a (sub a (active a h))⟩
    intro a clean
    by_cases priv : x.privateRegion a
    · have left := ((frame ir.mem v out host (fun _ _ => rfl)).2 run out run).2 a priv
      rw [left, fixed a priv]
      refine eq a fun ha => ?_
      have abort := (bound a ha (Classical.byContradiction fun nc => clean ⟨ha, nc⟩)).2
      cases abort.symm.trans run
    exact agree a priv

/-- A whole-private-region buffer check suffices. Only the output footprint matters,
so callers need no new noninterference proof for logging, CPI or other non-clearing calls. -/
theorem legacy_to_host (old : LegacyHost p ec hs x)
    (outputs : ∀ f fc d saved dst sym args ss ir env,
      Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
      ∀ a, x.privateRegion a → ¬ syscallCleared ir sym args a) : HostSafe p ec hs x :=
  (host_iff old).mpr fun _ _ _ _ _ _ _ _ _ _ _ hr _ sub a ha clear =>
    absurd clear (outputs _ _ _ _ _ _ _ _ _ _ hr.toReach a (sub a ha))

/-- Instantiate the bridge using the SDK argument checks with all private bytes protected. -/
theorem legacy_of_args (old : LegacyHost p ec hs x)
    (safe : ∀ f fc d saved dst sym args ss ir env,
      Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
      ∀ m, MemAgreeOutside x.privateRegion ir.mem m →
        SyscallArgsSafe x.privateRegion x.privateRegion x.privateRegion sym (evalCallArgs ir args) env ir.mem m) :
    HostSafe p ec hs x := by
  apply legacy_to_host old
  intro f fc d saved dst sym args ss ir env hr a ha
  have refl : ∀ b, x.privateRegion b → x.privateRegion b := fun _ h => h
  exact ((syscall_spillFrame (dst := dst) refl refl (safe _ _ _ _ _ _ _ _ _ _ hr)).1 a ha).2

end LeanSVM.Compiler.HostCompatibility
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostCompatibility."
