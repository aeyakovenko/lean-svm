import LeanSVM.Compiler.LowerScratchCore
import LeanSVM.Compiler.CertifiedIR

/-!
Step 57: compose lowering scratch and machine spill observations.
Only memory is quotiented. Return codes and all host metadata remain exact.
The machine premise uses spill privacy alone.
This module supplies composition, not the ABI-aware lowering validator of Step 65.
-/

namespace LeanSVM.Compiler.LowerScratchObs

open LeanSVM LeanSVM.Compiler
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.OptimizeProofs LeanSVM.Compiler.CertifiedEmission

/-- Compose operational source, optimizer, and machine refinements at a fixed input.
The optimizer transports the exact output. Separation ensures that every visible byte
is outside the union, so the conclusion includes equality on all visible addresses.
Union transitivity itself does not require the two private regions to be disjoint. -/
theorem compose_lower_and_machine_obs
    {lowerPriv spillPriv visible : Input → Ptr → Prop}
    {m : MonoProgram} {ro : MonoRodata} {raw opt : Program}
    {insns : Array SBPF.Insn} {x : Input} {source : Output}
    (hsep : ∀ addr, visible x addr → ¬ CombinedPrivate lowerPriv spillPriv x addr)
    (hlower : LowerRefinesOutsideAt lowerPriv m ro raw x)
    (hopt : ∀ y, IRHalts raw x y → IRHalts opt x y)
    (hmachine : ∀ y, IRHalts opt x y →
      ∃ z, MachineHalts insns opt.rodata x z ∧ ObsEqOutside spillPriv x y z)
    (hsource : MonoHalts m ro x source) :
    ∃ machine, MachineHalts insns opt.rodata x machine ∧
      ObsEqOutside (CombinedPrivate lowerPriv spillPriv) x source machine ∧
      (∀ addr, ¬ lowerPriv x addr → ¬ spillPriv x addr →
        source.finalMem addr = machine.finalMem addr) ∧
      (∀ addr, visible x addr → source.finalMem addr = machine.finalMem addr) := by
  obtain ⟨ir, hir, hl⟩ := hlower source hsource
  obtain ⟨machine, hm, hs⟩ := hmachine ir (hopt ir hir)
  have hcombined := hl.trans_union hs
  exact ⟨machine, hm, hcombined, hcombined.byte_eq,
    fun addr hv => hcombined.2.2 addr (hsep addr hv)⟩

/-- Instantiate composition with the existing checked optimizer and machine soundness.
Admissibility is deliberately checked with `spillPriv x`, never with the union:
ABI result and packed-argument words remain accessible to the IR evaluator. -/
theorem compose_validated_lower_and_machine_obs
    {lowerPriv spillPriv visible : Input → Ptr → Prop}
    {m : MonoProgram} {ro : MonoRodata} {raw opt : Program} {cert : OptProgramCert}
    {ec : FuncCert} {hs : List FuncCert} {x : Input} {source : Output}
    (hsep : ∀ addr, visible x addr → ¬ CombinedPrivate lowerPriv spillPriv x addr)
    (hlower : LowerRefinesOutsideAt lowerPriv m ro raw x)
    (hopt : validateOptProgram raw opt cert = true)
    (hmac : validateMachineProgram opt ec hs = true)
    (hadm : MachineAdmissible opt ec hs { x with privateRegion := spillPriv x })
    (hsource : MonoHalts m ro x source) :
    ∃ machine, MachineHalts (certifiedInsns opt ec hs) opt.rodata x machine ∧
      ObsEqOutside (CombinedPrivate lowerPriv spillPriv) x source machine ∧
      (∀ addr, ¬ lowerPriv x addr → ¬ spillPriv x addr →
        source.finalMem addr = machine.finalMem addr) ∧
      (∀ addr, visible x addr → source.finalMem addr = machine.finalMem addr) := by
  apply compose_lower_and_machine_obs hsep hlower ?_ ?_ hsource
  · intro y hy
    exact (CertifiedIR.IRHalts.opt_of_raw hopt hy).1
  · intro y hy
    obtain ⟨z, hz, hobs⟩ := validateMachineProgram_sound opt ec hs
      { x with privateRegion := spillPriv x } y hmac hadm hy
    exact ⟨z, hz, hobs⟩

/-- Cursor-aware lowering composes with an optimizer preserving exact IR outputs and
machine execution retaining exact host observations. Only the terminal source cursor is hidden. -/
theorem compose_lower_and_machine_cursor_obs
    {lowerPriv spillPriv : Input → Ptr → Prop}
    {m : MonoProgram} {ro : MonoRodata} {raw opt : Program}
    {insns : Array SBPF.Insn} {x : Input} {source : Output}
    (hlower : LowerRefinesCursorAt lowerPriv m ro raw x)
    (hopt : ∀ y, IRHalts raw x y → IRHalts opt x y)
    (hmachine : ∀ y, IRHalts opt x y →
      ∃ z, MachineHalts insns opt.rodata x z ∧ ObsEqOutside spillPriv x y z)
    (hsource : MonoHalts m ro x source) :
    ∃ machine, MachineHalts insns opt.rodata x machine ∧
      CursorObsEqOutside (CombinedPrivate lowerPriv spillPriv) x source machine := by
  obtain ⟨ir, hir, hl⟩ := hlower source hsource
  obtain ⟨machine, hm, hs⟩ := hmachine ir (hopt ir hir)
  exact ⟨machine, hm, hl.trans_union hs.cursor⟩

/-- Checked machine admissibility still uses spill privacy alone. Allocation buffers remain
readable by the IR and are hidden only at the terminal source observation boundary. -/
theorem compose_validated_lower_and_machine_cursor_obs
    {lowerPriv spillPriv : Input → Ptr → Prop}
    {m : MonoProgram} {ro : MonoRodata} {raw opt : Program} {cert : OptProgramCert}
    {ec : FuncCert} {hs : List FuncCert} {x : Input} {source : Output}
    (hlower : LowerRefinesCursorAt lowerPriv m ro raw x)
    (hopt : validateOptProgram raw opt cert = true)
    (hmac : validateMachineProgram opt ec hs = true)
    (hadm : MachineAdmissible opt ec hs { x with privateRegion := spillPriv x })
    (hsource : MonoHalts m ro x source) :
    ∃ machine, MachineHalts (certifiedInsns opt ec hs) opt.rodata x machine ∧
      CursorObsEqOutside (CombinedPrivate lowerPriv spillPriv) x source machine := by
  apply compose_lower_and_machine_cursor_obs hlower ?_ ?_ hsource
  · intro y hy
    exact (CertifiedIR.IRHalts.opt_of_raw hopt hy).1
  · intro y hy
    obtain ⟨z, hz, ho⟩ := validateMachineProgram_sound opt ec hs
      { x with privateRegion := spillPriv x } y hmac hadm hy
    exact ⟨z, hz, ho⟩

/-- All serialized input and account bytes, without a finite upper-bound restriction. -/
def accountInput (_ : Input) (addr : Ptr) : Prop :=
  ACC_MEM_LO.toNat ≤ addr.toNat

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerScratchObs."

end LeanSVM.Compiler.LowerScratchObs

#print axioms LeanSVM.Compiler.LowerScratchObs.compose_validated_lower_and_machine_cursor_obs
