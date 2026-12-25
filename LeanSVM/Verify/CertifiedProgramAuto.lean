import LeanSVM.Verify.CertifiedProgramAutoCore
import LeanSVM.Compiler.CertifiedAdmissibility
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.CertifiedProgramAuto

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.CertifiedElf
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256


/-! ### 6. Non-Vacuity Witness at `initSp = STACK_MEM_LO + 4096` -/

/-- Self-contained non-vacuity lemma: `InputRep ∧ RuntimeAdmissibility` is jointly satisfiable at
    `initSp = STACK_MEM_LO + 4096` for any serialized transaction `(c, metas, signers, ix, progId, cpi)`,
    avoiding the `STACK_MEM_HI` stack-ceiling contradiction. -/
theorem inputRep_and_runtimeAdmissibility_nonvacuous
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (cpi : VerifyCpiHandler) :
    let initSp : UInt64 := STACK_MEM_LO + 4096
    let s := serializeTxWithCpiSp c metas signers ix progId cpi initSp
    let x : Input := {
      ptr := ACC_MEM_LO
      initMem := s.mem
      initStackSp := initSp
      hostState := s.toMeta
      rodataBase := 0
      privateRegion := fun _ => False }
    InputRep x s ∧ RuntimeAdmissibility errorProgram errorCert [] x := by
  dsimp only
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  apply RuntimeAdmissibility.ofGlobal
  · change (STACK_MEM_LO + 4096).toNat % 8 = 0
    decide
  · change STACK_MEM_LO.toNat + ProgramBlockRefinement.fcTotal errorCert ≤ (STACK_MEM_LO + 4096).toNat
    decide
  · change (STACK_MEM_LO + 4096).toNat ≤ STACK_MEM_HI.toNat
    decide
  · change 4096 ≤ (STACK_MEM_LO + 4096).toNat
    decide
  · change ACC_MEM_LO.toNat ≤ ACC_MEM_LO.toNat
    decide
  · intro _ _ hp
    exact hp
  · intro i hi
    change i < 0 at hi
    omega
  · intro f fc d saved loc ir env hr
    obtain ⟨rfl, rfl, rfl, rfl, hsp, _⟩ := error_reach hr
    refine ⟨?_, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hsp
    · change (STACK_MEM_LO + 4096).toNat + 4096 * 0 < 2 ^ 64
      decide
    · rw [hsp]
      change STACK_MEM_LO.toNat + ProgramBlockRefinement.fcTotal errorCert ≤
        (STACK_MEM_LO + 4096).toNat
      decide
    · rw [hsp]
      change (STACK_MEM_LO + 4096).toNat ≤ STACK_MEM_HI.toNat
      decide
    · intro a ha
      exact False.elim (empty_spill ir.stackPtr a ha)
    · intro fr hf
      cases hf
  · intro f fc d saved stmt ss ir env hr
    obtain ⟨_, _, _, _, _, hloc⟩ := error_reach hr
    rcases hloc with hloc | hloc
    · cases hloc
      trivial
    · cases hloc
  · intro f fc d saved dst sym args ss ir env hr
    rcases (error_reach hr).2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  · decide +kernel

end LeanSVM.Verify.CertifiedProgramAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CertifiedProgramAuto."
