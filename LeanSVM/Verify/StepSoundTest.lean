import LeanSVM.Verify.StepBody
import LeanSVM.Compiler.CertifyDriver

/-!
# A handler and its proof (lean-svm#191)

The handler declares its accounts. It reads an account after writing it, reads another one, uses the
value of an optional read later, and has a plain `if`. Nothing about lengths is assumed in the theorem.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepSoundTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.StepSpike
  LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.StepSpike.Body

/-- The total, and the cap it is held at. -/
abbrev accounts : List (Fin 2 × AccountSpec (Fin 2)) :=
  [(0, { writable := true, owner := .program, minSize := 16 }), (1, { minSize := 16 })]

/-- Add to the total in account 0, holding it at the cap in account 1. -/
def bodyP : Body accounts Unit := do
  let amount ← arg0
  let old ← word 0 0
  write 0 0 (old + amount)
  let new ← word 0 0
  let cap ← word 1 0
  let bonus ← onlyIf (amount > 0) (word 1 8) 0
  if new > cap then write 0 0 cap
  write 0 8 bonus

def entryP (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyP, accounts, Body.run, Body.arg0, Body.word, Body.write, Body.onlyIf, checkSpecs,
        AccountSpec.check]
      (withPrefixFlat 2 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        bodyP.run.run p 0))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entryP with
  | .ok res => Lean.logInfo m!"[STRICT] entryP: insns={res.insnCount}"
  | .error err => throwError "strict certification failed: {err}"

/-- The total never ends above the cap, and the cap's account is not touched. -/
theorem total_within_cap {p : Cursor (Fin 2)} {x : Inputs (Fin 2)} {s s' : SvmState} {sc : Ptr}
    (r : Rel 16 p x s) (ok : bodyP.run.run p sc s = .ok () s') :
    ∃ x', Rel 16 p x' s' ∧
      byteArrayReadU64 (x'.acct 0).data 0 ≤ byteArrayReadU64 (x.acct 1).data 0 ∧ x'.acct 1 = x.acct 1 := by
  obtain ⟨_, _, kept, r, ok⟩ := Body.start r ok (by decide)
  unfold bodyP at ok
  step amount; step old; step; step new; step cap; step bonus
  split at ok
  next over =>
    step; step
    refine ⟨_, r, ?_, by reads⟩
    reads
    rw [← cap_eq]
    exact UInt64.le_refl _
  next under =>
    step
    refine ⟨_, r, ?_, by reads⟩
    reads
    rw [← new_eq, ← cap_eq]
    exact UInt64.not_lt.mp under

end LeanSVM.Verify.StepSoundTest
