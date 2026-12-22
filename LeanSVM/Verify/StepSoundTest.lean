import LeanSVM.Verify.StepEntry
import LeanSVM.Compiler.CertifyDriver

/-!
# A handler proved from `Sound` (lean-svm#191, item 5)

The handler is compiled as it stands. It reads an account after writing it, reads another one, uses the
value of an optional step later, and has a plain `if`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepSoundTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.StepSpike LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.StepSpike.Step

/-- Add to the total in account 0, holding it at the cap in account 1. -/
def bodyP : Step (Fin 4) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let w ← writable 0
  guard w Err.invalidAccountData
  let amount ← arg0
  let old ← word 0 0
  write 0 (LeanSVM.Writes.put 0 (old + amount) .nil)
  let new ← word 0 0
  let cap ← word 1 0
  let bonus ← onlyIf (amount > 0) (word 1 8) 0
  if new > cap then write 0 (LeanSVM.Writes.put 0 cap .nil)
  write 0 (LeanSVM.Writes.put 8 bonus .nil)

def entryP (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyP]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        bodyP.run p 0))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entryP with
  | .ok res => Lean.logInfo m!"[STRICT] entryP: insns={res.insnCount}"
  | .error err => throwError "strict certification failed: {err}"

set_option synthInstance.maxSize 1024 in
/-- The total never ends above the cap, and the cap's account is not touched. -/
theorem total_within_cap {p : Cursor (Fin 4)} {x : Inputs (Fin 4)} {s s' : SvmState} {sc : Ptr}
    (r : Rel 16 p x s) (room : 16 ≤ (x.acct 0).data.size) (room1 : 16 ≤ (x.acct 1).data.size)
    (ok : bodyP.run p sc s = .ok () s') :
    ∃ x', Rel 16 p x' s' ∧
      byteArrayReadU64 (x'.acct 0).data 0 ≤ byteArrayReadU64 (x.acct 1).data 0 ∧ x'.acct 1 = x.acct 1 := by
  unfold bodyP at ok
  dsimp only at ok
  have res := Sound.use (Meaning.sound (m := _)) r ?hs ok
  case hs =>
    step_safe
    have fits : ∀ (j : Fin 4) (o : UInt64), o.toNat + 8 ≤ (x.acct j).data.size → Fits x j o 8 := fun j _ h =>
      (Fits.iff_le_size (r.apart.size j)).mpr h
    have at0 : 0 + 8 ≤ (x.acct 0).data.size := by omega
    have at8 : 8 + 8 ≤ (x.acct 0).data.size := by omega
    refine ⟨⟨trivial, trivial⟩, fun _ x1 owned h1 w x2 hw h2 _ x3 writes h3 amount x4 _ h4 => ?_⟩
    subst x1 x2 x3 x4
    have owner : (x.acct 0).owner = x.pid := by
      split at owned
      next h => exact h
      next => cases owned
    have writable : x.writable 0 = true := by
      split at writes
      next h => exact hw.trans h
      next => cases writes
    refine ⟨fits 0 0 at0, fun old x5 _ h5 => ?_⟩
    subst x5
    refine ⟨⟨writable, owner, at0⟩, fits 0 0 at0, fun new x6 _ h6 => ?_⟩
    subst x6
    refine ⟨by simpa only [Fits_setWord] using fits 1 0 (by simpa using (show 0 + 8 ≤ (x.acct 1).data.size by omega)),
      fun cap x7 _ h7 => ?_⟩
    subst x7
    refine ⟨fun _ => by simpa only [Fits_setWord] using fits 1 8 (by simpa using room1), fun bonus x8 early => ?_⟩
    have same : x8 = setWord x 0 0 (old + amount) := by split at early <;> exact early.2
    subst x8
    simp only [setWord_writable, setWord_pid, setWord_owner, setWord_size]
    split
    · exact ⟨⟨writable, owner, at0⟩, writable, owner, at8⟩
    · exact ⟨writable, owner, at8⟩
  step_runs at res
  obtain ⟨_, _, last, ⟨bonus, mid, early, late⟩, r'⟩ := res
  have booked : mid = setWord x 0 0 (byteArrayReadU64 (x.acct 0).data 0 + byteArrayReadU64 x.ix 0) := by
    split at early <;> exact early.2
  subst booked
  have ne : (1 : Fin 4) ≠ 0 := by decide
  have fit : 0 + 8 ≤ (x.acct 0).data.size := by omega
  rw [readU64_patch_self _ _ _ fit] at late
  refine ⟨last, r', ?_⟩
  split at late
  next over =>
    subst late
    simp only [setWord_acct_same, setWord_acct_ne _ _ _ _ _ ne]
    rw [readU64_patch_ne _ 8 0 _ (by omega) (by simp only [patch_size]; omega),
      readU64_patch_self _ _ _ (by simpa only [patch_size] using fit)]
    exact ⟨UInt64.le_refl _, trivial⟩
  next under =>
    subst late
    simp only [setWord_acct_same, setWord_acct_ne _ _ _ _ _ ne]
    rw [readU64_patch_ne _ 8 0 _ (by omega) (by simpa only [patch_size] using fit),
      readU64_patch_self _ _ _ fit]
    exact ⟨UInt64.not_lt.mp under, trivial⟩

/-- The hypothesis of `total_within_cap` holds for the state the serializer produces. -/
example {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : ConstructiveChainAuto.LocalTxSetup c ms sg ix pid) (index : Fin 4 → Fin ms.length)
    (distinct : ∀ i j, i ≠ j → index i ≠ index j) (sp : UInt64) (len : 16 ≤ ix.size) :
    Rel 16 (cursor S index) (inputs c ms sg ix pid index) { S.slots.sPre with stackSp := sp } :=
  Rel.entry S index distinct sp len

end LeanSVM.Verify.StepSoundTest
