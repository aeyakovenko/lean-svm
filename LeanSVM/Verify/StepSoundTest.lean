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

/-- The total never ends above the cap, and the cap's account is not touched. -/
theorem total_within_cap {p : Cursor (Fin 4)} {x : Inputs (Fin 4)} {s s' : SvmState} {sc : Ptr}
    (r : Rel 16 p x s) (room : 16 ≤ (x.acct 0).data.size) (room1 : 16 ≤ (x.acct 1).data.size)
    (ok : bodyP.run p sc s = .ok () s') :
    ∃ x', Rel 16 p x' s' ∧
      byteArrayReadU64 (x'.acct 0).data 0 ≤ byteArrayReadU64 (x.acct 1).data 0 ∧ x'.acct 1 = x.acct 1 := by
  have fits : ∀ (j : Fin 4) (o : UInt64), o.toNat + 8 ≤ (x.acct j).data.size → Fits x j o 8 := fun j _ h =>
    (Fits.iff_le_size (r.apart.size j)).mpr h
  unfold bodyP at ok
  dsimp only at ok
  obtain ⟨_, _, _, owned, r, ok⟩ := Step.next r ok (by step_safe; exact ⟨trivial, trivial⟩)
  step_runs at owned
  obtain ⟨owned, same⟩ := owned
  rw [same] at r
  have owner : (x.acct 0).owner = x.pid := owned
  obtain ⟨w, _, _, hw, r, ok⟩ := Step.next r ok trivial
  step_runs at hw
  obtain ⟨hw, same⟩ := hw
  rw [same] at r
  subst hw
  obtain ⟨_, _, _, writes, r, ok⟩ := Step.next r ok trivial
  step_runs at writes
  obtain ⟨writes, same⟩ := writes
  rw [same] at r
  obtain ⟨amount, _, _, hamount, r, ok⟩ := Step.next r ok trivial
  step_runs at hamount
  obtain ⟨-, same⟩ := hamount
  rw [same] at r
  obtain ⟨old, _, _, hold, r, ok⟩ := Step.next r ok (fits 0 0 (by simpa using (show 0 + 8 ≤ (x.acct 0).data.size by omega)))
  step_runs at hold
  obtain ⟨-, same⟩ := hold
  rw [same] at r
  have at0 : 0 + 8 ≤ (x.acct 0).data.size := by omega
  obtain ⟨_, x1, _, booked, r, ok⟩ := Step.next r ok (by exact ⟨writes, owner, fun _ h => by
    rw [words_put, List.mem_singleton] at h; subst h; exact at0⟩)
  change x1 = setWord x 0 0 (old + amount) at booked
  have size1 : ∀ j, (x1.acct j).data.size = (x.acct j).data.size := fun j => by rw [booked, setWord_size]
  have fits1 : ∀ (j : Fin 4) (o : UInt64), o.toNat + 8 ≤ (x.acct j).data.size → Fits x1 j o 8 := fun j o h => by
    rw [booked, Fits_setWord]; exact fits j o h
  obtain ⟨new, _, _, hnew, r, ok⟩ := Step.next r ok (fits1 0 0 (by simpa using at0))
  step_runs at hnew
  obtain ⟨hnew, same⟩ := hnew
  rw [same] at r
  obtain ⟨cap, _, _, hcap, r, ok⟩ := Step.next r ok (fits1 1 0 (by simpa using (show 0 + 8 ≤ (x.acct 1).data.size by omega)))
  step_runs at hcap
  obtain ⟨hcap, same⟩ := hcap
  rw [same] at r
  obtain ⟨bonus, x2, _, early, r, ok⟩ := Step.next r ok (fun _ => fits1 1 8 (by simpa using room1))
  have unchanged : x2 = x1 := by
    change (if _ then _ else _) at early
    split at early <;> exact early.2
  subst x2
  have ne : (1 : Fin 4) ≠ 0 := by decide
  have was : new = old + amount := by
    rw [← hnew, booked, setWord_acct_same]; exact readU64_patch_self _ _ _ at0
  have capped : cap = byteArrayReadU64 (x.acct 1).data 0 := by
    rw [← hcap, booked, setWord_acct_ne _ _ _ _ _ ne]
  have other : x1.acct 1 = x.acct 1 := by rw [booked, setWord_acct_ne _ _ _ _ _ ne]
  have writes1 : x1.writable 0 = true := by rw [booked]; exact writes
  have owner1 : (x1.acct 0).owner = x1.pid := by rw [booked, setWord_owner]; exact owner
  split at ok
  next over =>
    obtain ⟨_, x3, _, held, r, ok⟩ := Step.next r ok (by exact ⟨writes1, owner1, fun _ h => by
      rw [words_put, List.mem_singleton] at h; subst h; rw [size1]; exact at0⟩)
    change x3 = setWord x1 0 0 cap at held
    have size3 : (x3.acct 0).data.size = (x.acct 0).data.size := by rw [held, setWord_size, size1]
    obtain ⟨x4, last, r⟩ := Sound.use (Meaning.sound (m := _)) r
      (by exact ⟨by rw [held]; exact writes1, by rw [held, setWord_owner]; exact owner1, fun _ h => by
        rw [words_put, List.mem_singleton] at h; subst h; rw [size3]; simpa using (show 8 + 8 ≤ (x.acct 0).data.size by omega)⟩) ok
    change x4 = setWord x3 0 8 bonus at last
    have word0 : byteArrayReadU64 (x4.acct 0).data 0 = cap := by
      rw [last, setWord_acct_same, readU64_patch_ne _ 8 0 _ (by omega) (by rw [held, setWord_size, size1]; exact at0),
        held, setWord_acct_same]
      exact readU64_patch_self _ _ _ (by rw [size1]; exact at0)
    refine ⟨x4, r, by rw [word0, capped]; exact UInt64.le_refl _, ?_⟩
    rw [last, setWord_acct_ne _ _ _ _ _ ne, held, setWord_acct_ne _ _ _ _ _ ne, other]
  next under =>
    obtain ⟨x4, last, r⟩ := Sound.use (Meaning.sound (m := _)) r
      (by exact ⟨writes1, owner1, fun _ h => by
        rw [words_put, List.mem_singleton] at h; subst h; rw [size1]; simpa using (show 8 + 8 ≤ (x.acct 0).data.size by omega)⟩) ok
    change x4 = setWord x1 0 8 bonus at last
    have word0 : byteArrayReadU64 (x4.acct 0).data 0 = new := by
      rw [last, setWord_acct_same, readU64_patch_ne _ 8 0 _ (by omega) (by rw [size1]; exact at0), hnew]
    refine ⟨x4, r, by rw [word0, ← capped]; exact UInt64.not_lt.mp under, ?_⟩
    rw [last, setWord_acct_ne _ _ _ _ _ ne, other]

/-- The hypothesis of `total_within_cap` holds for the state the serializer produces. -/
example {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : ConstructiveChainAuto.LocalTxSetup c ms sg ix pid) (index : Fin 4 → Fin ms.length)
    (distinct : ∀ i j, i ≠ j → index i ≠ index j) (sp : UInt64) (len : 16 ≤ ix.size) :
    Rel 16 (cursor S index) (inputs c ms sg ix pid index) { S.slots.sPre with stackSp := sp } :=
  Rel.entry S index distinct sp len

end LeanSVM.Verify.StepSoundTest
