import LeanSVM.Verify.StepHandler

/-!
# A step loop whose body writes outside its table has no `Refines` (lean-svm#188)

`Loop.body` is hand-written code, and `ran` and `works` of a loop ask for `Loop.Refines`. `Refines` says that a step
changes no byte outside the table, so nothing is promised through this form about a body that does.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepHandlerTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.StepHandler

/-- One step that stores a byte into the instruction data and says that the table stays as it was. -/
def bad : StepHandler.Loop 1 Unit :=
  { table := 0
    count := fun _ => 1
    step := fun _ _ _ table => .ok table
    body := fun _ _ ix _ => storeU8 ix 0 1 }

theorem bad_does_not_refine : ¬ bad.Refines := by
  intro refines
  let account : ChainAcct := ⟨Pubkey.zero, Pubkey.zero, 0, ByteArray.empty, false⟩
  let x : Inputs (Fin 1) :=
    { key := fun _ => Pubkey.zero, acct := fun _ => account, writable := fun _ => true, signer := fun _ => false,
      ix := ByteArray.mk #[0], pid := Pubkey.zero }
  let p : Query.Cursor (Fin 1) := Cursor.fixed (fun _ => default) ⟨0x400000000, 1⟩ 0
  let s : SvmState := { mem := fun _ => 0 }
  have ready : Ready x bad.table p ByteArray.empty s :=
    { size := rfl, holds := rfl, room := by decide, ix := by decide, ixRoom := by decide, len := rfl }
  have runs := refines () x p 0 trivial (by decide) _ s ready
  obtain ⟨post, ran, stepped⟩ := runs
  have stored : post = s.writeU8 (p.ix.ptr + 0) 1 := by
    change SvmStep.ok () (s.writeU8 (p.ix.ptr + 0) 1) = SvmStep.ok () post at ran
    exact (SvmStep.ok.inj ran).2.symm
  have same := stepped.rest 0x400000000 (by decide) (fun inside => by
    obtain ⟨low, high⟩ := inside
    change _ < _ + 0 at high
    omega)
  rw [stored] at same
  revert same
  decide

end LeanSVM.Verify.StepHandlerTest
