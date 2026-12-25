import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.TransactionStepCpi

/-!
# A step with an assumption about its calls

`EntryStep` lets every instruction of the program have any `cpi` handler and list of linked programs that obey the
rules, and does not say which. `EntryStepWhere` is the same step with a premise on them, such as that a certain
program is deployed (`Deployed`).

What is assumed with it: something about the calls that OUR program makes, in its own instructions. What is not:
instructions of other programs are as free as in `EntryStep`, and whoever calls our program from outside is a
separate step (`.other`) that nothing here speaks of.

The premises of `EntryStep.ours` are copied here (naming them in one structure would change every proof that takes
that constructor apart). `entryStepWhere_true` keeps the copy honest: with nothing assumed it is `EntryStep`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- `EntryStep`, where an instruction of the program also satisfies `good` for the handler of its calls and the list
of linked programs. -/
def EntryStepWhere (d : Deployment) (good : VerifyCpiHandler → List (List UInt8) → Prop) (c : Chain) (e : TxEntry)
    (c' : Chain) : Prop :=
  match e with
  | .ours accounts signers data calls => ∃ cpi linked returns post,
      good cpi linked ∧ CpiPolicyNested d.progId cpi ∧
      ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns signers ∧ AgaveTxBounds c accounts signers data ∧
      PinnedUnlinked linked ∧
      d.entrypoint ACC_MEM_LO { serializeTxWithCpi c accounts signers data d.progId cpi with
        linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post ∧
      post.cpiCalls = calls ∧ c' = commitIx c accounts signers post ∧ EndAccepted c accounts signers d.progId post
  | .other p => EntryStep d c (.other p) c'

variable {d : Deployment} {good : VerifyCpiHandler → List (List UInt8) → Prop} {c c' : Chain}

theorem EntryStepWhere.step {e : TxEntry} (run : EntryStepWhere d good c e c') : EntryStep d c e c' := by
  match e, run with
  | .ours _ _ _ _, ⟨_, _, _, _, _, policy, signed, bounds, unlinked, ok, recorded, after, accepted⟩ =>
    subst after
    exact .ours policy signed bounds unlinked ok recorded accepted
  | .other _, run => exact run

/-- With nothing assumed it is `EntryStep`. -/
theorem entryStepWhere_true {e : TxEntry} : EntryStepWhere d (fun _ _ => True) c e c' ↔ EntryStep d c e c' := by
  refine ⟨EntryStepWhere.step, fun run => ?_⟩
  cases run with
  | ours policy signed bounds unlinked ok recorded accepted =>
    exact ⟨_, _, _, _, trivial, policy, signed, bounds, unlinked, ok, recorded, rfl, accepted⟩
  | other notOurs rules sameClock => exact .other notOurs rules sameClock

/-- An instruction of the program, in the form that `accepted_all` and `accepted_signed_all` take. -/
theorem EntryStepWhere.ranLinked {accounts : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (run : EntryStepWhere d good c (.ours accounts signers data calls) c') :
    ∃ cpi linked, good cpi linked ∧ AgaveTxBounds c accounts signers data ∧
      RanLinked linked cpi d.entrypoint c accounts signers data d.progId c' calls := by
  obtain ⟨cpi, linked, returns, post, holds, policy, -, bounds, unlinked, ok, recorded, after, -⟩ := run
  exact ⟨cpi, linked, holds, bounds,
    ⟨{ serializeTxWithCpi c accounts signers data d.progId cpi with
        linkedCalleeProgs := linked, cpiReturnDataHandler := returns }, post,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, ok, after, recorded⟩⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.EntryStepWhere."

end LeanSVM.Verify
