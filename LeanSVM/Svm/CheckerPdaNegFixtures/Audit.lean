import LeanSVM.Svm.CheckerPdaFixtures.Impl
import LeanSVM.Verify.DslPdaFind
import LeanSVM.Verify.DslPdaGivenBump
import LeanSVM.Verify.DslPdaSigner
import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.HandlerForm

/-!
# LeanSVM.Svm.CheckerPdaNegFixtures.Audit

Negative fixture: what a program must not use. The modules `DslPdaFind`, `DslPdaExtSpec`, `DslPdaExtCore` and
`DslPdaGivenBump` are not on the audited declaration surface, so the audit check must reject each definition here.
`PdaSigner` is on the surface, but a program must not get one without a check.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPdaNegFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Svm.CheckerPdaFixtures.Impl

/-- The address search without its bounds check. -/
def usesUncheckedSearch (p : Query.Cursor (Fin 3)) (s : SvmState) : Prop :=
  ∃ t, voteRecord.toPdaSeeds.findUnchecked p 0 s = .ok 0 t

/-- The seed table without its bounds check. -/
def usesUncheckedTable (p : Query.Cursor (Fin 3)) (s : SvmState) : Prop :=
  ∃ t, voteRecord.toPdaSeeds.writeTable p id 0 s = .ok 0 t

/-- A bump read without its bounds check. -/
def usesUncheckedBump (p : Query.Cursor (Fin 3)) (s : SvmState) : Prop :=
  ∃ t, (PdaBump.field 1 8).read p s = .ok 0 t

/-- A check with any bump, and no condition on the account that holds it. -/
def usesGivenBump (x : Query.Inputs (Fin 3)) : Prop :=
  (voteRecord.withBump (.field 1 8)).gate.matchesPda x = true

/-- `withBump` itself, without the gate. -/
def usesWithBump (x : Query.Inputs (Fin 3)) : Prop :=
  (voteRecord.withBump (.field 1 8)).expected.get x = x.key 1

/-- A signer without a check, for a bump of the author's choice. -/
def forgedSigner : PdaSigner (Fin 3) := by
  constructor
  · exact voteRecord.toPdaSeeds
  · exact 254

def usesForgedSigner : Prop := forgedSigner.bump = 254

/-- The handler of `Handler.entryPda` without the check in front of it. -/
def usesHandlerWithoutCheck (input : Ptr) (s t : SvmState) : Prop :=
  Handler.entry (fun now => { openVote forgedSigner now with }) (Pure.pure 0) Err.invalidAccountData input s = .ok () t

/-- The signer for theorems, on inputs that no check has seen. -/
def usesSignerOfInputs (x : Query.Inputs (Fin 3)) : Prop := (voteRecord.gate.signer x).bump = 254

/-- The signed call and the close of `signedClosesEntry`, put together by hand without the address check. -/
noncomputable def closesWithoutCheck (x : Query.Inputs (Fin 3))
    (call : DslBoundCpiExt.BoundCpiSpecExt (Fin 3) Unit Unit) (p : Query.Cursor (Fin 3)) : SolanaM Unit :=
  call.toAfterSigned (voteRecord.gate.signer x) () 0 () p >>= fun _ => Handler.closeTo (p.slot 1) (p.slot 2)

end LeanSVM.Svm.CheckerPdaNegFixtures.Audit
