import LeanSVM.Svm.Spec
import LeanSVM.Svm.Chain
import LeanSVM.Svm.Checker
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Svm.CheckerTest

Self-contained positive and negative tests for `LeanSVM.Svm.Checker` (`lean-svm#124` / `#247`):
1. Positive `#audit_check` on a non-vacuous `GoodProg` (`Impl`, `Audit`, `Proofs.audit_complete`).
2. Negative test proving `walkReach` catches a proof from `<Prog>.Proofs.*` embedded inside an
   `<Prog>.Audit.*` definition body (`#247` §4.2) as well as a `<Prog>.Verify.*` leak.
3. Hygiene and axiom audit of `LeanSVM.Svm.Spec` via `LeanSVM.Verify.Hygiene.auditNamespace`.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerTest

open Lean Lean.Elab.Command
open LeanSVM.Svm

/-! ### 1. Positive Test (`GoodProg`) -/

namespace GoodProg

def Impl.bumpHandler : H :=
  { checks := [(.nAccsGe 1, 1), (.le (.lit 8) (.dlen 0), 2)]
    effs := [.put 0 0 8 (.lit 1)] }

def Impl.dispatch (Wd : World) (ix : Ix) (db : Db) : Except Nat Db :=
  run Wd Impl.bumpHandler ix db

def Audit.BumpWritesOne (Wd : World) (ix : Ix) (db post : Db) : Prop :=
  Impl.dispatch Wd ix db = .ok post → u64At (post (ix.key 0)) 0 = 1

def Audit.BumpWritesOneNV : Prop :=
  ∃ (Wd : World) (ix : Ix) (db post : Db),
    Impl.dispatch Wd ix db = .ok post ∧ u64At (post (ix.key 0)) 0 = 1

def Audit.AllPromises : Prop :=
  (∀ Wd ix db post, Audit.BumpWritesOne Wd ix db post) ∧ Audit.BumpWritesOneNV

theorem Proofs.bump_writes_one (Wd : World) (ix : Ix) (db post : Db) :
    Audit.BumpWritesOne Wd ix db post := by
  intro hOk
  simp only [Impl.dispatch, Impl.bumpHandler, run] at hOk
  cases hFail : firstFail ix db [(.nAccsGe 1, 1), (.le (.lit 8) (.dlen 0), 2)] with
  | some e =>
    rw [hFail] at hOk
    cases hOk
  | none =>
    rw [hFail] at hOk
    have hEq : applyE ix db [.put 0 0 8 (.lit 1)] db = post := by
      injection hOk
    subst hEq
    have hChecks := (firstFail_none_iff ix db _).mp hFail
    have hLenBool : evalC ix db (.le (.lit 8) (.dlen 0)) = true := by
      exact hChecks (.le (.lit 8) (.dlen 0), 2) (by simp)
    have hLen : 8 ≤ (db (ix.key 0)).data.size := by
      simp only [evalC, eval] at hLenBool
      exact of_decide_eq_true hLenBool
    simp only [applyE, ap1, u64At, upd_same, eval]
    have hRd := rd_wr_same (db (ix.key 0)).data 0 8 1 (by omega)
    simpa using hRd

theorem Proofs.bump_writes_one_nv : Audit.BumpWritesOneNV := by
  let Wd : World := fun _ => ⟨fun _ db => .ok db, fun _ _ _ h => by
    injection h with hEq
    subst hEq
    intro k
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hNe => absurd rfl hNe⟩⟩
  let k0 : Key := keyOf 7
  let ix : Ix :=
    { prog := keyOf 1
      keys := #[k0]
      signer := #[true]
      writable := #[true]
      data := ByteArray.empty
      slot := 1 }
  let db : Db := fun _ => ⟨keyOf 1, 0, ⟨Array.replicate 8 0⟩⟩
  let post : Db := applyE ix db [.put 0 0 8 (.lit 1)] db
  have hOk : Impl.dispatch Wd ix db = .ok post := by
    rfl
  exact ⟨Wd, ix, db, post, hOk, Proofs.bump_writes_one Wd ix db post hOk⟩

theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Proofs.bump_writes_one, Proofs.bump_writes_one_nv⟩

end GoodProg

#audit_check LeanSVM.Svm.CheckerTest.GoodProg

/-! ### 2. Negative Test: Proof Embedded Inside an `Audit` Definition Body (`#247` §4.2) -/

namespace BadProg

theorem Proofs.secretProof : 1 + 1 = 2 := rfl

def Verify.leakedHelper : Nat := 7

def Audit.leakyDef : Nat :=
  let _ : 1 + 1 = 2 := Proofs.secretProof
  42

def Audit.verifyLeakyDef : Nat :=
  Verify.leakedHelper

def Audit.sdkVerifyLeak : String → Lean.MetaM Unit :=
  fun s => LeanSVM.Verify.Hygiene.auditNamespace s

def Audit.specAllowed (a : Acct) : Nat :=
  u64At a 0

theorem Audit.cleanThm : 1 + 1 = 2 :=
  Proofs.secretProof

end BadProg

#eval show CommandElabM Unit from do
  let env ← getEnv
  let pfx := `LeanSVM.Svm.CheckerTest.BadProg
  let leakyDef := `LeanSVM.Svm.CheckerTest.BadProg.Audit.leakyDef
  let secretProof := `LeanSVM.Svm.CheckerTest.BadProg.Proofs.secretProof
  let verifyLeaky := `LeanSVM.Svm.CheckerTest.BadProg.Audit.verifyLeakyDef
  let leakedHelper := `LeanSVM.Svm.CheckerTest.BadProg.Verify.leakedHelper
  let sdkLeak := `LeanSVM.Svm.CheckerTest.BadProg.Audit.sdkVerifyLeak
  let sdkVerify := `LeanSVM.Verify.Hygiene.auditNamespace
  let specOk := `LeanSVM.Svm.CheckerTest.BadProg.Audit.specAllowed
  let cleanThm := `LeanSVM.Svm.CheckerTest.BadProg.Audit.cleanThm
  let (_, bad1) := LeanSVM.Svm.Checker.walkReach env pfx [leakyDef] false
  unless bad1.any (fun (a, b) => a == leakyDef && b == secretProof) do
    throwError s!"Negative test FAILED: walkReach did not catch {leakyDef} -> {secretProof}"
  let (_, bad2) := LeanSVM.Svm.Checker.walkReach env pfx [verifyLeaky] false
  unless bad2.any (fun (a, b) => a == verifyLeaky && b == leakedHelper) do
    throwError s!"Negative test FAILED: walkReach did not catch {verifyLeaky} -> {leakedHelper}"
  let (_, bad3) := LeanSVM.Svm.Checker.walkReach env pfx [sdkLeak] false
  unless bad3.any (fun (a, b) => a == sdkLeak && b == sdkVerify) do
    throwError s!"Negative test FAILED: walkReach did not catch imported {sdkLeak} -> {sdkVerify}"
  let (reachSpec, bad4) := LeanSVM.Svm.Checker.walkReach env pfx [specOk] false
  unless bad4.isEmpty && reachSpec.contains `LeanSVM.Svm.u64At do
    throwError s!"Negative test FAILED: allowed Svm.Spec constant rejected or missed: {bad4}"
  let (_, bad5) := LeanSVM.Svm.Checker.walkReach env pfx [cleanThm] false
  unless bad5.isEmpty do
    throwError s!"Negative test FAILED: clean theorem proof body falsely flagged: {bad5}"

/-! ### 3. Axiom and Statement-Hygiene Audit of `LeanSVM.Svm.Spec` -/

#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.")

end LeanSVM.Svm.CheckerTest
