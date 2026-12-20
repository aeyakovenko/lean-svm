import LeanSVM.Svm.Spec
import LeanSVM.Svm.Chain
import LeanSVM.Svm.Checker
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Svm.CheckerTest

Self-contained positive and negative end-to-end tests for `LeanSVM.Svm.{Spec,Chain,Checker}`
(`lean-svm#124` / `#247`):
1. Positive `collectAuditReport` on non-vacuous `GoodProg` (structural pairing) and `GoodRegProg`
   (explicit `Audit.promiseWitnesses` registry), plus strict `allowInMemory = false` provenance check.
2. End-to-end negative `collectAuditErrors` tests covering:
   - proof-inside-def leak (`Audit.leakyDef -> Proofs.secretProof`) and `Verify` leaks
   - missing / cross-namespace witness, shared witness in registry, unrecognized `AllPromises` head
   - wrong `audit_complete` type
   - forbidden `AllPromises` provenance (living outside `Audit`)
   - exact SDK import allowlist (rejecting `LeanSVM.Svm.Decl.*` / `LeanSVM.Svm.Chain.*` wildcards)
3. `sub64` wrapping arithmetic and `codeMask` mixed code/comment line tests.
4. Hygiene and axiom audit of `LeanSVM.Svm.` via `LeanSVM.Verify.Hygiene.auditNamespace`.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerTest

open Lean Lean.Elab.Command
open LeanSVM.Svm
open LeanSVM.Svm.Checker

/-! ### 1. Positive Test (`GoodProg` and `GoodRegProg`) -/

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

namespace GoodRegProg

def Audit.SafeProp : Prop := ∀ n : Nat, n = n
def Audit.SafeExample : Prop := ∃ n : Nat, n = 0
def Audit.AllPromises : Prop := Audit.SafeProp ∧ Audit.SafeExample
def Audit.promiseWitnesses : List (Name × Name) :=
  [(`LeanSVM.Svm.CheckerTest.GoodRegProg.Audit.SafeProp,
    `LeanSVM.Svm.CheckerTest.GoodRegProg.Audit.SafeExample)]
theorem Proofs.audit_complete : Audit.AllPromises := ⟨fun _ => rfl, ⟨0, rfl⟩⟩

end GoodRegProg

/-! ### 2. Negative Test Fixtures -/

namespace BadLeakProg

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

def Audit.OkProp : Prop := ∀ n : Nat, n + 0 = n
def Audit.OkPropNV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.OkProp ∧ Audit.OkPropNV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, ⟨1, rfl⟩⟩

end BadLeakProg

namespace BadMissingWitProg

def Audit.SubA.P : Prop := ∀ n : Nat, n + 0 = n
def Audit.SubB.P : Prop := ∀ n : Nat, 0 + n = n
def Audit.SubA.PNV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.SubA.P ∧ Audit.SubB.P ∧ Audit.SubA.PNV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, Nat.zero_add, ⟨1, rfl⟩⟩

end BadMissingWitProg

namespace BadSharedWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P2 : Prop := ∀ n : Nat, 0 + n = n
def Audit.SharedNV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P2 ∧ Audit.SharedNV
def Audit.promiseWitnesses : List (Name × Name) :=
  [(`LeanSVM.Svm.CheckerTest.BadSharedWitProg.Audit.P1,
    `LeanSVM.Svm.CheckerTest.BadSharedWitProg.Audit.SharedNV),
   (`LeanSVM.Svm.CheckerTest.BadSharedWitProg.Audit.P2,
    `LeanSVM.Svm.CheckerTest.BadSharedWitProg.Audit.SharedNV)]
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, Nat.zero_add, ⟨1, rfl⟩⟩

end BadSharedWitProg

namespace BadHeadProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := ((fun x : Prop => x) Audit.P1) ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, ⟨1, rfl⟩⟩

end BadHeadProg

namespace BadTypeProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : 1 + 1 = 2 := rfl

end BadTypeProg

/-! ### 3. End-to-End `collectAuditErrors` & Unit Assertions -/

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def hasErr (errs : List String) (needle : String) : Bool :=
  errs.any fun e => hasSubstr e needle

#eval show CommandElabM Unit from do
  let env ← getEnv
  -- (a) Positive `GoodProg` (in-memory single-file mode): 0 errors, real SvmAud count
  let goodPfx := `LeanSVM.Svm.CheckerTest.GoodProg
  let repGood ← collectAuditReport goodPfx true
  unless repGood.errors.isEmpty do
    throwError s!"Positive GoodProg FAILED with errors: {repGood.errors}"
  unless repGood.svmAudLoc > 0 && repGood.numPromises == 1 && repGood.numWitnesses == 1 do
    throwError s!"Positive GoodProg surface mismatch: {repGood.summary}"
  -- (b) Strict provenance check (`allowInMemory = false`): rejects `AllPromises` outside `Audit`
  let strictErrs ← collectAuditErrors goodPfx false
  unless hasErr strictErrs "PROVENANCE RULE" && strictErrs.length == 1 do
    throwError s!"Strict provenance test FAILED: expected 1 PROVENANCE RULE, got {strictErrs}"
  if isAuditOrigin env goodPfx `LeanSVM.Svm.u64At true then
    throwError "Strict provenance test FAILED: imported Svm.Spec constant accepted as Audit origin"
  -- (c) Positive `GoodRegProg` (explicit `promiseWitnesses` registry)
  let repReg ← collectAuditReport `LeanSVM.Svm.CheckerTest.GoodRegProg true
  unless repReg.errors.isEmpty && repReg.numPromises == 1 && repReg.numWitnesses == 1 do
    throwError s!"Positive GoodRegProg FAILED: {repReg.errors} / {repReg.summary}"
  -- (d) Negative: proof-inside-def leak + local `Verify` leak + SDK `LeanSVM.Verify.*` leak
  let leakPfx := `LeanSVM.Svm.CheckerTest.BadLeakProg
  let leakErrs ← collectAuditErrors leakPfx true
  unless hasErr leakErrs "Audit.leakyDef reaches forbidden constant" do
    throwError s!"Negative proof-in-def test FAILED: {leakErrs}"
  unless hasErr leakErrs "Audit.verifyLeakyDef reaches forbidden constant" do
    throwError s!"Negative local Verify test FAILED: {leakErrs}"
  unless hasErr leakErrs "Audit.sdkVerifyLeak reaches forbidden constant" do
    throwError s!"Negative SDK Verify test FAILED: {leakErrs}"
  if hasErr leakErrs "Audit.specAllowed" || hasErr leakErrs "Audit.cleanThm" then
    throwError s!"Negative leak test falsely flagged clean decl: {leakErrs}"
  -- (e) Negative: missing / cross-namespace witness (`SubB.P` cannot match `SubA.PNV`)
  let missErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadMissingWitProg true
  unless hasErr missErrs "SubB.P" && hasErr missErrs "WITNESS RULE" do
    throwError s!"Negative cross-namespace witness test FAILED: {missErrs}"
  -- (f) Negative: shared witness in explicit `promiseWitnesses` registry
  let sharedErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadSharedWitProg true
  unless hasErr sharedErrs "shared by multiple promises" do
    throwError s!"Negative shared witness test FAILED: {sharedErrs}"
  -- (g) Negative: unrecognized expression head in `AllPromises`
  let headErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadHeadProg true
  unless hasErr headErrs "unrecognized conjunct head" do
    throwError s!"Negative unrecognized head test FAILED: {headErrs}"
  -- (h) Negative: wrong `audit_complete` type
  let typeErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadTypeProg true
  unless hasErr typeErrs "does not have type" do
    throwError s!"Negative wrong audit_complete type test FAILED: {typeErrs}"
  -- (i) Exact SDK import allowlist (rejects wildcard descendants)
  let p := `DemoProg
  unless isAllowedImport p "Impl" `LeanSVM.Svm.Spec &&
         isAllowedImport p "Impl" `LeanSVM.Svm.Decl &&
         !isAllowedImport p "Impl" `LeanSVM.Svm.Chain &&
         !isAllowedImport p "Impl" `LeanSVM.Svm.Decl.Evil &&
         !isAllowedImport p "Impl" `LeanSVM.Svm.Spec.Evil &&
         !isAllowedImport p "Impl" `LeanSVM.Svm.Checker &&
         isAllowedImport p "Audit" `LeanSVM.Svm.Spec &&
         isAllowedImport p "Audit" `LeanSVM.Svm.Decl &&
         isAllowedImport p "Audit" `LeanSVM.Svm.Chain &&
         !isAllowedImport p "Audit" `LeanSVM.Svm.Chain.Evil &&
         !isAllowedImport p "Audit" `LeanSVM.Svm.Decl.Evil &&
         !isAllowedImport p "Audit" `LeanSVM.Svm.Checker &&
         !isAllowedImport p "Audit" `LeanSVM.Verify.Hygiene do
    throwError "Exact SDK allowlist test FAILED"
  -- (j) `sub64` wrap-around check
  unless sub64 0 (W64 + 1) == W64 - 1 &&
         sub64 (W64 + 5) (W64 + 2) == 3 &&
         sub64 2 5 == W64 - 3 do
    throwError "sub64 wrap-around test FAILED"
  -- (k) `codeMask` mixed code/comment line test
  let sample := String.intercalate "\n" [
    "",
    "  -- line comment",
    "def a := 1 -- trailing comment",
    "/- single-line block comment -/",
    "/- inline comment -/ def b := 2",
    "def c := 3 /- opens block",
    "  still inside block comment",
    "  closes block -/",
    "  /- open",
    "  closes block -/ def e := 4",
    "  /- nested /- inner -/ outer -/",
    "  /- lead -/ def d := \"/- string literal\" -- end"
  ]
  let expected : Array Bool :=
    #[false, false, true, false, true, true, false, false, false, true, false, true]
  let got := codeMask sample
  unless got == expected do
    throwError s!"codeMask test FAILED: got {got}, expected {expected}"

/-! ### 4. Axiom and Statement-Hygiene Audit of `LeanSVM.Svm.` -/

#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.")

end LeanSVM.Svm.CheckerTest
