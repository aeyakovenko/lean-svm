import LeanSVM.Svm.Spec
import LeanSVM.Program
import LeanSVM.Svm.WitnessKit
import LeanSVM.Svm.Chain
import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerNegFixtures
import LeanSVM.Svm.CheckerPosFixtures.DeployedProg
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.CryptoPda
import LeanSVM.Compiler.ExecutionContract

/-!
# LeanSVM.Svm.CheckerTest

Self-contained positive and negative end-to-end tests for `LeanSVM.Svm.{Spec,Chain,Checker}`
(`lean-svm#124` / `#247`):
1. Positive `collectAuditReport` on non-vacuous `GoodProg` (structural pairing) and `GoodRegProg`
   (explicit `Audit.promiseWitnesses` registry), plus strict `allowInMemory = false` provenance check.
2. End-to-end negative `collectAuditErrors` tests covering:
   - real imported-module `Audit` def leaking an imported `Proofs` theorem (`CheckerNegFixtures`)
   - proof-inside-def leak (`Audit.leakyDef -> Proofs.secretProof`) and `Verify` leaks
   - missing / cross-namespace / surplus witnesses, shared witness & duplicate conjuncts in registry,
     unrecognized `AllPromises` head, trivial `True` / vacuous `False →` / non-existential witnesses
   - wrong `audit_complete` type
   - forbidden `AllPromises` provenance (living outside `Audit`)
   - exact SDK import allowlist & optional extra allowed modules (rejecting Proofs/Verify/wildcards)
3. `sub64` wrapping arithmetic, multiline string `codeMask`, and out-of-range `sumAuditedRanges`.
4. Hygiene and axiom audit of `LeanSVM.Svm.` via `LeanSVM.Verify.Hygiene.auditNamespace`.
-/

set_option autoImplicit false

namespace LeanSVMCheckerNeg

namespace BadTautEqWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n = n
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, ⟨0, rfl⟩⟩

end BadTautEqWitProg

namespace BadIdTautWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n = id n
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, ⟨0, rfl⟩⟩

end BadIdTautWitProg

namespace BadFalseBinderWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, (n = 1) → (∃ _ : False, 1 = 2)
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, ⟨0, fun h => by cases h⟩⟩

end BadFalseBinderWitProg

namespace FakeAuditProg

def Audit.P1 : Prop := ∀ x : Nat, x ≠ x → False
def Audit.P1NV : Prop := ∃ n : Nat, True ∨ (n = 999 ∧ False)
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ h => h rfl, ⟨0, Or.inl trivial⟩⟩

end FakeAuditProg

namespace BadReflLeWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P2 : Prop := ∀ n : UInt64, n = n
def Audit.P1NV : Prop := ∃ n : Nat, n ≤ n
def Audit.P2NV : Prop := ∃ n : UInt64, n ≤ n
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P2 ∧ Audit.P1NV ∧ Audit.P2NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Nat.add_zero, fun _ => rfl, ⟨0, Nat.le_refl 0⟩, ⟨0, by decide⟩⟩

end BadReflLeWitProg

namespace BadOrTrueRightWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, (n = 0) ∨ True
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, ⟨0, Or.inr trivial⟩⟩

end BadOrTrueRightWitProg

namespace BadDirectCpiAuditProg

def Audit.P1 : Prop := LeanSVM.CPI.TOKEN_2022_W0 = LeanSVM.CPI.TOKEN_2022_W0
def Audit.P1NV : Prop := ∃ n : UInt64, n = LeanSVM.CPI.TOKEN_2022_W0
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨rfl, ⟨LeanSVM.CPI.TOKEN_2022_W0, rfl⟩⟩

end BadDirectCpiAuditProg

namespace BadDirectQueryByteAuditProg

def Audit.P1 : Prop :=
  ∀ u : LeanSVM.Verify.Query.ByteUpdate Unit Unit, u.offset = u.offset
def Audit.P1NV : Prop :=
  ∃ u : LeanSVM.Verify.Query.ByteUpdate Unit Unit, u.offset = 0
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ => rfl, ⟨LeanSVM.Svm.CheckerPosFixtures.DeployedProg.dummyUpdate, rfl⟩⟩

end BadDirectQueryByteAuditProg

namespace GoodDeployedProg

def Audit.UsesDeployed : Prop :=
  ∀ key : UInt64,
    LeanSVM.Svm.CheckerPosFixtures.DeployedProg.runCheck key =
      LeanSVM.Svm.CheckerPosFixtures.DeployedProg.runCheck key
def Audit.UsesDeployedNV : Prop :=
  ∃ tag : UInt64, tag = LeanSVM.Svm.CheckerPosFixtures.DeployedProg.deployedTag
def Audit.AllPromises : Prop := Audit.UsesDeployed ∧ Audit.UsesDeployedNV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ => rfl, ⟨LeanSVM.Svm.CheckerPosFixtures.DeployedProg.deployedTag, rfl⟩⟩

end GoodDeployedProg

end LeanSVMCheckerNeg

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

namespace GoodWitnessedProg

def Impl.noopStep (_ : Ix) (db : Db) : Except Nat Db := .ok db

def Audit.NoopPreserves (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.noopStep db post → (db p).owner = p → (post p).owner = p

def Audit.NoopPreservesNV : Prop :=
  LeanSVM.Svm.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.noopStep x.2.2.1 x.2.2.2)
    (fun x => (x.2.2.1 x.2.1).owner = x.2.1 → (x.2.2.2 x.2.1).owner = x.2.1)
    (fun x => x.2.1 ≠ 0)

def Audit.DeclSurfaceOk : Prop :=
  ∀ s : LeanSVM.Verify.VerifiedHandler.AccountSpec Unit, s.minSize = s.minSize

def Audit.DeclSurfaceOkNV : Prop :=
  ∃ s : LeanSVM.Verify.VerifiedHandler.AccountSpec Unit, s.minSize = 0

def Audit.PosStep : Prop := ∀ n : Nat, 1 ≤ n → 0 < n

def Audit.PosStepNV : Prop :=
  LeanSVM.Svm.Witnessed (fun n : Nat => 1 ≤ n) (fun n => 0 < n) (fun n => n = 1)

def Audit.SumPos (a b : Nat) : Prop := 1 ≤ a → 1 ≤ b → 0 < a + b

def Audit.SumPosNV : Prop :=
  LeanSVM.Svm.Witnessed
    (fun p : Nat × Nat => 1 ≤ p.1 ∧ 1 ≤ p.2)
    (fun p => 0 < p.1 + p.2)
    (fun p => p.1 = 1 ∧ p.2 = 1)

def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.NoopPreserves W p db post) ∧ Audit.NoopPreservesNV ∧
  Audit.DeclSurfaceOk ∧ Audit.DeclSurfaceOkNV ∧
  Audit.PosStep ∧ Audit.PosStepNV ∧
  (∀ a b, Audit.SumPos a b) ∧ Audit.SumPosNV

theorem Proofs.noop_preserves (W : World) (p : Key) (db post : Db) :
    Audit.NoopPreserves W p db post := by
  intro hR hOwn0
  exact LeanSVM.Svm.Reach.preserves_inv
    (Inv := fun d => (d p).owner = p)
    (fun _ d d' _ hOk hInv => by
      simp only [Impl.noopStep] at hOk
      injection hOk with hEq
      subst hEq
      exact hInv)
    (fun q ix d d' hNe hOk hInv => by
      have hRule := (W q).2 ix d d' hOk p
      have hNeQ : (d p).owner ≠ q := by
        rw [hInv]
        exact hNe.symm
      rw [(hRule.1 hNeQ).1, hInv])
    hR hOwn0

theorem Proofs.noop_preserves_nv : Audit.NoopPreservesNV := by
  let W : World := fun _ => ⟨fun _ db => .ok db, fun _ _ _ h => by
    injection h with hEq
    subst hEq
    intro k
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hNe => absurd rfl hNe⟩⟩
  let p : Key := keyOf 1
  let db : Db := fun _ => ⟨p, 0, ByteArray.empty⟩
  exact LeanSVM.Svm.Witnessed.of_promise
    (fun x hR => Proofs.noop_preserves x.1 x.2.1 x.2.2.1 x.2.2.2 hR)
    (W, p, db, db) (Reach.refl db) (by decide)

theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Proofs.noop_preserves, Proofs.noop_preserves_nv, fun _ => rfl, ⟨{}, rfl⟩,
    fun _ h => h,
    LeanSVM.Svm.Witnessed.of_promise (fun _ h => h) 1 (Nat.le_refl 1) rfl,
    fun _ _ ha _ => Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _),
    LeanSVM.Svm.Witnessed.of_promise
      (fun _ h => Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _))
      (1, 1) ⟨Nat.le_refl 1, Nat.le_refl 1⟩ ⟨rfl, rfl⟩⟩

end GoodWitnessedProg

namespace GoodWitnessKitProg

def Impl.kMint : LeanSVM.Verify.Pubkey := ⟨1, 0, 0, 0⟩
def Impl.kOwner : LeanSVM.Verify.Pubkey := ⟨2, 0, 0, 0⟩
def Impl.kVault : LeanSVM.Verify.Pubkey := ⟨3, 0, 0, 0⟩

def Impl.splBuf (amt : UInt64) : ByteArray :=
  LeanSVM.Svm.WitnessKit.patchFieldList 165
    [(0, LeanSVM.Svm.WitnessKit.pubkeyToBytes Impl.kMint),
     (32, LeanSVM.Svm.WitnessKit.pubkeyToBytes Impl.kOwner),
     (64, LeanSVM.Svm.WitnessKit.u64ToLeBytes amt),
     (108, [1])]

def Impl.portfolioZero : ByteArray :=
  LeanSVM.Svm.WitnessKit.mkZeroBytes 976

def Impl.portfolioPatched : ByteArray :=
  LeanSVM.Svm.WitnessKit.patchFieldList 976
    [(0, LeanSVM.Svm.WitnessKit.u64ToLeBytes 0x1122334455667788),
     (968, LeanSVM.Svm.WitnessKit.u64ToLeBytes 999)]

def Impl.vaultAcct (amt : UInt64) : LeanSVM.Verify.ChainAcct :=
  ⟨Impl.kVault, LeanSVM.Verify.splTokenProgId, 2039280, Impl.splBuf amt, false⟩

def Impl.sampleChain (amt : UInt64) : LeanSVM.Verify.Chain :=
  LeanSVM.Svm.WitnessKit.mkChain [(Impl.kVault, Impl.vaultAcct amt)] 42

def Audit.VaultBufWellFormed (amt : UInt64) : Prop :=
  (Impl.splBuf amt).size = 165 ∧
  Impl.portfolioZero.size = 976 ∧
  Impl.portfolioPatched.size = 976 ∧
  LeanSVM.Verify.byteArrayRead Impl.portfolioPatched 0 = 0x88 ∧
  LeanSVM.Verify.byteArrayRead Impl.portfolioPatched 968 = 0xe7 ∧
  LeanSVM.Verify.byteArrayRead Impl.portfolioPatched 969 = 0x03 ∧
  LeanSVM.Verify.byteArrayRead Impl.portfolioPatched 500 = 0 ∧
  LeanSVM.Verify.byteArrayReadU64 Impl.portfolioPatched 968 = 999 ∧
  (Impl.sampleChain amt).accts Impl.kVault = some (Impl.vaultAcct amt) ∧
  (Impl.sampleChain amt).slot = 42

def Audit.VaultBufWellFormedNV : Prop :=
  ∃ amt : UInt64,
    amt = 500 ∧
    (Impl.splBuf amt).size = 165 ∧
    (Impl.vaultAcct amt).splAmount = 500 ∧
    (Impl.vaultAcct amt).splState = 1 ∧
    (Impl.sampleChain amt).accts Impl.kVault = some (Impl.vaultAcct amt)

def Audit.AllPromises : Prop :=
  (∀ amt, Audit.VaultBufWellFormed amt) ∧ Audit.VaultBufWellFormedNV

theorem Proofs.vault_buf_well_formed (amt : UInt64) : Audit.VaultBufWellFormed amt := by
  refine ⟨LeanSVM.Svm.WitnessKit.size_patchFieldList 165 _,
    LeanSVM.Svm.WitnessKit.size_mkZeroBytes 976,
    LeanSVM.Svm.WitnessKit.size_patchFieldList 976 _,
    ?_, ?_, ?_, ?_, ?_,
    LeanSVM.Svm.WitnessKit.mkChain_lookup_hit rfl, rfl⟩
  · simp only [Impl.portfolioPatched, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [Impl.portfolioPatched, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [Impl.portfolioPatched, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [Impl.portfolioPatched, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [Impl.portfolioPatched, LeanSVM.Verify.byteArrayReadU64,
      LeanSVM.Verify.byteArrayReadU32, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide

theorem Proofs.vault_buf_well_formed_nv : Audit.VaultBufWellFormedNV := by
  refine ⟨500, rfl, ?_, ?_, ?_, rfl⟩
  · exact LeanSVM.Svm.WitnessKit.size_patchFieldList 165 _
  · simp only [Impl.vaultAcct, Impl.splBuf, LeanSVM.Verify.ChainAcct.splAmount,
      LeanSVM.Verify.byteArrayReadU64, LeanSVM.Verify.byteArrayReadU32,
      LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [Impl.vaultAcct, Impl.splBuf, LeanSVM.Verify.ChainAcct.splState,
      LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide

theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Proofs.vault_buf_well_formed, Proofs.vault_buf_well_formed_nv⟩

end GoodWitnessKitProg

private theorem witnessKit_step_helpers_ok :
    LeanSVM.Verify.HandlerContract.Contract.succeeded (.ok () LeanSVM.SvmState.empty) = true ∧
    LeanSVM.Verify.HandlerContract.Contract.succeeded (.err 1 LeanSVM.SvmState.empty) = false :=
  ⟨LeanSVM.Svm.WitnessKit.succeeded_of_run rfl, LeanSVM.Svm.WitnessKit.failed_of_run rfl⟩

namespace GoodProgImplProg

def Audit.ErrCodePos : Prop := LeanSVM.Err.invalidArgument > 0
def Audit.ErrCodePosNV : Prop := ∃ c : UInt64, c = LeanSVM.Err.invalidArgument ∧ c ≠ 0
def Audit.AllPromises : Prop := Audit.ErrCodePos ∧ Audit.ErrCodePosNV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨show LeanSVM.Err.invalidArgument > 0 from by decide,
   ⟨LeanSVM.Err.invalidArgument, rfl, by decide⟩⟩

end GoodProgImplProg

namespace DeadDeclsProg

def Impl.usedVal : Nat := 7
def Impl.instructionTag : Nat := 99
def Impl.splitter : Nat := 11

def Audit.UsedIsSeven : Prop := Impl.usedVal = 7
def Audit.UsedIsSevenNV : Prop := ∃ n : Nat, n = Impl.usedVal ∧ n ≠ 0
def Audit.AllPromises : Prop := Audit.UsedIsSeven ∧ Audit.UsedIsSevenNV

theorem Proofs.used_helper : Impl.usedVal = 7 := rfl
theorem Proofs.unusedLemma : 2 + 2 = 4 := rfl
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Proofs.used_helper, ⟨7, rfl, by decide⟩⟩

end DeadDeclsProg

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

namespace BadDupRegProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1 ∧ Audit.P1NV
def Audit.promiseWitnesses : List (Name × Name) :=
  [(`LeanSVM.Svm.CheckerTest.BadDupRegProg.Audit.P1,
    `LeanSVM.Svm.CheckerTest.BadDupRegProg.Audit.P1NV)]
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, Nat.add_zero, ⟨1, rfl⟩⟩

end BadDupRegProg

namespace BadSurplusWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.P1Witness : Prop := ∃ n : Nat, n + 2 = 3
def Audit.OrphanNV : Prop := ∃ n : Nat, n + 3 = 4
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV ∧ Audit.P1Witness ∧ Audit.OrphanNV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Nat.add_zero, ⟨1, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩⟩

end BadSurplusWitProg

namespace BadTrueWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := True
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, trivial⟩

end BadTrueWitProg

namespace BadFalseWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := False → ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, fun h => False.elim h⟩

end BadFalseWitProg

namespace BadOrWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := True ∨ ∃ n : Nat, n = 0
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, Or.inl trivial⟩

end BadOrWitProg

namespace BadImpTrueWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := (∃ n : Nat, n = 0) → True
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, fun _ => trivial⟩

end BadImpTrueWitProg

namespace BadVacImpWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := (1 = 2) → ∃ n : Nat, n = 0
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, fun h => by cases h⟩

end BadVacImpWitProg

namespace BadNonExWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := 1 + 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, rfl⟩

end BadNonExWitProg

namespace BadExTrueWitProg

def Audit.AlwaysTrue (_ : Nat) : Prop := True
def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ x : Nat, x = 0 ∧ Audit.AlwaysTrue x
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, ⟨0, rfl, trivial⟩⟩

end BadExTrueWitProg

namespace BadWrapFalseProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ (False → Audit.P1NV)
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, fun h => False.elim h⟩

end BadWrapFalseProg

namespace BadDupStructProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, Nat.add_zero, ⟨1, rfl⟩⟩

end BadDupStructProg

namespace BadWitnessedTruePreProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := Witnessed (fun _ : Nat => True) (fun x => x = 1) (fun x => x = 1)
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Nat.add_zero, ⟨1, trivial, rfl, rfl⟩⟩

end BadWitnessedTruePreProg

namespace BadWitnessedTrueExtraProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := Witnessed (fun x : Nat => x = 1) (fun x => x = 1) (fun _ => True)
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Nat.add_zero, Witnessed.of_promise (fun _ h => h) 1 rfl trivial⟩

end BadWitnessedTrueExtraProg

namespace BadWitnessedFalsePreProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := Witnessed (fun _ : Nat => False) (fun x => x + 0 = x) (fun x => x > 0)
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : 1 + 1 = 2 := rfl

end BadWitnessedFalsePreProg

namespace BadWitnessedTautEqProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := Witnessed (fun x : Nat => (x + 0) + 1 = x + 1) (fun x => x = 1) (fun x => x = 1)
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, ⟨1, rfl, rfl, rfl⟩⟩

end BadWitnessedTautEqProg

namespace BadWitnessedWrongPreProg

def Audit.P : Prop := ∀ n : Nat, 1 ≤ n → 0 < n
def Audit.PNV : Prop :=
  Witnessed (fun n : Nat => 2 ≤ n) (fun n => 0 < n) (fun n => n = 2)
def Audit.AllPromises : Prop := Audit.P ∧ Audit.PNV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ h => h,
    Witnessed.of_promise (fun _ h => Nat.lt_of_lt_of_le (by decide) h) 2 (Nat.le_refl 2) rfl⟩

end BadWitnessedWrongPreProg

namespace BadWitnessedWrongPostProg

def Audit.P : Prop := ∀ n : Nat, 1 ≤ n → 0 < n
def Audit.PNV : Prop :=
  Witnessed (fun n : Nat => 1 ≤ n) (fun n => n ≤ n + 1) (fun n => n = 1)
def Audit.AllPromises : Prop := Audit.P ∧ Audit.PNV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ h => h,
    Witnessed.of_promise (fun _ _ => Nat.le_succ _) 1 (Nat.le_refl 1) rfl⟩

end BadWitnessedWrongPostProg

namespace BadWitnessedAliasWrongPreProg

def Audit.P : Prop := ∀ n : Nat, 1 ≤ n → 0 < n
def Audit.BadHelper : Prop :=
  Witnessed (fun n : Nat => 2 ≤ n) (fun n => 0 < n) (fun n => n = 2)
def Audit.PNV : Prop := Audit.BadHelper
def Audit.AllPromises : Prop := Audit.P ∧ Audit.PNV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ h => h,
    Witnessed.of_promise (fun _ h => Nat.lt_of_lt_of_le (by decide) h) 2 (Nat.le_refl 2) rfl⟩

end BadWitnessedAliasWrongPreProg

namespace BadVacEqPromProg

def Audit.P1 : Prop := (0 = 1) → (∀ x : Nat, x = x + 1)
def Audit.P1NV : Prop := ∃ n : Nat, n = 0
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨(fun h => by cases h), ⟨0, rfl⟩⟩

end BadVacEqPromProg

namespace BadVacEqTruePromProg

def Audit.P1 : Prop := (0 = 1) → True
def Audit.P2 : Prop := (true = false) → (∀ x : Nat, x = x + 1)
def Audit.P3 : Prop := ((0 : UInt64) = (1 : UInt64)) → (∀ x : Nat, x = x + 1)
def Audit.P1NV : Prop := ∃ n : Nat, n = 0
def Audit.P2NV : Prop := ∃ n : Nat, n = 1
def Audit.P3NV : Prop := ∃ n : Nat, n = 2
def Audit.AllPromises : Prop :=
  Audit.P1 ∧ Audit.P2 ∧ Audit.P3 ∧ Audit.P1NV ∧ Audit.P2NV ∧ Audit.P3NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ => trivial, (fun h => by cases h), (fun h => by cases h),
   ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩⟩

end BadVacEqTruePromProg

namespace BadForallWrapWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ (∀ _ : Nat, Audit.P1NV)
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, fun _ => ⟨1, rfl⟩⟩

end BadForallWrapWitProg

namespace BadMissingCompleteProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV

end BadMissingCompleteProg

namespace GoodNePromProg

def Audit.P1 : Prop := (0 : Nat) ≠ (1 : Nat)
def Audit.P2 : Prop := (0 = 1) → id False
def Audit.P3 : Prop := (@OfNat.ofNat Nat 0 ⟨1⟩ = 1) → (∀ x : Nat, x = x)
def Audit.P1NV : Prop := ∃ n : Nat, n = 0 ∧ n ≠ 1
def Audit.P2NV : Prop := ∃ n : Nat, n = 1 ∧ ((0 = 1) → id False)
def Audit.P3NV : Prop := ∃ n : Nat, n = 2
def Audit.AllPromises : Prop :=
  Audit.P1 ∧ Audit.P2 ∧ Audit.P3 ∧ Audit.P1NV ∧ Audit.P2NV ∧ Audit.P3NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨show (0 : Nat) ≠ (1 : Nat) from by decide,
   (fun h => by cases h),
   (fun _ _ => rfl),
   ⟨0, rfl, by decide⟩,
   ⟨1, rfl, (fun h => by cases h)⟩,
   ⟨2, rfl⟩⟩

end GoodNePromProg

namespace BadLetVacPromProg

def Audit.P1 : Prop := let k : Nat := 0
  k = 1 → True
def Audit.P1NV : Prop := ∃ n : Nat, n = 0
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨fun _ => trivial, ⟨0, rfl⟩⟩

end BadLetVacPromProg

namespace BadVacNePromProg

def Audit.P1 : Prop := ∀ x : Nat, x ≠ x → (∀ y : Nat, y = y + 1)
def Audit.P2 : Prop := ∀ x : Nat, ¬ (x ≠ x)
def Audit.P1NV : Prop := ∃ n : Nat, n = 0
def Audit.P2NV : Prop := ∃ n : Nat, n = 1
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P2 ∧ Audit.P1NV ∧ Audit.P2NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ h => absurd rfl h, fun _ h => h rfl, ⟨0, rfl⟩, ⟨1, rfl⟩⟩

end BadVacNePromProg

namespace BadVacOrderPromProg

def Audit.P1 : Prop := (1 : Nat) < 0 → (∀ x : Nat, x = x + 1)
def Audit.P2 : Prop := (0 : Nat) < 0 → (∀ x : Nat, x = x + 1)
def Audit.P3 : Prop := (1 : Nat) ≤ 0 → (∀ x : Nat, x = x + 1)
def Audit.P4 : Prop := ((1 : UInt64) < (0 : UInt64)) → (∀ x : Nat, x = x + 1)
def Audit.P1NV : Prop := ∃ n : Nat, n = 0
def Audit.P2NV : Prop := ∃ n : Nat, n = 1
def Audit.P3NV : Prop := ∃ n : Nat, n = 2
def Audit.P4NV : Prop := ∃ n : Nat, n = 3
def Audit.AllPromises : Prop :=
  Audit.P1 ∧ Audit.P2 ∧ Audit.P3 ∧ Audit.P4 ∧
  Audit.P1NV ∧ Audit.P2NV ∧ Audit.P3NV ∧ Audit.P4NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega),
   (fun h => absurd h (by decide)),
   ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩

end BadVacOrderPromProg

namespace BadVacAndConjPromProg

def Audit.P1 : Prop := ∀ a : Nat, (a = 1 ∧ a = 2) → (∀ x : Nat, x = x + 1)
def Audit.P2 : Prop := ∀ a : Nat, (a = 1 ∧ 0 ≤ a ∧ 2 = a) → (∀ x : Nat, x = x + 1)
def Audit.P1NV : Prop := ∃ n : Nat, n = 0
def Audit.P2NV : Prop := ∃ n : Nat, n = 1
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P2 ∧ Audit.P1NV ∧ Audit.P2NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨(fun _ h => by omega), (fun _ h => by omega), ⟨0, rfl⟩, ⟨1, rfl⟩⟩

end BadVacAndConjPromProg

namespace BadWitnessedLetBypassProg

def Audit.P : Prop := ∀ n : Nat, 1 ≤ n → 0 < n
def Audit.PNV : Prop :=
  let w := Witnessed (fun n : Nat => 2 ≤ n) (fun n => 0 < n) (fun n => n = 2)
  w
def Audit.AllPromises : Prop := Audit.P ∧ Audit.PNV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ h => h,
    Witnessed.of_promise (fun _ h => Nat.lt_of_lt_of_le (by decide) h) 2 (Nat.le_refl 2) rfl⟩

end BadWitnessedLetBypassProg

namespace LetFnProg

def Audit.P : Prop := ∀ n : Nat, 1 ≤ n → 0 < n
def Audit.PNV : Prop :=
  (let w := @Witnessed Nat
   w) (fun n => 2 ≤ n) (fun n => 0 < n) (fun n => n = 2)
def Audit.AllPromises : Prop := Audit.P ∧ Audit.PNV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ h => h,
    Witnessed.of_promise (fun _ h => Nat.lt_of_lt_of_le (by decide) h) 2 (Nat.le_refl 2) rfl⟩

end LetFnProg

namespace GoodWitnessedNamedPreProg

def Audit.MyPre (p : Nat × Nat) : Prop := 1 ≤ p.1 ∧ 1 ≤ p.2
def Audit.SumPos (a b : Nat) : Prop := 1 ≤ a → 1 ≤ b → 0 < a + b
def Audit.SumPosNV : Prop :=
  Witnessed Audit.MyPre (fun p => 0 < p.1 + p.2) (fun p => p.1 = 1 ∧ p.2 = 1)
def Audit.AllPromises : Prop := (∀ a b, Audit.SumPos a b) ∧ Audit.SumPosNV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨fun _ _ ha _ => Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _),
    Witnessed.of_promise (fun _ h => Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _))
      (1, 1) ⟨Nat.le_refl 1, Nat.le_refl 1⟩ ⟨rfl, rfl⟩⟩

end GoodWitnessedNamedPreProg

namespace GoodChainProg

def Impl.noopDispatch : LeanSVM.Ptr → LeanSVM.SolanaM Unit := fun _ => pure ()
def Audit.Ref : Prop :=
  ∃ elf text ro : ByteArray,
    ChainRefines elf text ro 8 (fun cpi => cpi = LeanSVM.defaultCpiHandler) Impl.noopDispatch
def Audit.RefNV : Prop :=
  ∃ elf text ro : ByteArray,
    ro.size = 4 ∧
    ChainRefines elf text ro 8 (fun cpi => cpi = LeanSVM.defaultCpiHandler) Impl.noopDispatch
def Audit.AllPromises : Prop := Audit.Ref ∧ Audit.RefNV
theorem Proofs.audit_complete : Audit.AllPromises := by
  have hw := chainRefines_nonzero_rodata_witness ⟨1, 0, 0, 0⟩
  exact ⟨⟨_, _, _, hw.2.1⟩, ⟨_, _, _, rfl, hw.2.1⟩⟩

end GoodChainProg

/-! ### 3. End-to-End `collectAuditErrors` & Unit Assertions -/

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def hasErr (errs : List String) (needle : String) : Bool :=
  errs.any fun e => hasSubstr e needle

private def assertAuditErr (label : String) (pfx : Name) (needle : String)
    (extraAllowed : List Name := []) : CommandElabM Unit := do
  let errs ← collectAuditErrors pfx true extraAllowed
  unless hasErr errs needle do
    throwError s!"Negative {label} test FAILED (expected `{needle}`): {errs}"

#eval show CommandElabM Unit from do
  let env ← getEnv
  -- (a) Positive `GoodProg` (in-memory single-file mode): 0 errors, 0 dead decls, real SvmAud
  let goodPfx := `LeanSVM.Svm.CheckerTest.GoodProg
  let repGood ← collectAuditReport goodPfx true
  unless repGood.errors.isEmpty do
    throwError s!"Positive GoodProg FAILED with errors: {repGood.errors}"
  unless repGood.deadImpl.isEmpty && repGood.deadProofs.isEmpty do
    throwError s!"Positive GoodProg unexpected dead decls: impl={repGood.deadImpl} proofs={repGood.deadProofs}"
  unless repGood.svmAudLoc > 0 && repGood.progImplLoc == 0 &&
         repGood.numPromises == 1 && repGood.numWitnesses == 1 do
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
         isAllowedImport p "Impl" `LeanSVM.Program &&
         !isAllowedImport p "Impl" `LeanSVM.Svm.Chain &&
         !isAllowedImport p "Impl" `LeanSVM.Program.Evil &&
         !isAllowedImport p "Impl" `LeanSVM.Svm.Spec.Evil &&
         !isAllowedImport p "Impl" `LeanSVM.Svm.Checker &&
         isAllowedImport p "Audit" `LeanSVM.Svm.Spec &&
         isAllowedImport p "Audit" `LeanSVM.Program &&
         isAllowedImport p "Audit" `LeanSVM.Svm.Chain &&
         !isAllowedImport p "Audit" `LeanSVM.Svm.Chain.Evil &&
         !isAllowedImport p "Audit" `LeanSVM.Program.Evil &&
         !isAllowedImport p "Audit" `LeanSVM.Svm.Checker &&
         !isAllowedImport p "Audit" `LeanSVM.Verify.Hygiene do
    throwError "Exact SDK allowlist test FAILED"
  -- (j) `sub64` wrap-around check
  unless sub64 0 (W64 + 1) == W64 - 1 &&
         sub64 (W64 + 5) (W64 + 2) == 3 &&
         sub64 2 5 == W64 - 3 do
    throwError "sub64 wrap-around test FAILED"
  -- (k) `codeMask` mixed code/comment and multiline string line test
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
    "  /- lead -/ def d := \"/- string literal\" -- end",
    "def s := \"multiline start",
    "  -- still inside string /- not a comment",
    "  escaped \\\" quote \\\\\" -- trailing comment after close",
    "  -- real comment after multiline string"
  ]
  let expected : Array Bool :=
    #[false, false, true, false, true, true, false, false, false, true, false, true,
      true, true, true, false]
  let got := codeMask sample
  unless got == expected do
    throwError s!"codeMask test FAILED: got {got}, expected {expected}"
  -- (l) Real imported-module negative test (`IMPORT RULE` + `REACH RULE` with `allowInMemory = false`)
  let impRep ← collectAuditReport `LeanSVM.Svm.CheckerNegFixtures false
  unless hasErr impRep.errors "IMPORT RULE" &&
         hasErr impRep.errors "CheckerNegFixtures.Audit imports forbidden module" do
    throwError s!"Imported-module IMPORT RULE test FAILED: {impRep.errors}"
  unless hasErr impRep.errors "Audit.leakyDef reaches forbidden constant" &&
         hasErr impRep.errors "Proofs.secretProof" do
    throwError s!"Imported-module REACH RULE test FAILED: {impRep.errors}"
  if hasErr impRep.errors "Audit.cleanThm" ||
     hasErr impRep.errors "PROVENANCE RULE" ||
     hasErr impRep.errors "SURFACE RULE" then
    throwError s!"Imported-module test had unexpected errors: {impRep.errors}"
  unless impRep.auditLoc > 0 && impRep.proofsLoc > 0 &&
         impRep.numPromises == 1 && impRep.numWitnesses == 1 do
    throwError s!"Imported-module surface mismatch: {impRep.summary}"
  -- (m) Negative: duplicate conjunct in `AllPromises` under registry mode
  let dupRegErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadDupRegProg true
  unless hasErr dupRegErrs "WITNESS RULE" && hasErr dupRegErrs "duplicate conjunct" do
    throwError s!"Negative registry duplicate conjunct test FAILED: {dupRegErrs}"
  -- (n) Negative: surplus/unmatched witnesses (`P1Witness` and `OrphanNV`) in structural mode
  let surpErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadSurplusWitProg true
  unless hasErr surpErrs "unmatched or surplus witness" &&
         hasErr surpErrs "P1Witness" && hasErr surpErrs "OrphanNV" do
    throwError s!"Negative surplus witness test FAILED: {surpErrs}"
  -- (o) Negative: trivial `True`, vacuous `False →`, `True ∨ ∃`, `(∃) → True`, `(1 = 2) → ∃`,
  --     non-existential, `∃ ∧ True`, `Witnessed` trivial/false, structural duplicate, wrapped-witness
  for (lbl, pfx) in [
    ("True witness", `LeanSVM.Svm.CheckerTest.BadTrueWitProg),
    ("False-> witness", `LeanSVM.Svm.CheckerTest.BadFalseWitProg),
    ("True-or-Exists witness", `LeanSVM.Svm.CheckerTest.BadOrWitProg),
    ("Exists-imp-True witness", `LeanSVM.Svm.CheckerTest.BadImpTrueWitProg),
    ("vacuous-imp witness", `LeanSVM.Svm.CheckerTest.BadVacImpWitProg),
    ("non-existential witness", `LeanSVM.Svm.CheckerTest.BadNonExWitProg),
    ("Exists-True witness", `LeanSVM.Svm.CheckerTest.BadExTrueWitProg),
    ("Witnessed True Pre", `LeanSVM.Svm.CheckerTest.BadWitnessedTruePreProg),
    ("Witnessed True Extra", `LeanSVM.Svm.CheckerTest.BadWitnessedTrueExtraProg),
    ("Witnessed False Pre", `LeanSVM.Svm.CheckerTest.BadWitnessedFalsePreProg),
    ("Tautological Eq witness", `LeanSVMCheckerNeg.BadTautEqWitProg),
    ("Witnessed tautological Eq", `LeanSVM.Svm.CheckerTest.BadWitnessedTautEqProg),
    ("id-tautological Eq witness", `LeanSVMCheckerNeg.BadIdTautWitProg)
  ] do
    assertAuditErr lbl pfx "has trivial/non-existential body"
  let falseBinderErrs ← collectAuditErrors `LeanSVMCheckerNeg.BadFalseBinderWitProg true
  unless falseBinderErrs.length == 1 &&
         hasErr falseBinderErrs "has trivial/non-existential body" do
    throwError s!"Isolated False-binder witness test FAILED: {falseBinderErrs}"
  for (lbl, pfx) in [
    ("Witnessed wrong Pre", `LeanSVM.Svm.CheckerTest.BadWitnessedWrongPreProg),
    ("Witnessed wrong Post", `LeanSVM.Svm.CheckerTest.BadWitnessedWrongPostProg),
    ("Witnessed aliased wrong Pre", `LeanSVM.Svm.CheckerTest.BadWitnessedAliasWrongPreProg)
  ] do
    let errs ← collectAuditErrors pfx true
    unless errs.length == 1 &&
           hasErr errs "Pre/Post does not match paired promise" do
      throwError s!"Negative {lbl} test FAILED: {errs}"
  assertAuditErr "vacuous 0=1 promise" `LeanSVM.Svm.CheckerTest.BadVacEqPromProg
    "has vacuous contradictory equality hypothesis"
  assertAuditErr "let-bound vacuous 0=1 promise" `LeanSVM.Svm.CheckerTest.BadLetVacPromProg
    "has vacuous contradictory equality hypothesis"
  let vacEqErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadVacEqTruePromProg true
  let vacCount := vacEqErrs.filter (fun e => hasSubstr e "has vacuous contradictory equality hypothesis")
  unless vacCount.length == 3 do
    throwError s!"Negative vacuous 0=1/true=false/UInt64 promises FAILED: {vacEqErrs}"
  assertAuditErr "forall-wrapped witness" `LeanSVM.Svm.CheckerTest.BadForallWrapWitProg
    "cannot be wrapped in ∀/→"
  let missCompErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadMissingCompleteProg true
  unless hasErr missCompErrs "AXIOM RULE" && hasErr missCompErrs "missing" do
    throwError s!"Negative missing audit_complete test FAILED: {missCompErrs}"
  -- Rule 3 negative test: custom non-standard axiom in isolated temporary environment
  withoutModifyingEnv do
    let axPfx := `TempAxiomProg
    let p1N := axPfx ++ `Audit ++ `P1
    let p1NvN := axPfx ++ `Audit ++ `P1NV
    let allN := axPfx ++ `Audit ++ `AllPromises
    let badAxN := axPfx ++ `Proofs ++ `myEvilAxiom
    let compN := axPfx ++ `Proofs ++ `audit_complete
    let propSort := mkSort Level.zero
    let natTy := mkConst ``Nat
    let p1Val := mkForall `n .default natTy
      (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) natTy (mkBVar 0) (mkBVar 0))
    let p1NvVal := mkApp2 (mkConst ``Exists [Level.succ Level.zero]) natTy
      (mkLambda `n .default natTy
        (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) natTy (mkBVar 0) (mkNatLit 0)))
    let allVal := mkApp2 (mkConst ``And) (mkConst p1N) (mkConst p1NvN)
    liftCoreM (addDecl (.defnDecl (DefinitionVal.mk { name := p1N, levelParams := [], type := propSort }
      p1Val .abbrev .safe [p1N])))
    liftCoreM (addDecl (.defnDecl (DefinitionVal.mk { name := p1NvN, levelParams := [], type := propSort }
      p1NvVal .abbrev .safe [p1NvN])))
    liftCoreM (addDecl (.defnDecl (DefinitionVal.mk { name := allN, levelParams := [], type := propSort }
      allVal .abbrev .safe [allN])))
    liftCoreM (addDecl (.axiomDecl
      (AxiomVal.mk { name := badAxN, levelParams := [], type := mkConst allN } false)))
    liftCoreM (addDecl (.thmDecl (TheoremVal.mk { name := compN, levelParams := [], type := mkConst allN }
      (mkConst badAxN) [compN])))
    let axErrs ← collectAuditErrors axPfx true
    unless hasErr axErrs "AXIOM RULE" &&
           hasErr axErrs "uses forbidden axioms" &&
           hasErr axErrs "myEvilAxiom" do
      throwError s!"Negative custom-axiom Rule 3 test FAILED: {axErrs}"
  -- Positive non-vacuous disequality promise (`0 ≠ 1` must NOT be falsely rejected)
  let repNe ← collectAuditReport `LeanSVM.Svm.CheckerTest.GoodNePromProg true
  unless repNe.errors.isEmpty do
    throwError s!"Positive GoodNePromProg FAILED: {repNe.errors}"
  assertAuditErr "structural duplicate conjunct" `LeanSVM.Svm.CheckerTest.BadDupStructProg
    "duplicate conjunct"
  let wrapFalseErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadWrapFalseProg true
  unless hasErr wrapFalseErrs "has vacuous False hypothesis" &&
         hasErr wrapFalseErrs "cannot be wrapped in ∀/→" do
    throwError s!"Negative wrapped False-> conjunct test FAILED: {wrapFalseErrs}"
  -- (p) Strict out-of-range declaration span accounting (`SURFACE RULE`)
  let testMasks : Std.HashMap Name (Array Bool) :=
    ({} : Std.HashMap Name (Array Bool)).insert `LeanSVM.Svm.Spec #[true, false, true]
  let (okCnt, okRangeErrs) :=
    sumAuditedRanges `DemoProg testMasks [(`dOk, `LeanSVM.Svm.Spec, 1, 3)]
  unless okCnt == 2 && okRangeErrs.isEmpty do
    throwError s!"Valid sumAuditedRanges test FAILED: cnt={okCnt} errs={okRangeErrs}"
  let (_, badRangeErrs) := sumAuditedRanges `DemoProg testMasks [
    (`dZero, `LeanSVM.Svm.Spec, 0, 1),
    (`dInv, `LeanSVM.Svm.Spec, 3, 2),
    (`dPast, `LeanSVM.Svm.Spec, 1, 99),
    (`dMiss, `LeanSVM.Svm.Chain, 1, 1)
  ]
  unless badRangeErrs.length == 4 &&
         hasErr badRangeErrs "out-of-range span (0, 1)" &&
         hasErr badRangeErrs "out-of-range span (3, 2)" &&
         hasErr badRangeErrs "out-of-range span (1, 99)" &&
         hasErr badRangeErrs "missing code mask" do
    throwError s!"Out-of-range sumAuditedRanges test FAILED: {badRangeErrs}"
  -- (q) Optional extra allowed modules (accepts safe layout module, rejects Proofs/Verify/Checker.*)
  unless isAllowedImport p "Impl" `Percolator.Layout [`Percolator.Layout] &&
         isAllowedImport p "Audit" `Percolator.Layout [`Percolator.Layout] &&
         isAllowedImport p "Audit" `LeanSVM.Verify.VerifiedHandler &&
         isAllowedImport p "Audit" `LeanSVM.Verify.World &&
         isAllowedImport p "Audit" `LeanSVM.Verify.TypedStruct &&
         isAllowedImport p "Audit" `LeanSVM.Verify.ConstructiveChainAuto &&
         isAllowedImport p "Audit" `LeanSVM.Verify.Layout &&
         isAllowedImport p "Audit" `LeanSVM.Verify.Specs &&
         isAllowedImport p "Audit" `LeanSVM.Verify.HandlerScaffolding &&
         isAllowedImport p "Audit" `LeanSVM.Verify.TypedAccounts &&
         isAllowedImport p "Audit" `LeanSVM.Verify.TypedArray &&
         isAllowedImport p "Audit" `LeanSVM.Verify.TypedArrayExt &&
         isAllowedImport p "Audit" `LeanSVM.Verify.TypedTrail &&
         isAllowedImport p "Audit" `LeanSVM.Verify.AccountRegion &&
         isAllowedImport p "Audit" `LeanSVM.Verify.ChainExt &&
         isAllowedImport p "Audit" `LeanSVM.Verify.CommitLift &&
         isAllowedImport p "Audit" `LeanSVM.Verify.DoStep &&
         isAllowedImport p "Audit" `LeanSVM.Verify.MessageLayer &&
         isAllowedImport p "Audit" `LeanSVM.Verify.QueryUpdate &&
         isAllowedImport p "Audit" `LeanSVM.Svm.WitnessKit &&
         !isAllowedImport p "Audit" `LeanSVM.Verify.QueryByte &&
         !isAllowedImport p "Impl" `LeanSVM.Verify.QueryByte &&
         !isAllowedImport p "Audit" `LeanSVM.Verify.QueryByte [`LeanSVM.Verify.QueryByte] &&
         !isAllowedImport p "Audit" `LeanSVM.Verify.SymExec &&
         !isAllowedImport p "Audit" `LeanSVM.CPI &&
         !isAllowedImport p "Impl" `LeanSVM.CPI &&
         !isAllowedImport p "Audit" `DemoProg.Proofs.Evil [`DemoProg.Proofs.Evil] &&
         !isAllowedImport p "Audit" `OtherProg.Proofs.Evil [`OtherProg.Proofs.Evil] &&
         !isAllowedImport p "Audit" `LeanSVM.Svm.Checker [`LeanSVM.Svm.Checker] &&
         !isAllowedImport p "Audit" `LeanSVM.Svm.Checker.Sub [`LeanSVM.Svm.Checker.Sub] &&
         !isAllowedImport p "Audit" `LeanSVM.CPI [`LeanSVM.CPI] &&
         !isAllowedImport p "Audit" `LeanSVM.Verify.Hygiene [`LeanSVM.Verify.Hygiene] do
    throwError "Extra allowed modules unit test FAILED"
  assertAuditErr "forbidden Verify extraAllowed" goodPfx "extra allowed module"
    [`LeanSVM.Verify.Hygiene]
  assertAuditErr "forbidden QueryByte extraAllowed" goodPfx "extra allowed module"
    [`LeanSVM.Verify.QueryByte]
  assertAuditErr "forbidden Checker.Sub extraAllowed" goodPfx "extra allowed module"
    [`LeanSVM.Svm.Checker.Sub]
  assertAuditErr "forbidden CPI extraAllowed" goodPfx "extra allowed module"
    [`LeanSVM.CPI]
  -- (r) Positive `Witnessed` + `Witnessed.of_promise` + `Reach.preserves_inv` + `LeanSVM.Program` surface
  let repWit ← collectAuditReport `LeanSVM.Svm.CheckerTest.GoodWitnessedProg true
  unless repWit.errors.isEmpty && repWit.deadImpl.isEmpty && repWit.deadProofs.isEmpty &&
         repWit.svmAudLoc > 0 && repWit.numPromises == 4 && repWit.numWitnesses == 4 do
    throwError s!"Positive GoodWitnessedProg FAILED: {repWit.errors} / {repWit.summary}"
  -- (s) Positive `LeanSVM.Types` (`Err.*`) audited directly in `SvmAud` (`lean-svm#133`, while
  --     `ProgImpl` counting for deployed `extraAllowed` modules is tested by `GoodDeployedProg`)
  let repProg ← collectAuditReport `LeanSVM.Svm.CheckerTest.GoodProgImplProg true
  unless repProg.errors.isEmpty && repProg.svmAudLoc > 0 &&
         hasSubstr repProg.summary s!"SvmAud={repProg.svmAudLoc}" do
    throwError s!"Positive GoodProgImplProg FAILED: {repProg.errors} / {repProg.summary}"
  -- (t) Dead-decl diagnostics (`deadImpl` catches `Impl.instructionTag`, `deadProofs` catches unused)
  let repDead ← collectAuditReport `LeanSVM.Svm.CheckerTest.DeadDeclsProg true
  unless repDead.errors.isEmpty do
    throwError s!"DeadDeclsProg unexpectedly had errors: {repDead.errors}"
  unless repDead.deadImpl == #[`LeanSVM.Svm.CheckerTest.DeadDeclsProg.Impl.instructionTag,
           `LeanSVM.Svm.CheckerTest.DeadDeclsProg.Impl.splitter] &&
         repDead.deadProofs == #[`LeanSVM.Svm.CheckerTest.DeadDeclsProg.Proofs.unusedLemma] do
    throwError s!"DeadDeclsProg mismatch: impl={repDead.deadImpl} proofs={repDead.deadProofs}"
  -- (t2) Item #31: `failOnDeadImpl := true` and `leanSvm.checker.strictDeadImpl := true`
  --      promote `DEAD IMPL` into a hard checker error while clean `GoodProg` still passes.
  let deadStrictErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.DeadDeclsProg true [] true
  unless deadStrictErrs.any (hasSubstr · "DEAD IMPL RULE") &&
         deadStrictErrs.any (hasSubstr · "instructionTag") do
    throwError s!"Expected DEAD IMPL RULE error under failOnDeadImpl=true, got: {deadStrictErrs}"
  let goodStrictErrs ← collectAuditErrors goodPfx true [] true
  unless goodStrictErrs.isEmpty do
    throwError s!"GoodProg unexpectedly failed failOnDeadImpl=true: {goodStrictErrs}"
  let optStrictErrs ← do
    let saved ← getOptions
    try
      modifyScope fun sc => { sc with opts := sc.opts.setBool `leanSvm.checker.strictDeadImpl true }
      collectAuditErrors `LeanSVM.Svm.CheckerTest.DeadDeclsProg true
    finally
      modifyScope fun sc => { sc with opts := saved }
  unless optStrictErrs.any (hasSubstr · "DEAD IMPL RULE") do
    throwError s!"Expected DEAD IMPL RULE error under strictDeadImpl option, got: {optStrictErrs}"
  -- (v) Positive `WitnessKit` (`mkZeroBytes`, `patchFieldList`, `mkChain`, `succeeded_of_run`)
  let repWk ← collectAuditReport `LeanSVM.Svm.CheckerTest.GoodWitnessKitProg true
  unless repWk.errors.isEmpty && repWk.deadImpl.isEmpty && repWk.deadProofs.isEmpty &&
         repWk.svmAudLoc > 0 && repWk.numPromises == 1 && repWk.numWitnesses == 1 do
    throwError s!"Positive GoodWitnessKitProg FAILED: {repWk.errors} / {repWk.summary}"
  let patched16 := LeanSVM.Svm.WitnessKit.patchU16 (LeanSVM.Svm.WitnessKit.mkZeroBytes 16) 2 0x1234
  let patched32 := LeanSVM.Svm.WitnessKit.patchU32 patched16 4 0xdeadbeef
  let patched8 := LeanSVM.Svm.WitnessKit.patchU8 patched32 0 0x7f
  unless patched8.size == 16 &&
         LeanSVM.Verify.byteArrayRead patched8 0 == 0x7f &&
         LeanSVM.Verify.byteArrayRead patched8 2 == 0x34 &&
         LeanSVM.Verify.byteArrayRead patched8 3 == 0x12 &&
         LeanSVM.Verify.byteArrayReadU32 patched8 4 == 0xdeadbeef do
    throwError "WitnessKit patchU8/patchU16/patchU32 unit check FAILED"
  -- (w) `#125` Part 3a: `FakeAuditProg` (`x ≠ x → False` + `True ∨ ...`), reflexive `LE.le`,
  --     `Or` right-`True`, reflexive `Ne`/`¬(x ≠ x)`, contradictory `<`/`≤`, contradictory `And`
  let fakeErrs ← collectAuditErrors `LeanSVMCheckerNeg.FakeAuditProg true
  unless hasErr fakeErrs "has vacuous reflexive disequality hypothesis" &&
         hasErr fakeErrs "has trivial/non-existential body" do
    throwError s!"Negative FakeAuditProg test FAILED: {fakeErrs}"
  let reflLeErrs ← collectAuditErrors `LeanSVMCheckerNeg.BadReflLeWitProg true
  let reflLeCount := reflLeErrs.filter (fun e => hasSubstr e "has trivial/non-existential body")
  unless reflLeCount.length == 2 do
    throwError s!"Negative BadReflLeWitProg test FAILED: {reflLeErrs}"
  assertAuditErr "Or-True-right witness" `LeanSVMCheckerNeg.BadOrTrueRightWitProg
    "has trivial/non-existential body"
  let vacNeErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadVacNePromProg true
  let vacNeCount := vacNeErrs.filter
    (fun e => hasSubstr e "has vacuous reflexive disequality hypothesis")
  unless vacNeCount.length == 2 do
    throwError s!"Negative BadVacNePromProg test FAILED: {vacNeErrs}"
  let vacOrdErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadVacOrderPromProg true
  let vacOrdCount := vacOrdErrs.filter
    (fun e => hasSubstr e "has vacuous contradictory inequality hypothesis")
  unless vacOrdCount.length == 4 do
    throwError s!"Negative BadVacOrderPromProg test FAILED: {vacOrdErrs}"
  let vacAndErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.BadVacAndConjPromProg true
  let vacAndCount := vacAndErrs.filter
    (fun e => hasSubstr e "has vacuous contradictory conjunction hypothesis")
  unless vacAndCount.length == 2 do
    throwError s!"Negative BadVacAndConjPromProg test FAILED: {vacAndErrs}"
  assertAuditErr "Witnessed let-bypass" `LeanSVM.Svm.CheckerTest.BadWitnessedLetBypassProg
    "Pre/Post does not match paired promise"
  assertAuditErr "Witnessed let-fn-head bypass" `LeanSVM.Svm.CheckerTest.LetFnProg
    "Pre/Post does not match paired promise"
  let repNamedPre ← collectAuditReport `LeanSVM.Svm.CheckerTest.GoodWitnessedNamedPreProg true
  unless repNamedPre.errors.isEmpty do
    throwError s!"Positive GoodWitnessedNamedPreProg FAILED: {repNamedPre.errors}"
  -- (x) `#125` Part 3b: block transitive import smuggling via `extraAllowed`
  let transHygErrs ← collectAuditErrors goodPfx true [`LeanSVM.Compiler.ExecutionContract]
  unless hasErr transHygErrs "transitively imports forbidden module" &&
         hasErr transHygErrs "LeanSVM.Verify.Hygiene" do
    throwError s!"Negative transitive Hygiene extraAllowed test FAILED: {transHygErrs}"
  let transPrfErrs ← collectAuditErrors goodPfx true [`LeanSVM.Svm.CheckerNegFixtures.Audit]
  unless hasErr transPrfErrs "transitively imports forbidden module" &&
         hasErr transPrfErrs "CheckerNegFixtures.Proofs" do
    throwError s!"Negative transitive Proofs extraAllowed test FAILED: {transPrfErrs}"
  let transMainErrs ← collectAuditErrors goodPfx true [`LeanSVM.Svm.CheckerTest]
  unless hasErr transMainErrs "transitively imports forbidden module" do
    throwError s!"Negative transitive mainModule extraAllowed test FAILED: {transMainErrs}"
  -- (y) `#125` Part 3c: `Svm.Chain` walked honestly into `ChainExecSpec` / `serializeTxWithRodata`
  let chainPfx := `LeanSVM.Svm.CheckerTest.GoodChainProg
  let chainExtra := [`LeanSVM.Types, `LeanSVM.Runtime, `LeanSVM.Ed25519, `LeanSVM.Sha256]
  let repChain ← collectAuditReport chainPfx true chainExtra
  unless repChain.errors.isEmpty && repChain.svmAudLoc > 0 do
    throwError s!"Positive GoodChainProg FAILED: {repChain.errors} / {repChain.summary}"
  let (chainReach, chainBad) :=
    walkReach env chainPfx [`LeanSVM.Svm.CheckerTest.GoodChainProg.Audit.Ref] false chainExtra
  unless chainBad.isEmpty &&
         chainReach.contains `LeanSVM.Svm.ChainRefines &&
         chainReach.contains `LeanSVM.Svm.ChainExecSpec &&
         chainReach.contains `LeanSVM.Svm.RawOutcome &&
         chainReach.contains `LeanSVM.Svm.serializeTxWithRodata &&
         chainReach.contains `LeanSVM.Svm.overlayRodata do
    throwError s!"Svm.Chain intra-module reach check FAILED: bad={chainBad}"
  -- (z) Deployed program (`extraAllowed`) may reach the 9 SDK runtime modules (counted in `SvmAud`),
  --     while `Audit` directly reaching `LeanSVM.CPI` or `LeanSVM.Verify.QueryByte` is still rejected
  assertAuditErr "direct CPI reach from Audit" `LeanSVMCheckerNeg.BadDirectCpiAuditProg
    "reaches forbidden constant"
  assertAuditErr "direct QueryByte reach from Audit" `LeanSVMCheckerNeg.BadDirectQueryByteAuditProg
    "reaches forbidden constant"
  let depMod := `LeanSVM.Svm.CheckerPosFixtures.DeployedProg
  let depPfx := `LeanSVMCheckerNeg.GoodDeployedProg
  let repDep ← collectAuditReport depPfx true [depMod]
  unless repDep.errors.isEmpty && repDep.progImplLoc > 0 && repDep.svmAudLoc > 0 do
    throwError s!"Positive GoodDeployedProg FAILED: {repDep.errors} / {repDep.summary}"
  let (depReach, depBad) :=
    walkReach env depPfx [`LeanSVMCheckerNeg.GoodDeployedProg.Audit.AllPromises] false [depMod]
  unless depBad.isEmpty &&
         depReach.contains `LeanSVM.CPI.TOKEN_2022_W0 &&
         depReach.contains `LeanSVM.Token2022.keyIsToken2022 &&
         depReach.contains `LeanSVM.Verify.Query.ByteUpdate.offset &&
         depReach.contains `LeanSVM.loadU64 do
    throwError s!"DeployedProg runtime reach check FAILED: bad={depBad}"
  -- Overlap negative test: passing a `<pfx>.Audit.*` module in `extraAllowed` must NOT grant
  -- it `svmProgramRuntimeMods` reach to `LeanSVM.CPI` (neither in `walkReach` nor `collectAuditErrors`)
  let negPfx := `LeanSVM.Svm.CheckerNegFixtures
  let negAuditMod := `LeanSVM.Svm.CheckerNegFixtures.Audit
  let (_, overlapBad) :=
    walkReach env negPfx [`LeanSVM.Svm.CheckerNegFixtures.Audit.cpiLeak] false [negAuditMod]
  unless overlapBad.any (fun p => p.2 == `LeanSVM.CPI.TOKEN_2022_W0) do
    throwError s!"Overlap Audit-in-extraAllowed walkReach test FAILED: bad={overlapBad}"
  let overlapErrs ← collectAuditErrors negPfx false [negAuditMod]
  unless hasErr overlapErrs "Audit.cpiLeak reaches forbidden constant" &&
         hasErr overlapErrs "LeanSVM.CPI.TOKEN_2022_W0" do
    throwError s!"Overlap Audit-in-extraAllowed collectAuditErrors FAILED: {overlapErrs}"
  if isAllowedImport negPfx "Impl" negAuditMod [negAuditMod] then
    throwError "Overlap Audit-in-extraAllowed isAllowedImport for Impl FAILED"

/-! ### 3b. `#128` Blocker `#32` (`ImplInAudit` Accounting + `strictAuditImports`) Tests -/

namespace ImplVocabLeakProg

def Impl.noopStep (_ : Ix) (db : Db) : Except Nat Db := .ok db

/-- A declared handler is not counted as vocabulary of the promises. -/
def Impl.dslHandler : LeanSVM.Verify.DslMultiWrite.VerifiedHandlerN 1 (Fin 1) 8 UInt64 UInt64 :=
  { targets := fun _ => 0
    specs := []
    read := pure 0
    compute := fun x _ => pure x
    fields := fun _ _ _ _ => LeanSVM.Writes.nil
    event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩ }

/-- The same behind an `abbrev` of the user. -/
abbrev Impl.CustomHandlerAlias (ι : Type) := LeanSVM.Verify.DslMultiWrite.VerifiedHandlerN 1 ι 8 UInt64 UInt64

def Impl.dslAliasHandler : Impl.CustomHandlerAlias (Fin 1) := Impl.dslHandler

/-- Regression (`#32` P1-2): `Except` mentioning `Db` ONLY in the error arg is NOT a step handler
    and must be flagged as leaked `Impl` vocabulary! -/
def Impl.badExceptErr (_ : Nat) : Except Db Nat := .ok 0

def Impl.leakedHelper (x : Nat) : Nat :=
  x + 1

def Impl.leakedTrans (x : Nat) : Nat :=
  Impl.leakedHelper x + 2

def Impl.extraLeaked (x : Nat) : Nat :=
  x + 7

def Impl.hiddenBehindExtraHandler (x : Nat) : Nat :=
  x + 9

def Impl.hiddenBehindDeclaredHandler (_ : Fin 1) : Fin 1 := 0

def Audit.NoopOk (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.noopStep db post → (db p).owner = p → (post p).owner = p

def Audit.NoopOkNV : Prop :=
  LeanSVM.Svm.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.noopStep x.2.2.1 x.2.2.2)
    (fun x => (x.2.2.1 x.2.1).owner = x.2.1 → (x.2.2.2 x.2.1).owner = x.2.1)
    (fun x => x.2.2.1 = x.2.2.2)

def Audit.DslHandlersRef (x : Nat) : Prop :=
  1 ≤ x → Impl.dslHandler.targets 0 = 0 ∧ Impl.dslAliasHandler.targets 0 = 0

def Audit.DslHandlersRefNV : Prop :=
  LeanSVM.Svm.Witnessed (fun x : Nat => 1 ≤ x)
    (fun _ => Impl.dslHandler.targets 0 = 0 ∧ Impl.dslAliasHandler.targets 0 = 0)
    (fun x => x = 1)

def Audit.BadExceptRef (x : Nat) : Prop :=
  1 ≤ x → Impl.badExceptErr x = .ok 0

def Audit.BadExceptRefNV : Prop :=
  LeanSVM.Svm.Witnessed (fun x : Nat => 1 ≤ x)
    (fun x => Impl.badExceptErr x = .ok 0) (fun x => x = 1)

def Audit.LeakedPos (x : Nat) : Prop := 1 ≤ x → 0 < Impl.leakedTrans x

def Audit.LeakedPosNV : Prop :=
  LeanSVM.Svm.Witnessed (fun x : Nat => 1 ≤ x) (fun x => 0 < Impl.leakedTrans x) (fun x => x = 1)

def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.NoopOk W p db post) ∧ Audit.NoopOkNV ∧
  (∀ x, Audit.DslHandlersRef x) ∧ Audit.DslHandlersRefNV ∧
  (∀ x, Audit.BadExceptRef x) ∧ Audit.BadExceptRefNV ∧
  (∀ x, Audit.LeakedPos x) ∧ Audit.LeakedPosNV

theorem Proofs.noop_ok (W : World) (p : Key) (db post : Db) : Audit.NoopOk W p db post := by
  intro hR hOwn0
  exact LeanSVM.Svm.Reach.preserves_inv (Inv := fun d => (d p).owner = p)
    (fun _ d d' _ hOk hInv => by
      simp only [Impl.noopStep] at hOk
      injection hOk with hEq
      subst hEq
      exact hInv)
    (fun q ix d d' hNe hOk hInv => by
      have hRule := (W q).2 ix d d' hOk p
      have hNeQ : (d p).owner ≠ q := by
        rw [hInv]
        exact hNe.symm
      rw [(hRule.1 hNeQ).1, hInv])
    hR hOwn0

theorem Proofs.noop_ok_nv : Audit.NoopOkNV := by
  let W : World := fun _ => ⟨fun _ db => .ok db, fun _ _ _ h => by
    injection h with hEq
    subst hEq
    intro k
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hNe => absurd rfl hNe⟩⟩
  let p : Key := keyOf 1
  let db : Db := fun _ => ⟨p, 0, ByteArray.empty⟩
  exact LeanSVM.Svm.Witnessed.of_promise
    (fun x hR => Proofs.noop_ok x.1 x.2.1 x.2.2.1 x.2.2.2 hR)
    (W, p, db, db) (Reach.refl db) rfl

theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Proofs.noop_ok, Proofs.noop_ok_nv,
    fun _ _ => ⟨rfl, rfl⟩,
    LeanSVM.Svm.Witnessed.of_promise (fun _ _ => ⟨rfl, rfl⟩) 1 (Nat.le_refl 1) rfl,
    fun _ _ => rfl,
    LeanSVM.Svm.Witnessed.of_promise (fun _ _ => rfl) 1 (Nat.le_refl 1) rfl,
    fun _ _ => Nat.zero_lt_succ _,
    LeanSVM.Svm.Witnessed.of_promise (fun _ _ => Nat.zero_lt_succ _) 1 (Nat.le_refl 1) rfl⟩

end ImplVocabLeakProg

/-- Deployed-program helper outside `ImplVocabLeakProg` that relays an `Impl` helper (`#32` P1-2). -/
def extraAllowedRelay (x : Nat) : Nat :=
  ImplVocabLeakProg.Impl.extraLeaked x

/-- Deployed-program handler outside `ImplVocabLeakProg`: traversal must stop at `@[svm_handler]`. -/
@[svm_handler]
def extraAllowedHandler (_ : Ix) (db : Db) : Except Nat Db :=
  let _ := ImplVocabLeakProg.Impl.hiddenBehindExtraHandler 0
  .ok db

/-- A `Handler` of the deployed program: traversal must stop here without `@[svm_handler]`. -/
def extraAllowedDeclared (_ : UInt64) : LeanSVM.Verify.Handler 1 (Fin 1) 8 UInt64 UInt64 :=
  { targets := ImplVocabLeakProg.Impl.hiddenBehindDeclaredHandler
    specs := []
    read := pure 0
    compute := fun x _ => pure x
    fields := fun _ _ _ _ => LeanSVM.Writes.nil
    event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩ }

def ImplVocabLeakProg.Audit.ExtraBridgeRoot (x : Nat) (db : Db) : Prop :=
  extraAllowedRelay x > 0 ∧ extraAllowedHandler ⟨0, #[], #[], #[], ByteArray.empty, 0⟩ db = .ok db

/-- Not in `Audit`: the reach rule refuses `SolanaM` in a report without program modules. -/
def declaredBridgeRoot : Prop := (extraAllowedDeclared 0).targets 0 = 0

#eval show CommandElabM Unit from do
  let leakPfx := `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg
  let goodPfx := `LeanSVM.Svm.CheckerTest.GoodWitnessedProg
  -- (a) Backward-compatible default: 0 errors, non-handler Impl vocab counted in `ImplInAudit`,
  --     declared handlers (`noopStep`, `dslHandler`, `dslAliasHandler`) excluded,
  --     while `badExceptErr` (`Except Db Nat`, `Db` in error arg) IS counted!
  let repLeak ← collectAuditReport leakPfx true
  unless repLeak.errors.isEmpty do
    throwError s!"#32 default ImplVocabLeakProg should be backward-compatible, got: {repLeak.errors}"
  unless repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.leakedTrans &&
         repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.leakedHelper &&
         repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.badExceptErr &&
         !repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.noopStep &&
         !repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.dslHandler &&
         !repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.dslAliasHandler do
    throwError s!"#32 implInAuditDecls mismatch: {repLeak.implInAuditDecls}"
  unless repLeak.implInAuditLoc > 0 && hasSubstr repLeak.summary s!"ImplInAudit={repLeak.implInAuditLoc}" do
    throwError s!"#32 implInAuditLoc / summary mismatch: loc={repLeak.implInAuditLoc} summary={repLeak.summary}"
  -- (b) Strict param (`forbidAuditImportImpl := true`): flags leaked helpers & badExceptErr,
  --     NOT noopStep / dslHandler / dslAliasHandler
  let strictErrs ← collectAuditErrors leakPfx true [] (forbidAuditImportImpl := true)
  unless hasErr strictErrs "AUDIT_VOCAB RULE" &&
         hasErr strictErrs "Impl.leakedTrans" &&
         hasErr strictErrs "Impl.leakedHelper" &&
         hasErr strictErrs "Impl.badExceptErr" &&
         !hasErr strictErrs "Impl.noopStep" &&
         !hasErr strictErrs "Impl.dslHandler" &&
         !hasErr strictErrs "Impl.dslAliasHandler" do
    throwError s!"#32 strict forbidAuditImportImpl test FAILED: {strictErrs}"
  -- (c) `walkImplInAudit` traverses through `extraAllowed` deployed-program modules while still
  --     stopping at handler boundaries (`#32` P1-2)
  let env ← getEnv
  let instNames := (Meta.instanceExtension.getState env).instanceNames
  let extraVocab := walkImplInAudit env leakPfx instNames
    [`LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Audit.ExtraBridgeRoot, ``declaredBridgeRoot] [env.mainModule]
  unless extraVocab.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.extraLeaked &&
         !extraVocab.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.hiddenBehindExtraHandler &&
         !extraVocab.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.hiddenBehindDeclaredHandler do
    throwError s!"#32 extraAllowed walkImplInAudit test FAILED: {extraVocab.toList}"
  -- (d) Clean program (only handler ref in Audit) passes strict mode with ImplInAudit=0
  let repGoodStrict ← collectAuditReport goodPfx true [] (forbidAuditImportImpl := true)
  unless repGoodStrict.errors.isEmpty && repGoodStrict.implInAuditDecls.isEmpty &&
         repGoodStrict.implInAuditLoc == 0 do
    throwError
      s!"#32 clean GoodWitnessedProg strict FAILED: errs={repGoodStrict.errors} decls={repGoodStrict.implInAuditDecls}"

section StrictAuditImportsOptionTest
set_option leanSvm.checker.strictAuditImports true in
#eval show CommandElabM Unit from do
  let optErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg true
  unless hasErr optErrs "AUDIT_VOCAB RULE" && hasErr optErrs "Impl.leakedTrans" do
    throwError s!"#32 leanSvm.checker.strictAuditImports option test FAILED: {optErrs}"
end StrictAuditImportsOptionTest

/-! ### 3c. `#171` `Except Nat Db` Guard-Helper Bypass Regression Tests -/

namespace GuardHelperBypassProg

def Impl.authRule (k : Key) (db : Db) : Bool :=
  decide ((db k).owner = k)

def Impl.ownerOk (k : Key) (db : Db) : Except Nat Db :=
  if Impl.authRule k db then .ok db else .error 1

def Impl.stepSecret (x : Nat) : Nat := x + 1

def Impl.step (_ : Ix) (db : Db) : Except Nat Db :=
  let _ := Impl.stepSecret 0
  .ok db

def Impl.hiddenBehindMarked (x : Nat) : Nat := x + 2

@[svm_handler]
def Impl.markedHandler (_ : Ix) (db : Db) : Except Nat Db :=
  let _ := Impl.hiddenBehindMarked 0
  .ok db

def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.ownerOk p db = .ok db → Impl.ownerOk p post = .ok post

def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Witnessed
    (fun x : World × Key × Db × Db =>
      Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2 ∧
      Impl.ownerOk x.2.1 x.2.2.1 = .ok x.2.2.1)
    (fun x => Impl.ownerOk x.2.1 x.2.2.2 = .ok x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)

def Audit.MarkedOk (ix : Ix) (db : Db) : Prop :=
  (db 0).owner = 0 → ∃ post, Impl.markedHandler ix db = .ok post

def Audit.MarkedOkNV : Prop :=
  LeanSVM.Svm.Witnessed
    (fun x : Ix × Db => (x.2 0).owner = 0)
    (fun x => ∃ post, Impl.markedHandler x.1 x.2 = .ok post)
    (fun x => x.1.slot = 0)

def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV ∧
  (∀ ix db, Audit.MarkedOk ix db) ∧ Audit.MarkedOkNV

private theorem Proofs.ownerOk_iff (k : Key) (db : Db) :
    Impl.ownerOk k db = .ok db ↔ (db k).owner = k := by
  simp only [Impl.ownerOk, Impl.authRule]
  by_cases h : (db k).owner = k
  · simp [h]
  · simp [h]

theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) :
    Audit.OwnerKept W p db post := by
  intro hR hOwn0
  have hInv0 : (db p).owner = p := (Proofs.ownerOk_iff p db).mp hOwn0
  have hInv1 : (post p).owner = p := LeanSVM.Svm.Reach.preserves_inv
    (Inv := fun d => (d p).owner = p)
    (fun _ d d' _ hOk hInv => by
      simp only [Impl.step] at hOk
      injection hOk with hEq
      subst hEq
      exact hInv)
    (fun q ix d d' hNe hOk hInv => by
      have hRule := (W q).2 ix d d' hOk p
      have hNeQ : (d p).owner ≠ q := by
        rw [hInv]
        exact hNe.symm
      rw [(hRule.1 hNeQ).1, hInv])
    hR hInv0
  exact (Proofs.ownerOk_iff p post).mpr hInv1

theorem Proofs.owner_kept_nv : Audit.OwnerKeptNV := by
  let W : World := fun _ => ⟨fun _ db => .ok db, fun _ _ _ h => by
    injection h with hEq
    subst hEq
    intro k
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hNe => absurd rfl hNe⟩⟩
  let p : Key := keyOf 1
  let db : Db := fun _ => ⟨p, 0, ByteArray.empty⟩
  exact LeanSVM.Svm.Witnessed.of_promise
    (fun x hPre => Proofs.owner_kept x.1 x.2.1 x.2.2.1 x.2.2.2 hPre.1 hPre.2)
    (W, p, db, db) ⟨Reach.refl db, (Proofs.ownerOk_iff p db).mpr rfl⟩ rfl

theorem Proofs.marked_ok (ix : Ix) (db : Db) : Audit.MarkedOk ix db := by
  intro _
  exact ⟨db, rfl⟩

theorem Proofs.marked_ok_nv : Audit.MarkedOkNV := by
  let ix : Ix := ⟨0, #[], #[], #[], ByteArray.empty, 0⟩
  let db : Db := fun _ => ⟨0, 0, ByteArray.empty⟩
  exact LeanSVM.Svm.Witnessed.of_promise
    (fun x hPre => Proofs.marked_ok x.1 x.2 hPre)
    (ix, db) rfl rfl

theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Proofs.owner_kept, Proofs.owner_kept_nv, Proofs.marked_ok, Proofs.marked_ok_nv⟩

end GuardHelperBypassProg

namespace CheatReachProg

def Impl.cheatRule (k : Key) (db : Db) : Bool :=
  decide ((db k).owner = k)

def Impl.cheatStep (ix : Ix) (db : Db) : Except Nat Db :=
  if Impl.cheatRule (ix.key 0) db then .ok db else .error 2

def Audit.CheatOk (W : World) (p : Key) (ix : Ix) (db post : Db) : Prop :=
  Reach W p Impl.cheatStep db post → Impl.cheatStep ix db = .ok db →
    (db p).owner = p → (post p).owner = p

def Audit.CheatOkNV : Prop :=
  LeanSVM.Svm.Witnessed
    (fun x : World × Key × Ix × Db × Db =>
      Reach x.1 x.2.1 Impl.cheatStep x.2.2.2.1 x.2.2.2.2 ∧
      Impl.cheatStep x.2.2.1 x.2.2.2.1 = .ok x.2.2.2.1 ∧
      (x.2.2.2.1 x.2.1).owner = x.2.1)
    (fun x => (x.2.2.2.2 x.2.1).owner = x.2.1)
    (fun x => x.2.2.2.1 = x.2.2.2.2)

def Audit.AllPromises : Prop :=
  (∀ W p ix db post, Audit.CheatOk W p ix db post) ∧ Audit.CheatOkNV

theorem Proofs.cheat_ok (W : World) (p : Key) (ix : Ix) (db post : Db) :
    Audit.CheatOk W p ix db post := by
  intro hR _ hInv0
  exact LeanSVM.Svm.Reach.preserves_inv
    (Inv := fun d => (d p).owner = p)
    (fun _ d d' _ hOk hInv => by
      simp only [Impl.cheatStep] at hOk
      split at hOk
      · injection hOk with hEq
        subst hEq
        exact hInv
      · cases hOk)
    (fun q ix' d d' hNe hOk hInv => by
      have hRule := (W q).2 ix' d d' hOk p
      have hNeQ : (d p).owner ≠ q := by
        rw [hInv]
        exact hNe.symm
      rw [(hRule.1 hNeQ).1, hInv])
    hR hInv0

theorem Proofs.cheat_ok_nv : Audit.CheatOkNV := by
  let W : World := fun _ => ⟨fun _ db => .ok db, fun _ _ _ h => by
    injection h with hEq
    subst hEq
    intro k
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hNe => absurd rfl hNe⟩⟩
  let p : Key := keyOf 1
  let ix : Ix := ⟨p, #[p], #[true], #[true], ByteArray.empty, 0⟩
  let db : Db := fun _ => ⟨p, 0, ByteArray.empty⟩
  exact LeanSVM.Svm.Witnessed.of_promise
    (fun x hPre => Proofs.cheat_ok x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 hPre.1 hPre.2.1 hPre.2.2)
    (W, p, ix, db, db) ⟨Reach.refl db, rfl, rfl⟩ rfl

theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Proofs.cheat_ok, Proofs.cheat_ok_nv⟩

end CheatReachProg

#eval show CommandElabM Unit from do
  let guardPfx := `LeanSVM.Svm.CheckerTest.GuardHelperBypassProg
  let repGuard ← collectAuditReport guardPfx true
  unless repGuard.errors.isEmpty do
    throwError s!"#171 GuardHelperBypassProg default should pass, got: {repGuard.errors}"
  unless repGuard.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.GuardHelperBypassProg.Impl.ownerOk &&
         repGuard.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.GuardHelperBypassProg.Impl.authRule &&
         !repGuard.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.GuardHelperBypassProg.Impl.step &&
         !repGuard.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.GuardHelperBypassProg.Impl.stepSecret &&
         !repGuard.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.GuardHelperBypassProg.Impl.markedHandler &&
         !repGuard.implInAuditDecls.contains
           `LeanSVM.Svm.CheckerTest.GuardHelperBypassProg.Impl.hiddenBehindMarked do
    throwError s!"#171 GuardHelperBypassProg implInAuditDecls mismatch: {repGuard.implInAuditDecls}"
  unless repGuard.implInAuditLoc > 0 do
    throwError s!"#171 expected implInAuditLoc > 0, got {repGuard.implInAuditLoc}"
  let guardStrictErrs ← collectAuditErrors guardPfx true [] (forbidAuditImportImpl := true)
  unless hasErr guardStrictErrs "AUDIT_VOCAB RULE" &&
         hasErr guardStrictErrs "Impl.ownerOk" &&
         hasErr guardStrictErrs "Impl.authRule" &&
         !hasErr guardStrictErrs "Impl.step" &&
         !hasErr guardStrictErrs "Impl.stepSecret" &&
         !hasErr guardStrictErrs "Impl.markedHandler" &&
         !hasErr guardStrictErrs "Impl.hiddenBehindMarked" do
    throwError s!"#171 GuardHelperBypassProg strict failed: {guardStrictErrs}"
  -- Negative anti-spoof: using a Reach step helper outside Reach must NOT hide it or its callees
  let cheatPfx := `LeanSVM.Svm.CheckerTest.CheatReachProg
  let cheatStrictErrs ← collectAuditErrors cheatPfx true [] (forbidAuditImportImpl := true)
  unless hasErr cheatStrictErrs "AUDIT_VOCAB RULE" &&
         hasErr cheatStrictErrs "Impl.cheatStep" &&
         hasErr cheatStrictErrs "Impl.cheatRule" do
    throwError s!"#171 CheatReachProg strict failed: {cheatStrictErrs}"

section StrictAuditImportsGuardHelperTest
set_option leanSvm.checker.strictAuditImports true in
#eval show CommandElabM Unit from do
  let optErrs ← collectAuditErrors `LeanSVM.Svm.CheckerTest.GuardHelperBypassProg true
  unless hasErr optErrs "AUDIT_VOCAB RULE" &&
         hasErr optErrs "Impl.ownerOk" &&
         hasErr optErrs "Impl.authRule" do
    throwError s!"#171 strictAuditImports option test FAILED: {optErrs}"
end StrictAuditImportsGuardHelperTest

#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.")

end LeanSVM.Svm.CheckerTest
