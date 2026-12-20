import LeanSVM.Svm.Spec
import LeanSVM.Svm.Decl
import LeanSVM.Svm.Chain
import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerNegFixtures
import LeanSVM.Verify.Hygiene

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
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.noopStep x.2.2.1 x.2.2.2)
    (fun x => (x.2.2.1 x.2.1).owner = x.2.1 → (x.2.2.2 x.2.1).owner = x.2.1)
    (fun x => x.2.1 ≠ 0)

def Audit.DeclSurfaceOk : Prop :=
  ∀ s : LeanSVM.Svm.Decl.AccountSpec Unit, s.minSize = s.minSize

def Audit.DeclSurfaceOkNV : Prop :=
  ∃ s : LeanSVM.Svm.Decl.AccountSpec Unit, s.minSize = 0

def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.NoopPreserves W p db post) ∧ Audit.NoopPreservesNV ∧
  Audit.DeclSurfaceOk ∧ Audit.DeclSurfaceOkNV

theorem Proofs.noop_preserves (W : World) (p : Key) (db post : Db) :
    Audit.NoopPreserves W p db post := by
  intro hR hOwn0
  exact LeanSVM.Svm.Decl.Reach.preserves_inv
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
  exact LeanSVM.Svm.Decl.Witnessed.of_promise
    (fun x hR => Proofs.noop_preserves x.1 x.2.1 x.2.2.1 x.2.2.2 hR)
    (W, p, db, db) (Reach.refl db) (by decide)

theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Proofs.noop_preserves, Proofs.noop_preserves_nv, fun _ => rfl, ⟨{}, rfl⟩⟩

end GoodWitnessedProg

namespace GoodSplCpiProg

def Impl.splCall : LeanSVM.Svm.Decl.SplTransferCall (Fin 6) UInt64 UInt64 where
  tokProg  := 2
  src      := 3
  mint     := 4
  dst      := 5
  auth     := .pda 5 0x5641554C 0 (fun _ => 255)
  amount   := fun _ amt => amt
  decimals := fun _ => 6

def Impl.withdrawHandler : LeanSVM.Svm.Decl.VerifiedCpiHandler2 (Fin 6) 8 UInt64 UInt64 where
  first    := 0
  second   := 1
  specs    := []
  errAlias := 4
  read     := LeanSVM.Verify.Query.arg 0
  compute  := fun amt _ => pure amt
  fields₁  := fun _ _ _ => LeanSVM.Writes.nil
  fields₂  := fun _ _ _ => LeanSVM.Writes.nil
  after    := LeanSVM.Svm.Decl.splAfter Impl.splCall

def Audit.SplForeignProtected (x : LeanSVM.Svm.Decl.QueryInputs (Fin 6)) (slot : UInt64)
    (db : LeanSVM.Verify.HandlerContract.AccountDb) (owner : LeanSVM.Verify.Pubkey) : Prop :=
  x.key 2 ≠ owner →
    (Impl.withdrawHandler.splBody Impl.splCall x slot db).Foreign owner
      (Impl.splCall.childScope x).program

def Audit.SplForeignProtectedNV : Prop :=
  ∃ (x : LeanSVM.Svm.Decl.QueryInputs (Fin 6)) (slot : UInt64)
    (db : LeanSVM.Verify.HandlerContract.AccountDb) (owner : LeanSVM.Verify.Pubkey),
    (db (x.key 0)).owner = owner ∧
    x.key 2 ≠ owner ∧
    (Impl.withdrawHandler.eval x slot).isOk = true ∧
    (Impl.withdrawHandler.splBody Impl.splCall x slot db).Foreign owner
      (Impl.splCall.childScope x).program

def Audit.AllPromises : Prop :=
  (∀ x slot db owner, Audit.SplForeignProtected x slot db owner) ∧ Audit.SplForeignProtectedNV

theorem Proofs.spl_foreign_protected (x : LeanSVM.Svm.Decl.QueryInputs (Fin 6)) (slot : UInt64)
    (db : LeanSVM.Verify.HandlerContract.AccountDb) (owner : LeanSVM.Verify.Pubkey) :
    Audit.SplForeignProtected x slot db owner :=
  fun hNe => Impl.withdrawHandler.splBody_foreign Impl.splCall x slot db hNe

theorem Proofs.spl_foreign_protected_nv : Audit.SplForeignProtectedNV := by
  let owner : LeanSVM.Verify.Pubkey := ⟨99, 0, 0, 0⟩
  let x : LeanSVM.Svm.Decl.QueryInputs (Fin 6) :=
    { key := fun i => ⟨i.val.toUInt64 + 1, 0, 0, 0⟩
      acct := fun i => ⟨⟨i.val.toUInt64 + 1, 0, 0, 0⟩, ⟨9, 0, 0, 0⟩, 1, ByteArray.empty, false⟩
      writable := fun _ => true
      signer := fun _ => false
      ix := ⟨Array.replicate 8 1⟩
      pid := ⟨9, 0, 0, 0⟩ }
  let db : LeanSVM.Verify.HandlerContract.AccountDb := fun k => ⟨k, owner, 1, ByteArray.empty, false⟩
  have hNe : x.key 2 ≠ owner := by decide
  have hEv : (Impl.withdrawHandler.eval x 0).isOk = true := rfl
  exact ⟨x, 0, db, owner, rfl, hNe, hEv, Proofs.spl_foreign_protected x 0 db owner hNe⟩

theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Proofs.spl_foreign_protected, Proofs.spl_foreign_protected_nv⟩

end GoodSplCpiProg

namespace GoodWitnessKitProg

def Impl.kMint : LeanSVM.Verify.Pubkey := ⟨1, 0, 0, 0⟩
def Impl.kOwner : LeanSVM.Verify.Pubkey := ⟨2, 0, 0, 0⟩
def Impl.kVault : LeanSVM.Verify.Pubkey := ⟨3, 0, 0, 0⟩

def Impl.splBuf (amt : UInt64) : ByteArray :=
  LeanSVM.Svm.Decl.patchFieldList 165
    [(0, LeanSVM.Svm.Decl.pubkeyToBytes Impl.kMint),
     (32, LeanSVM.Svm.Decl.pubkeyToBytes Impl.kOwner),
     (64, LeanSVM.Svm.Decl.u64ToLeBytes amt),
     (108, [1])]

def Impl.portfolioZero : ByteArray :=
  LeanSVM.Svm.Decl.mkZeroBytes 976

def Impl.vaultAcct (amt : UInt64) : LeanSVM.Verify.ChainAcct :=
  ⟨Impl.kVault, LeanSVM.Verify.splTokenProgId, 2039280, Impl.splBuf amt, false⟩

def Impl.sampleChain (amt : UInt64) : LeanSVM.Verify.Chain :=
  LeanSVM.Svm.Decl.mkChain [(Impl.kVault, Impl.vaultAcct amt)] 42

def Audit.VaultBufWellFormed (amt : UInt64) : Prop :=
  (Impl.splBuf amt).size = 165 ∧
  Impl.portfolioZero.size = 976 ∧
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

theorem Proofs.vault_buf_well_formed (amt : UInt64) : Audit.VaultBufWellFormed amt :=
  ⟨LeanSVM.Svm.WitnessKit.size_patchFieldList 165 _,
   LeanSVM.Svm.WitnessKit.size_mkZeroBytes 976,
   LeanSVM.Svm.WitnessKit.mkChain_lookup_hit rfl,
   rfl⟩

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
  ⟨LeanSVM.Svm.Decl.succeeded_of_run rfl, LeanSVM.Svm.Decl.failed_of_run rfl⟩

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
def Audit.P1NV : Prop := Witnessed (fun x : Nat => x = x) (fun x => x = 1) (fun x => x = 1)
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨Nat.add_zero, ⟨1, rfl, rfl, rfl⟩⟩

end BadWitnessedTautEqProg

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

namespace BadFalseBinderWitProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ _ : False, 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : 1 + 1 = 2 := rfl

end BadFalseBinderWitProg

namespace BadMissingCompleteProg

def Audit.P1 : Prop := ∀ n : Nat, n + 0 = n
def Audit.P1NV : Prop := ∃ n : Nat, n + 1 = 2
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV

end BadMissingCompleteProg

namespace GoodNePromProg

def Audit.P1 : Prop := (0 : Nat) ≠ (1 : Nat)
def Audit.P1NV : Prop := ∃ n : Nat, n = 0 ∧ n ≠ 1
def Audit.AllPromises : Prop := Audit.P1 ∧ Audit.P1NV
theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨show (0 : Nat) ≠ (1 : Nat) from by decide, ⟨0, rfl, by decide⟩⟩

end GoodNePromProg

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
    ("False-binder Exists witness", `LeanSVM.Svm.CheckerTest.BadFalseBinderWitProg)
  ] do
    assertAuditErr lbl pfx "has trivial/non-existential body"
  assertAuditErr "vacuous 0=1 promise" `LeanSVM.Svm.CheckerTest.BadVacEqPromProg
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
         isAllowedImport p "Audit" `LeanSVM.Svm.WitnessKit &&
         !isAllowedImport p "Audit" `LeanSVM.Verify.QueryByte &&
         !isAllowedImport p "Audit" `LeanSVM.Verify.SymExec &&
         !isAllowedImport p "Audit" `DemoProg.Proofs.Evil [`DemoProg.Proofs.Evil] &&
         !isAllowedImport p "Audit" `OtherProg.Proofs.Evil [`OtherProg.Proofs.Evil] &&
         !isAllowedImport p "Audit" `LeanSVM.Svm.Checker [`LeanSVM.Svm.Checker] &&
         !isAllowedImport p "Audit" `LeanSVM.Svm.Checker.Sub [`LeanSVM.Svm.Checker.Sub] &&
         !isAllowedImport p "Audit" `LeanSVM.Verify.Hygiene [`LeanSVM.Verify.Hygiene] do
    throwError "Extra allowed modules unit test FAILED"
  assertAuditErr "forbidden Verify extraAllowed" goodPfx "extra allowed module"
    [`LeanSVM.Verify.Hygiene]
  assertAuditErr "forbidden Checker.Sub extraAllowed" goodPfx "extra allowed module"
    [`LeanSVM.Svm.Checker.Sub]
  -- (r) Positive `Witnessed` + `Witnessed.of_promise` + `Reach.preserves_inv` + `Svm.Decl` surface
  let repWit ← collectAuditReport `LeanSVM.Svm.CheckerTest.GoodWitnessedProg true
  unless repWit.errors.isEmpty && repWit.deadImpl.isEmpty && repWit.deadProofs.isEmpty &&
         repWit.svmAudLoc > 0 && repWit.numPromises == 2 && repWit.numWitnesses == 2 do
    throwError s!"Positive GoodWitnessedProg FAILED: {repWit.errors} / {repWit.summary}"
  -- (s) Positive `ProgImpl` counting reached `extraAllowed` module (`LeanSVM.Types`)
  let repProg ← collectAuditReport `LeanSVM.Svm.CheckerTest.GoodProgImplProg true [`LeanSVM.Types]
  unless repProg.errors.isEmpty && repProg.progImplLoc > 0 &&
         hasSubstr repProg.summary s!"ProgImpl={repProg.progImplLoc}" do
    throwError s!"Positive GoodProgImplProg FAILED: {repProg.errors} / {repProg.summary}"
  -- (t) Dead-decl diagnostics (`deadImpl` catches `Impl.instructionTag`, `deadProofs` catches unused)
  let repDead ← collectAuditReport `LeanSVM.Svm.CheckerTest.DeadDeclsProg true
  unless repDead.errors.isEmpty do
    throwError s!"DeadDeclsProg unexpectedly had errors: {repDead.errors}"
  unless repDead.deadImpl == #[`LeanSVM.Svm.CheckerTest.DeadDeclsProg.Impl.instructionTag] &&
         repDead.deadProofs == #[`LeanSVM.Svm.CheckerTest.DeadDeclsProg.Proofs.unusedLemma] do
    throwError s!"DeadDeclsProg mismatch: impl={repDead.deadImpl} proofs={repDead.deadProofs}"
  -- (u) Positive declarative `SplTransferCall` + `splAfter` inside `VerifiedCpiHandler2`
  let repSpl ← collectAuditReport `LeanSVM.Svm.CheckerTest.GoodSplCpiProg true
  unless repSpl.errors.isEmpty && repSpl.deadImpl.isEmpty && repSpl.deadProofs.isEmpty &&
         repSpl.svmAudLoc > 0 && repSpl.numPromises == 1 && repSpl.numWitnesses == 1 do
    throwError s!"Positive GoodSplCpiProg FAILED: {repSpl.errors} / {repSpl.summary}"
  -- (v) Positive `WitnessKit` (`mkZeroBytes`, `patchFieldList`, `mkChain`, `succeeded_of_run`)
  let repWk ← collectAuditReport `LeanSVM.Svm.CheckerTest.GoodWitnessKitProg true
  unless repWk.errors.isEmpty && repWk.deadImpl.isEmpty && repWk.deadProofs.isEmpty &&
         repWk.svmAudLoc > 0 && repWk.numPromises == 1 && repWk.numWitnesses == 1 do
    throwError s!"Positive GoodWitnessKitProg FAILED: {repWk.errors} / {repWk.summary}"
  let patched16 := LeanSVM.Svm.Decl.patchU16 (LeanSVM.Svm.Decl.mkZeroBytes 16) 2 0x1234
  let patched32 := LeanSVM.Svm.Decl.patchU32 patched16 4 0xdeadbeef
  let patched8 := LeanSVM.Svm.Decl.patchU8 patched32 0 0x7f
  unless patched8.size == 16 &&
         LeanSVM.Verify.byteArrayRead patched8 0 == 0x7f &&
         LeanSVM.Verify.byteArrayRead patched8 2 == 0x34 &&
         LeanSVM.Verify.byteArrayRead patched8 3 == 0x12 &&
         LeanSVM.Verify.byteArrayReadU32 patched8 4 == 0xdeadbeef do
    throwError "WitnessKit patchU8/patchU16/patchU32 unit check FAILED"

/-! ### 4. Axiom and Statement-Hygiene Audit of `LeanSVM.Svm.` -/

#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.")

end LeanSVM.Svm.CheckerTest
