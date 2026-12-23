import LeanSVM.Svm.Spec
import LeanSVM.Svm.Decl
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
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.noopStep x.2.2.1 x.2.2.2)
    (fun x => (x.2.2.1 x.2.1).owner = x.2.1 → (x.2.2.2 x.2.1).owner = x.2.1)
    (fun x => x.2.1 ≠ 0)

def Audit.DeclSurfaceOk : Prop :=
  ∀ s : LeanSVM.Svm.Decl.AccountSpec Unit, s.minSize = s.minSize

def Audit.DeclSurfaceOkNV : Prop :=
  ∃ s : LeanSVM.Svm.Decl.AccountSpec Unit, s.minSize = 0

def Audit.PosStep : Prop := ∀ n : Nat, 1 ≤ n → 0 < n

def Audit.PosStepNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed (fun n : Nat => 1 ≤ n) (fun n => 0 < n) (fun n => n = 1)

def Audit.SumPos (a b : Nat) : Prop := 1 ≤ a → 1 ≤ b → 0 < a + b

def Audit.SumPosNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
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
  ⟨Proofs.noop_preserves, Proofs.noop_preserves_nv, fun _ => rfl, ⟨{}, rfl⟩,
    fun _ h => h,
    LeanSVM.Svm.Decl.Witnessed.of_promise (fun _ h => h) 1 (Nat.le_refl 1) rfl,
    fun _ _ ha _ => Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _),
    LeanSVM.Svm.Decl.Witnessed.of_promise
      (fun _ h => Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _))
      (1, 1) ⟨Nat.le_refl 1, Nat.le_refl 1⟩ ⟨rfl, rfl⟩⟩

end GoodWitnessedProg

private def splWitProg : LeanSVM.Verify.Pubkey :=
  ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
private def splWitDex : LeanSVM.Verify.Pubkey :=
  ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
private def splWitUser : LeanSVM.Verify.Pubkey := ⟨11, 0, 0, 0⟩
private def splWitSrc : LeanSVM.Verify.Pubkey := ⟨12, 0, 0, 0⟩
private def splWitMint : LeanSVM.Verify.Pubkey := ⟨13, 0, 0, 0⟩
private def splWitDst : LeanSVM.Verify.Pubkey := ⟨14, 0, 0, 0⟩
private def splWitVaultPda : LeanSVM.Verify.Pubkey :=
  ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩
private def splWitADex : LeanSVM.Verify.ChainAcct :=
  ⟨splWitDex, splWitProg, 1000000, LeanSVM.Svm.Decl.mkZeroBytes 16, false⟩
private def splWitAUser : LeanSVM.Verify.ChainAcct :=
  ⟨splWitUser, splWitProg, 1000000, LeanSVM.Svm.Decl.mkZeroBytes 16, false⟩
private def splWitATok : LeanSVM.Verify.ChainAcct :=
  ⟨LeanSVM.Verify.splTokenProgId, LeanSVM.Verify.systemProgId, 1, ByteArray.empty, true⟩
private def splWitASrc : LeanSVM.Verify.ChainAcct :=
  ⟨splWitSrc, LeanSVM.Verify.splTokenProgId, 2039280,
    LeanSVM.Svm.Decl.patchFieldList 165
      [(0, LeanSVM.Svm.Decl.pubkeyToBytes splWitMint),
       (32, LeanSVM.Svm.Decl.pubkeyToBytes splWitVaultPda),
       (64, LeanSVM.Svm.Decl.u64ToLeBytes 1000),
       (108, [1])], false⟩
private def splWitAMint : LeanSVM.Verify.ChainAcct :=
  ⟨splWitMint, LeanSVM.Verify.splTokenProgId, 1461600,
    LeanSVM.Svm.Decl.patchFieldList 82 [(44, [6, 1])], false⟩
private def splWitADst : LeanSVM.Verify.ChainAcct :=
  ⟨splWitDst, LeanSVM.Verify.splTokenProgId, 2039280,
    LeanSVM.Svm.Decl.patchFieldList 165
      [(0, LeanSVM.Svm.Decl.pubkeyToBytes splWitMint),
       (32, LeanSVM.Svm.Decl.pubkeyToBytes splWitUser),
       (64, LeanSVM.Svm.Decl.u64ToLeBytes 100),
       (108, [1])], false⟩
private def splWitAAuth : LeanSVM.Verify.ChainAcct :=
  ⟨splWitVaultPda, LeanSVM.Verify.systemProgId, 1000000, ByteArray.empty, false⟩
private def splWitChain : LeanSVM.Verify.Chain :=
  LeanSVM.Svm.Decl.mkChain
    [(splWitDex, splWitADex), (splWitUser, splWitAUser), (LeanSVM.Verify.splTokenProgId, splWitATok),
     (splWitSrc, splWitASrc), (splWitMint, splWitAMint), (splWitDst, splWitADst), (splWitVaultPda, splWitAAuth)] 0
private def splWitMetas : List LeanSVM.Verify.TxAccMeta :=
  [⟨splWitDex, true⟩, ⟨splWitUser, true⟩, ⟨LeanSVM.Verify.splTokenProgId, false⟩,
   ⟨splWitSrc, true⟩, ⟨splWitMint, false⟩, ⟨splWitDst, true⟩, ⟨splWitVaultPda, false⟩]
private def splWitIx : ByteArray := ⟨(LeanSVM.Svm.Decl.u64ToLeBytes 250).toArray⟩

private theorem sPre_eq_serializeTx {c : LeanSVM.Verify.Chain}
    {ms : List LeanSVM.Verify.TxAccMeta} {sg : List LeanSVM.Verify.Pubkey}
    {ix : ByteArray} {pid : LeanSVM.Verify.Pubkey} {n : Nat}
    (b : LeanSVM.Verify.TxSlotBundle c ms sg ix pid n) :
    b.sPre = LeanSVM.Verify.serializeTx c ms sg ix pid := rfl

private theorem serializeTx_cpiHandler_eq (c : LeanSVM.Verify.Chain)
    (metas : List LeanSVM.Verify.TxAccMeta) (signers : List LeanSVM.Verify.Pubkey)
    (ix : ByteArray) (pid : LeanSVM.Verify.Pubkey) :
    (LeanSVM.Verify.serializeTx c metas signers ix pid).cpiHandler =
      LeanSVM.defaultCpiHandler := rfl

private theorem serializeTx_callerProgramId_eq (c : LeanSVM.Verify.Chain)
    (metas : List LeanSVM.Verify.TxAccMeta) (signers : List LeanSVM.Verify.Pubkey)
    (ix : ByteArray) (pid : LeanSVM.Verify.Pubkey) :
    (LeanSVM.Verify.serializeTx c metas signers ix pid).callerProgramId =
      LeanSVM.Verify.pubkeyToBytes pid := rfl

private theorem serializeTx_stackSp_eq (c : LeanSVM.Verify.Chain)
    (metas : List LeanSVM.Verify.TxAccMeta) (signers : List LeanSVM.Verify.Pubkey)
    (ix : ByteArray) (pid : LeanSVM.Verify.Pubkey) :
    (LeanSVM.Verify.serializeTx c metas signers ix pid).stackSp =
      LeanSVM.Verify.STACK_MEM_HI := rfl

private theorem splWit_pda_valid :
    LeanSVM.Verify.pdaDerive (LeanSVM.Verify.pda3SeedsBytes 0x746C7664 splWitDex 255)
        (LeanSVM.Verify.pubkeyToBytes splWitProg) =
      LeanSVM.Verify.pubkeyToBytes splWitVaultPda ∧
    LeanSVM.Verify.ConcreteIsOffCurvePda splWitVaultPda :=
  LeanSVM.Verify.createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private theorem splWit_srcAmt : splWitASrc.splAmount = 1000 := by
  simp only [splWitASrc, LeanSVM.Verify.ChainAcct.splAmount, LeanSVM.Verify.byteArrayReadU64,
    LeanSVM.Verify.byteArrayReadU32, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
  decide

private theorem splWit_dstAmt : splWitADst.splAmount = 100 := by
  simp only [splWitADst, LeanSVM.Verify.ChainAcct.splAmount, LeanSVM.Verify.byteArrayReadU64,
    LeanSVM.Verify.byteArrayReadU32, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
  decide

private theorem splWit_facts : LeanSVM.Verify.ConstructiveChainAuto.SplTransferFacts
    splWitASrc splWitAMint splWitADst splWitMint splWitVaultPda 250 6 := by
  refine ⟨rfl, rfl, rfl, LeanSVM.Svm.WitnessKit.size_patchFieldList 165 _,
    LeanSVM.Svm.WitnessKit.size_patchFieldList 82 _, LeanSVM.Svm.WitnessKit.size_patchFieldList 165 _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_, ?_, ?_, rfl, rfl⟩
  · simp only [splWitAMint, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [splWitAMint, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [splWitASrc, LeanSVM.Verify.ChainAcct.splState, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [splWitADst, LeanSVM.Verify.ChainAcct.splState, LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [splWitASrc, LeanSVM.Verify.ChainAcct.splMint, LeanSVM.Verify.byteArrayReadPubkey,
      LeanSVM.Verify.byteArrayReadU64, LeanSVM.Verify.byteArrayReadU32,
      LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [splWitADst, LeanSVM.Verify.ChainAcct.splMint, LeanSVM.Verify.byteArrayReadPubkey,
      LeanSVM.Verify.byteArrayReadU64, LeanSVM.Verify.byteArrayReadU32,
      LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [splWitASrc, LeanSVM.Verify.ChainAcct.splIsNative, LeanSVM.Verify.byteArrayReadU32,
      LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [splWitADst, LeanSVM.Verify.ChainAcct.splIsNative, LeanSVM.Verify.byteArrayReadU32,
      LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [splWitASrc, LeanSVM.Verify.ChainAcct.splOwner, LeanSVM.Verify.byteArrayReadPubkey,
      LeanSVM.Verify.byteArrayReadU64, LeanSVM.Verify.byteArrayReadU32,
      LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · simp only [splWitASrc, LeanSVM.Verify.ChainAcct.splDelegateOpt, LeanSVM.Verify.byteArrayReadU32,
      LeanSVM.Svm.WitnessKit.byteArrayRead_patchFieldList]
    decide
  · rw [splWit_srcAmt]
    change 250 ≤ 1000
    omega
  · rw [splWit_dstAmt]
    change 100 + 250 < 2 ^ 64
    omega

private theorem splWit_lookup0 : splWitChain.acctOrEmpty splWitDex = splWitADex := rfl
private theorem splWit_lookup1 : splWitChain.acctOrEmpty splWitUser = splWitAUser := rfl
private theorem splWit_lookup2 : splWitChain.acctOrEmpty LeanSVM.Verify.splTokenProgId = splWitATok := rfl
private theorem splWit_lookup3 : splWitChain.acctOrEmpty splWitSrc = splWitASrc := rfl
private theorem splWit_lookup4 : splWitChain.acctOrEmpty splWitMint = splWitAMint := rfl
private theorem splWit_lookup5 : splWitChain.acctOrEmpty splWitDst = splWitADst := rfl
private theorem splWit_lookup6 : splWitChain.acctOrEmpty splWitVaultPda = splWitAAuth := rfl

private theorem splWit_setup :
    LeanSVM.Verify.ConstructiveChainAuto.LocalTxSetup splWitChain splWitMetas [] splWitIx splWitProg := by
  have hMaxData : LeanSVM.Verify.MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
  refine ⟨fun m hm => ?_, by decide, by
    show (⟨(LeanSVM.Svm.Decl.u64ToLeBytes 250).toArray⟩ : ByteArray).size ≤ 1232
    decide, by decide⟩
  simp only [splWitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [splWit_lookup0]
    change (LeanSVM.Svm.Decl.mkZeroBytes 16).size ≤ _
    rw [LeanSVM.Svm.WitnessKit.size_mkZeroBytes 16, hMaxData]
    omega
  · rw [splWit_lookup1]
    change (LeanSVM.Svm.Decl.mkZeroBytes 16).size ≤ _
    rw [LeanSVM.Svm.WitnessKit.size_mkZeroBytes 16, hMaxData]
    omega
  · rw [splWit_lookup2]
    exact Nat.zero_le _
  · rw [splWit_lookup3]
    change (LeanSVM.Svm.Decl.patchFieldList 165 _).size ≤ _
    rw [LeanSVM.Svm.WitnessKit.size_patchFieldList 165 _, hMaxData]
    omega
  · rw [splWit_lookup4]
    change (LeanSVM.Svm.Decl.patchFieldList 82 _).size ≤ _
    rw [LeanSVM.Svm.WitnessKit.size_patchFieldList 82 _, hMaxData]
    omega
  · rw [splWit_lookup5]
    change (LeanSVM.Svm.Decl.patchFieldList 165 _).size ≤ _
    rw [LeanSVM.Svm.WitnessKit.size_patchFieldList 165 _, hMaxData]
    omega
  · rw [splWit_lookup6]
    exact Nat.zero_le _

private theorem splWit_exec :
    let b := splWit_setup.slots
    ∃ post : LeanSVM.SvmState,
      LeanSVM.Verify.TxForward.TxExecState
        (LeanSVM.Verify.ConstructiveAuto.transferBalanceWrites (b.slotPtr 3) (b.slotPtr 5))
        (LeanSVM.CPI.tokenTransferCheckedSigned (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 4)
          (b.slotPtr 5) (b.slotPtr 6) 250 6 0x746C7664 (LeanSVM.AccountView.keyPtr (b.slotPtr 0)) 255)
        b.sPre () post := by
  have hTi := splWit_setup.transferInputs (tok := ⟨2, by decide⟩) (src := ⟨3, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨5, by decide⟩) (auth := ⟨6, by decide⟩)
    (srcA := splWitASrc) (mintA := splWitAMint) (dstA := splWitADst)
    (mintKey := splWitMint) (authKey := splWitVaultPda)
    (by decide) rfl rfl splWit_lookup3 splWit_lookup4 splWit_lookup5 splWit_facts
  have hSeedSpan : LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem
      (LeanSVM.AccountView.keyPtr (splWit_setup.slots.slotPtr 0)) 32 := by
    have f0 := splWit_setup.facts 0 (by decide)
    have h8 : LeanSVM.ABI.accKeyOffset.toNat = 8 := rfl
    have hFits := f0.fits
    have hAbove := f0.above
    have hK : (LeanSVM.AccountView.keyPtr (splWit_setup.slots.slotPtr 0)).toNat =
        (splWit_setup.slots.slotPtr 0).toNat + 8 :=
      LeanSVM.Verify.u64_add_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have hSeedRead : LeanSVM.Verify.readPubkey splWit_setup.slots.sPre
      (LeanSVM.AccountView.keyPtr (splWit_setup.slots.slotPtr 0)) = splWitDex :=
    (splWit_setup.facts 0 (by decide)).key
  have hAuthKey : LeanSVM.Verify.accKey splWit_setup.slots.sPre (splWit_setup.slots.slotPtr 6) = splWitVaultPda :=
    (splWit_setup.facts 6 (by decide)).key
  have hRoom449 : 449 ≤ LeanSVM.Verify.STACK_MEM_HI.toNat := by
    change 449 ≤ 0x300000000
    omega
  obtain ⟨⟨⟩, post, hExec, _⟩ := LeanSVM.Verify.ConstructiveAuto.tokenTransferCheckedSigned_succeeds
    hTi (splWit_setup.room hRoom449) hSeedSpan
    (by
      change (LeanSVM.Verify.serializeTx splWitChain splWitMetas [] splWitIx splWitProg).callerProgramId.length = 32
      rw [serializeTx_callerProgramId_eq]
      exact LeanSVM.Svm.WitnessKit.length_pubkeyToBytes splWitProg)
    (by
      change LeanSVM.Verify.pdaDerive _
        (LeanSVM.Verify.serializeTx splWitChain splWitMetas [] splWitIx splWitProg).callerProgramId = _
      rw [serializeTx_callerProgramId_eq, hSeedRead, hAuthKey]
      exact splWit_pda_valid.1)
    (by
      rw [hAuthKey]
      exact splWit_pda_valid.2)
  exact ⟨post, hExec⟩

private theorem splWit_lamPres {post : LeanSVM.SvmState}
    (hMem : LeanSVM.Verify.MemStackOr splWit_setup.slots.sPre post
      (LeanSVM.Verify.ConstructiveAuto.transferBalanceWrites
        (splWit_setup.slots.slotPtr 3) (splWit_setup.slots.slotPtr 5)))
    (i : Fin 7) (hne : (splWit_setup.slots.acct i).lamports ≠ 0) :
    post.readU64 (splWit_setup.slots.slotPtr i.val + LeanSVM.ABI.accLamportsOffset) ≠ 0 := by
  have hDirty := hMem.weaken (splWit_setup.transferWrites_dirty
    (src := ⟨3, by decide⟩) (dst := ⟨5, by decide⟩)
    (dirty := [⟨3, by decide⟩, ⟨5, by decide⟩]) (by decide) (by decide)
    (by
      change 72 ≤ (splWitChain.acctOrEmpty splWitSrc).data.size
      rw [splWit_lookup3, show splWitASrc.data.size = 165 from
        LeanSVM.Svm.WitnessKit.size_patchFieldList 165 _]
      decide)
    (by
      change 72 ≤ (splWitChain.acctOrEmpty splWitDst).data.size
      rw [splWit_lookup5, show splWitADst.data.size = 165 from
        LeanSVM.Svm.WitnessKit.size_patchFieldList 165 _]
      decide))
  have hdr := splWit_setup.slots.hdr_unchanged_of_inDirtyDataSlots hDirty (splWit_setup.nonDup i)
  have fi := splWit_setup.facts i.val i.isLt
  have hFits := fi.fits
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSp : LeanSVM.Verify.SpanValid (splWit_setup.slots.slotPtr i.val) 88 :=
    ⟨fi.above, by omega⟩
  have hEq := hdr.readU64 (off := LeanSVM.ABI.accLamportsOffset) hSp (by decide)
  rw [← hEq, fi.lamports]
  exact hne

namespace GoodSplCpiProg

def Impl.splCall : LeanSVM.Svm.Decl.SplTransferCall (Fin 7) UInt64 UInt64 where
  tokProg  := 2
  src      := 3
  mint     := 4
  dst      := 5
  auth     := .pda 6 0x746C7664 0 (fun _ => 255)
  amount   := fun _ amt => amt
  decimals := fun _ => 6
  programs := .classic

def Impl.progAcctSpec : LeanSVM.Svm.Decl.AccountSpec (Fin 7) where
  writable    := true
  owner       := .program
  minSize     := 16
  errWritable := 1
  errSigner   := 2
  errOwner    := 3
  errSize     := 4
  errMagic    := 5
  errTag      := 6

def Impl.withdrawHandler : LeanSVM.Svm.Decl.VerifiedCpiHandler2 (Fin 7) 8 UInt64 UInt64 where
  first    := 0
  second   := 1
  specs    := [(0, Impl.progAcctSpec), (1, Impl.progAcctSpec)]
  distinct := [(0, 1)]
  errAlias := 4
  read     := LeanSVM.Verify.Query.arg 0
  compute  := fun amt _ => pure amt
  fields₁  := fun _ _ _ => LeanSVM.Writes.nil
  fields₂  := fun _ _ _ => LeanSVM.Writes.nil
  after    := LeanSVM.Svm.Decl.splAfter Impl.splCall

def Audit.SplForeignProtected (x : LeanSVM.Svm.Decl.QueryInputs (Fin 7)) (slot : UInt64)
    (db : LeanSVM.Verify.HandlerContract.AccountDb) (owner : LeanSVM.Verify.Pubkey) : Prop :=
  x.key 2 ≠ owner →
    (Impl.withdrawHandler.splBody Impl.splCall x slot db).Foreign owner
      (Impl.splCall.childScope x).program

def Audit.SplForeignProtectedNV : Prop :=
  ∃ (c cPost : LeanSVM.Verify.Chain) (metas : List LeanSVM.Verify.TxAccMeta)
    (ix : ByteArray) (pid : LeanSVM.Verify.Pubkey) (hLen : 7 ≤ metas.length),
    let x := LeanSVM.Svm.Decl.prefixInputs c metas [] ix pid hLen
    LeanSVM.Svm.Decl.VerifiedCpiHandler2.isSafe Impl.withdrawHandler ∧
    (c.acctOrEmpty (x.key 0)).owner = pid ∧
    (c.acctOrEmpty (x.key 1)).owner = pid ∧
    x.key 2 = LeanSVM.Verify.splTokenProgId ∧
    x.key 2 ≠ pid ∧
    (c.acctOrEmpty (x.key 3)).splAmount = 1000 ∧
    (c.acctOrEmpty (x.key 5)).splAmount = 100 ∧
    LeanSVM.Svm.Decl.VerifiedCpiHandler2.execPrefixOk Impl.withdrawHandler 0 4 c cPost metas [] ix pid ∧
    (cPost.acctOrEmpty (x.key 3)).splAmount = 750 ∧
    (cPost.acctOrEmpty (x.key 5)).splAmount = 350 ∧
    (Impl.withdrawHandler.splBody Impl.splCall x 0 c.acctOrEmpty).Foreign pid
      (Impl.splCall.childScope x).program

def Audit.AllPromises : Prop :=
  (∀ x slot db owner, Audit.SplForeignProtected x slot db owner) ∧ Audit.SplForeignProtectedNV

theorem Proofs.spl_foreign_protected (x : LeanSVM.Svm.Decl.QueryInputs (Fin 7)) (slot : UInt64)
    (db : LeanSVM.Verify.HandlerContract.AccountDb) (owner : LeanSVM.Verify.Pubkey) :
    Audit.SplForeignProtected x slot db owner :=
  fun hNe => Impl.withdrawHandler.splBody_foreign Impl.splCall x slot db hNe

private theorem Proofs.withdraw_safe : Impl.withdrawHandler.toCpiUpdate2.Safe :=
  Impl.withdrawHandler.safe (spec₁ := Impl.progAcctSpec) (spec₂ := Impl.progAcctSpec)
    (Or.inl (by simp [Impl.withdrawHandler]))
    (by simp [Impl.withdrawHandler]) rfl rfl
    (by simp [Impl.withdrawHandler]) rfl rfl
    fun _ _ _ _ _ _ _ _ _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem Proofs.withdraw_bounded : Impl.withdrawHandler.toCpiUpdate2.Bounded :=
  Impl.withdrawHandler.bounded
    (fun p hp => by
      simp only [Impl.withdrawHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · decide
      · decide)
    fun _ _ _ _ => trivial

private theorem Proofs.withdraw_entry_of_exec {c : LeanSVM.Verify.Chain}
    {ms : List LeanSVM.Verify.TxAccMeta} {sg : List LeanSVM.Verify.Pubkey}
    {ix : ByteArray} {pid : LeanSVM.Verify.Pubkey}
    (b : LeanSVM.Verify.TxSlotBundle c ms sg ix pid ms.length)
    (hLen : 7 ≤ ms.length)
    (hNd : ∀ j : Fin 7, b.nonDup (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen j) = true)
    (hEval : Impl.withdrawHandler.toCpiUpdate2.eval
      (LeanSVM.Verify.Query.inputs c ms sg ix pid (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen)) 0 =
      .ok (250, 250, [], []))
    {post : LeanSVM.SvmState}
    (hTok : LeanSVM.Verify.accKey b.sPre (b.slotPtr 2) = LeanSVM.Verify.splTokenProgId)
    (hRun : LeanSVM.CPI.tokenTransferCheckedSigned (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 6) 250 6 0x746C7664
      (LeanSVM.AccountView.keyPtr (b.slotPtr 0)) 255 b.sPre = .ok () post) :
    Impl.withdrawHandler.entry (pure 0) 4 LeanSVM.Verify.ACC_MEM_LO b.sPre = .ok () post := by
  unfold LeanSVM.Verify.VerifiedCpiHandler.VerifiedCpiHandler2.entry
  have hParse := LeanSVM.Verify.VerifiedHandler.parsePrefixStrict_valid_mem 7 4 b hLen hNd rfl
  simp only [Bind.bind, LeanSVM.SolanaM.bind, hParse]
  have hPerf := Impl.withdrawHandler.toCpiUpdate2.performs Proofs.withdraw_bounded
    (x := LeanSVM.Verify.Query.inputs c ms sg ix pid (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen))
    (p := LeanSVM.Verify.Query.slotCursor b (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen))
    b.ixSlice_len_toNat
    (fun hIx => LeanSVM.Verify.Query.decodeSlots b
      (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen) hNd
      (LeanSVM.Verify.Query.Update.memStackOr_of_mem_eq rfl) hIx)
    (rfl : (pure 0 : LeanSVM.SolanaM UInt64) b.sPre = .ok 0 b.sPre)
  rw [hEval] at hPerf
  unfold LeanSVM.Verify.VerifiedCpiHandler.VerifiedCpiHandler2.run
  rw [hPerf]
  exact (Impl.splCall.run_token (a := 250) (b := 250)
    (p := LeanSVM.Verify.Query.slotCursor b (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen)) hTok).trans hRun

theorem Proofs.spl_foreign_protected_nv : Audit.SplForeignProtectedNV := by
  have hLen : 7 ≤ splWitMetas.length := Nat.le_refl 7
  have hDexSz : splWitADex.data.size = 16 := LeanSVM.Svm.WitnessKit.size_mkZeroBytes 16
  have hUserSz : splWitAUser.data.size = 16 := LeanSVM.Svm.WitnessKit.size_mkZeroBytes 16
  have hSrcAmt : splWitASrc.splAmount = 1000 := splWit_srcAmt
  have hDstAmt : splWitADst.splAmount = 100 := splWit_dstAmt
  have hRoom449 : 449 ≤ LeanSVM.Verify.STACK_MEM_HI.toNat := by
    change 449 ≤ 0x300000000
    omega
  obtain ⟨post, hExec⟩ := splWit_exec
  let x := LeanSVM.Svm.Decl.prefixInputs splWitChain splWitMetas [] splWitIx splWitProg hLen
  have hRead250 : Impl.withdrawHandler.read.eval x = .ok 250 :=
    congrArg Except.ok (by
      show LeanSVM.Verify.byteArrayReadU64 splWitIx 0 = 250
      decide)
  have hEval : Impl.withdrawHandler.toCpiUpdate2.eval x 0 = .ok (250, 250, [], []) := by
    refine (Impl.withdrawHandler.toCpiUpdate2.eval_ok x 0 250 250 [] []).mpr
      ⟨by
        show 8 ≤ splWitIx.size
        decide, ?_, rfl, rfl, rfl⟩
    refine (LeanSVM.Verify.VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x 250).mpr ⟨?_, ?_, hRead250⟩
    · intro q hq
      simp only [Impl.withdrawHandler, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine {
          writable := fun _ => rfl, signer := fun h => Bool.noConfusion h
          owner := by
                     rw [show x.acct 0 = splWitADex from splWit_lookup0]
                     rfl
          minSize := fun _ => ?_, magic := (fun _ _ h => nomatch h), tag := (fun _ _ h => nomatch h)
          lamports := fun _ => by
                        rw [show x.acct 0 = splWitADex from splWit_lookup0]
                        decide }
        rw [show x.acct 0 = splWitADex from splWit_lookup0, hDexSz]
        decide
      · refine {
          writable := fun _ => rfl, signer := fun h => Bool.noConfusion h
          owner := by
                     rw [show x.acct 1 = splWitAUser from splWit_lookup1]
                     rfl
          minSize := fun _ => ?_, magic := (fun _ _ h => nomatch h), tag := (fun _ _ h => nomatch h)
          lamports := fun _ => by
                        rw [show x.acct 1 = splWitAUser from splWit_lookup1]
                        decide }
        rw [show x.acct 1 = splWitAUser from splWit_lookup1, hUserSz]
        decide
    · intro q hq
      simp only [Impl.withdrawHandler, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      change splWitDex ≠ splWitUser
      decide
  have hEntry := Proofs.withdraw_entry_of_exec splWit_setup.slots hLen
    (fun j => splWit_setup.nonDup _) hEval (splWit_setup.facts 2 (by decide)).key hExec.run
  have hTokKey := Impl.withdrawHandler.spl_token_of_ok_prefix Impl.splCall rfl rfl
    Proofs.withdraw_safe Proofs.withdraw_bounded splWit_setup.slots rfl 4 hLen splWit_setup.nonDup
    ⟨rfl, LeanSVM.Verify.MemStackOr.refl _ _, Nat.le_refl _, rfl, rfl, rfl⟩ hEntry
  have hPost := Impl.withdrawHandler.backward_spl_ok_prefix Impl.splCall rfl
    Proofs.withdraw_safe Proofs.withdraw_bounded splWit_setup.slots
    (LeanSVM.Verify.defaultCpiHandler_satisfies_cpiPolicyAgave splWitProg) rfl 4 hLen splWit_setup.nonDup
    (by decide) hTokKey (by decide) (by decide) (by decide) (by decide)
    ⟨rfl, LeanSVM.Verify.MemStackOr.refl _ _, Nat.le_refl _, rfl, rfl, rfl⟩
    (by
      rw [sPre_eq_serializeTx]
      exact serializeTx_cpiHandler_eq splWitChain splWitMetas [] splWitIx splWitProg)
    (by
      rw [sPre_eq_serializeTx]
      exact serializeTx_callerProgramId_eq splWitChain splWitMetas [] splWitIx splWitProg)
    rfl
    (by
      rw [sPre_eq_serializeTx, serializeTx_stackSp_eq]
      exact hRoom449)
    (by
      rw [sPre_eq_serializeTx, serializeTx_stackSp_eq]
      exact Nat.le_refl _)
    (fun key hNot _ => by
      simp only [LeanSVM.Verify.TxCommitFrame.dirtyKeys, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
      simp only [LeanSVM.Verify.metaIsWritable, splWitMetas, List.any_cons, List.any_nil,
        Bool.and_false, Bool.or_false, Bool.and_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨Ne.symm hNot.2.2.1, Ne.symm hNot.2.2.2, trivial, Ne.symm hNot.1, trivial, Ne.symm hNot.2.1⟩)
    (by
      change (splWitChain.acctOrEmpty splWitDex).lamports ≠ 0
      rw [splWit_lookup0]
      decide)
    (by
      change (splWitChain.acctOrEmpty splWitUser).lamports ≠ 0
      rw [splWit_lookup1]
      decide)
    (fun key _ a ha => by
      simp only [splWitChain, LeanSVM.Svm.WitnessKit.mkChain] at ha
      cases hF : ([(splWitDex, splWitADex), (splWitUser, splWitAUser),
          (LeanSVM.Verify.splTokenProgId, splWitATok), (splWitSrc, splWitASrc),
          (splWitMint, splWitAMint), (splWitDst, splWitADst), (splWitVaultPda, splWitAAuth)].find?
            fun e => e.1 == key) with
      | none => simp [hF] at ha
      | some e =>
        simp only [hF, Option.map_some, Option.some.injEq] at ha
        subst ha
        have hMem := List.mem_of_find?_eq_some hF
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide)
    (splWit_lamPres hExec.mem ⟨3, by decide⟩ (by
      change (splWitChain.acctOrEmpty splWitSrc).lamports ≠ 0
      rw [splWit_lookup3]
      decide))
    (splWit_lamPres hExec.mem ⟨5, by decide⟩ (by
      change (splWitChain.acctOrEmpty splWitDst).lamports ≠ 0
      rw [splWit_lookup5]
      decide))
    hEntry
  have hTf := hPost.2
  rw [show Impl.withdrawHandler.read.eval
      (LeanSVM.Verify.Query.inputs splWitChain splWitMetas [] splWitIx splWitProg
        (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen)) = .ok 250 from hRead250] at hTf
  dsimp only [Impl.withdrawHandler, Pure.pure, LeanSVM.Verify.Query.Scalar.eval] at hTf
  have hK3 : splWit_setup.slots.key
      (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen Impl.splCall.src) = x.key 3 := rfl
  have hK5 : splWit_setup.slots.key
      (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen Impl.splCall.dst) = x.key 5 := rfl
  have hA3 : splWit_setup.slots.acct
      (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen Impl.splCall.src) = splWitASrc := splWit_lookup3
  have hA5 : splWit_setup.slots.acct
      (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 hLen Impl.splCall.dst) = splWitADst := splWit_lookup5
  have hSrcPost :
      ((LeanSVM.Verify.commitTx splWitChain splWitMetas [] post).acctOrEmpty (x.key 3)).splAmount = 750 := by
    have hS := hTf.1.source_amount
    dsimp only [LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.transferSlots] at hS
    rw [hK3, hA3, hSrcAmt] at hS
    exact hS
  have hDstPost :
      ((LeanSVM.Verify.commitTx splWitChain splWitMetas [] post).acctOrEmpty (x.key 5)).splAmount = 350 := by
    have hD := hTf.1.destination_amount
    dsimp only [LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.transferSlots] at hD
    rw [hK5, hA5, hDstAmt] at hD
    exact hD
  have hNe : x.key 2 ≠ splWitProg := by
    change LeanSVM.Verify.splTokenProgId ≠ splWitProg
    decide
  have hEntrySer : Impl.withdrawHandler.entry (pure 0) 4 LeanSVM.Verify.ACC_MEM_LO
      (LeanSVM.Verify.serializeTx splWitChain splWitMetas [] splWitIx splWitProg) = .ok () post := by
    rw [← sPre_eq_serializeTx splWit_setup.slots]
    exact hEntry
  exact ⟨splWitChain, LeanSVM.Verify.commitTx splWitChain splWitMetas [] post, splWitMetas,
    splWitIx, splWitProg, hLen, Proofs.withdraw_safe,
    by
      change (splWitChain.acctOrEmpty splWitDex).owner = splWitProg
      rw [splWit_lookup0]
      rfl,
    by
      change (splWitChain.acctOrEmpty splWitUser).owner = splWitProg
      rw [splWit_lookup1]
      rfl,
    rfl, hNe,
    by
      change (splWitChain.acctOrEmpty splWitSrc).splAmount = 1000
      rw [splWit_lookup3]
      exact hSrcAmt,
    by
      change (splWitChain.acctOrEmpty splWitDst).splAmount = 100
      rw [splWit_lookup5]
      exact hDstAmt,
    ⟨post, hEntrySer, rfl⟩, hSrcPost, hDstPost,
    Proofs.spl_foreign_protected x 0 splWitChain.acctOrEmpty splWitProg hNe⟩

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

def Impl.portfolioPatched : ByteArray :=
  LeanSVM.Svm.Decl.patchFieldList 976
    [(0, LeanSVM.Svm.Decl.u64ToLeBytes 0x1122334455667788),
     (968, LeanSVM.Svm.Decl.u64ToLeBytes 999)]

def Impl.vaultAcct (amt : UInt64) : LeanSVM.Verify.ChainAcct :=
  ⟨Impl.kVault, LeanSVM.Verify.splTokenProgId, 2039280, Impl.splBuf amt, false⟩

def Impl.sampleChain (amt : UInt64) : LeanSVM.Verify.Chain :=
  LeanSVM.Svm.Decl.mkChain [(Impl.kVault, Impl.vaultAcct amt)] 42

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
         isAllowedImport p "Audit" `LeanSVM.Verify.QueryCpiUpdate &&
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
  -- (r) Positive `Witnessed` + `Witnessed.of_promise` + `Reach.preserves_inv` + `Svm.Decl` surface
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

/-- Regression (`#32` P1-1): actual DSL `VerifiedHandlerEv` handler must be excluded. -/
def Impl.dslEvHandler : LeanSVM.Svm.Decl.VerifiedHandlerEv (Fin 1) 8 UInt64 UInt64 :=
  { target := 0
    specs := []
    read := pure 0
    compute := fun x _ => pure x
    fields := fun _ _ _ => LeanSVM.Writes.nil }

/-- Regression (`#32` P1-1): `abbrev` handler `VerifiedHandler3` must be excluded. -/
def Impl.dslH3Handler : LeanSVM.Svm.Decl.VerifiedHandler3 (Fin 3) 8 UInt64 UInt64 :=
  { targets := LeanSVM.Svm.Decl.vec3 0 1 2
    specs := []
    read := pure 0
    compute := fun x _ => pure x
    fields := LeanSVM.Svm.Decl.vec3 (fun _ _ _ => LeanSVM.Writes.nil)
      (fun _ _ _ => LeanSVM.Writes.nil) (fun _ _ _ => LeanSVM.Writes.nil)
    event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩ }

/-- Regression (`#32` P1-1): user `abbrev` wrapping a DSL handler must be excluded. -/
abbrev Impl.CustomHandlerAlias (ι : Type) := LeanSVM.Svm.Decl.VerifiedHandlerEv ι 8 UInt64 UInt64

def Impl.dslAliasHandler : Impl.CustomHandlerAlias (Fin 1) := Impl.dslEvHandler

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

def Audit.NoopOk (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.noopStep db post → (db p).owner = p → (post p).owner = p

def Audit.NoopOkNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.noopStep x.2.2.1 x.2.2.2)
    (fun x => (x.2.2.1 x.2.1).owner = x.2.1 → (x.2.2.2 x.2.1).owner = x.2.1)
    (fun x => x.2.2.1 = x.2.2.2)

def Audit.DslHandlersRef (x : Nat) : Prop :=
  1 ≤ x → Impl.dslEvHandler.target = 0 ∧ Impl.dslH3Handler.targets 0 = 0 ∧ Impl.dslAliasHandler.target = 0

def Audit.DslHandlersRefNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed (fun x : Nat => 1 ≤ x)
    (fun _ => Impl.dslEvHandler.target = 0 ∧ Impl.dslH3Handler.targets 0 = 0 ∧ Impl.dslAliasHandler.target = 0)
    (fun x => x = 1)

def Audit.BadExceptRef (x : Nat) : Prop :=
  1 ≤ x → Impl.badExceptErr x = .ok 0

def Audit.BadExceptRefNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed (fun x : Nat => 1 ≤ x)
    (fun x => Impl.badExceptErr x = .ok 0) (fun x => x = 1)

def Audit.LeakedPos (x : Nat) : Prop := 1 ≤ x → 0 < Impl.leakedTrans x

def Audit.LeakedPosNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed (fun x : Nat => 1 ≤ x) (fun x => 0 < Impl.leakedTrans x) (fun x => x = 1)

def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.NoopOk W p db post) ∧ Audit.NoopOkNV ∧
  (∀ x, Audit.DslHandlersRef x) ∧ Audit.DslHandlersRefNV ∧
  (∀ x, Audit.BadExceptRef x) ∧ Audit.BadExceptRefNV ∧
  (∀ x, Audit.LeakedPos x) ∧ Audit.LeakedPosNV

theorem Proofs.noop_ok (W : World) (p : Key) (db post : Db) : Audit.NoopOk W p db post := by
  intro hR hOwn0
  exact LeanSVM.Svm.Decl.Reach.preserves_inv (Inv := fun d => (d p).owner = p)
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
  exact LeanSVM.Svm.Decl.Witnessed.of_promise
    (fun x hR => Proofs.noop_ok x.1 x.2.1 x.2.2.1 x.2.2.2 hR)
    (W, p, db, db) (Reach.refl db) rfl

theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Proofs.noop_ok, Proofs.noop_ok_nv,
    fun _ _ => ⟨rfl, rfl, rfl⟩,
    LeanSVM.Svm.Decl.Witnessed.of_promise (fun _ _ => ⟨rfl, rfl, rfl⟩) 1 (Nat.le_refl 1) rfl,
    fun _ _ => rfl,
    LeanSVM.Svm.Decl.Witnessed.of_promise (fun _ _ => rfl) 1 (Nat.le_refl 1) rfl,
    fun _ _ => Nat.zero_lt_succ _,
    LeanSVM.Svm.Decl.Witnessed.of_promise (fun _ _ => Nat.zero_lt_succ _) 1 (Nat.le_refl 1) rfl⟩

end ImplVocabLeakProg

/-- Deployed-program helper outside `ImplVocabLeakProg` that relays an `Impl` helper (`#32` P1-2). -/
def extraAllowedRelay (x : Nat) : Nat :=
  ImplVocabLeakProg.Impl.extraLeaked x

/-- Deployed-program handler outside `ImplVocabLeakProg`: traversal must stop at `@[svm_handler]`. -/
@[svm_handler]
def extraAllowedHandler (_ : Ix) (db : Db) : Except Nat Db :=
  let _ := ImplVocabLeakProg.Impl.hiddenBehindExtraHandler 0
  .ok db

def ImplVocabLeakProg.Audit.ExtraBridgeRoot (x : Nat) (db : Db) : Prop :=
  extraAllowedRelay x > 0 ∧ extraAllowedHandler ⟨0, #[], #[], #[], ByteArray.empty, 0⟩ db = .ok db

#eval show CommandElabM Unit from do
  let leakPfx := `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg
  let goodPfx := `LeanSVM.Svm.CheckerTest.GoodWitnessedProg
  -- (a) Backward-compatible default: 0 errors, non-handler Impl vocab counted in `ImplInAudit`,
  --     declared handlers (`noopStep`, `dslEvHandler`, `dslH3Handler`, `dslAliasHandler`) excluded,
  --     while `badExceptErr` (`Except Db Nat`, `Db` in error arg) IS counted!
  let repLeak ← collectAuditReport leakPfx true
  unless repLeak.errors.isEmpty do
    throwError s!"#32 default ImplVocabLeakProg should be backward-compatible, got: {repLeak.errors}"
  unless repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.leakedTrans &&
         repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.leakedHelper &&
         repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.badExceptErr &&
         !repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.noopStep &&
         !repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.dslEvHandler &&
         !repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.dslH3Handler &&
         !repLeak.implInAuditDecls.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.dslAliasHandler do
    throwError s!"#32 implInAuditDecls mismatch: {repLeak.implInAuditDecls}"
  unless repLeak.implInAuditLoc > 0 && hasSubstr repLeak.summary s!"ImplInAudit={repLeak.implInAuditLoc}" do
    throwError s!"#32 implInAuditLoc / summary mismatch: loc={repLeak.implInAuditLoc} summary={repLeak.summary}"
  -- (b) Strict param (`forbidAuditImportImpl := true`): flags leaked helpers & badExceptErr,
  --     NOT noopStep / dslEvHandler / dslH3Handler / dslAliasHandler
  let strictErrs ← collectAuditErrors leakPfx true [] (forbidAuditImportImpl := true)
  unless hasErr strictErrs "AUDIT_VOCAB RULE" &&
         hasErr strictErrs "Impl.leakedTrans" &&
         hasErr strictErrs "Impl.leakedHelper" &&
         hasErr strictErrs "Impl.badExceptErr" &&
         !hasErr strictErrs "Impl.noopStep" &&
         !hasErr strictErrs "Impl.dslEvHandler" &&
         !hasErr strictErrs "Impl.dslH3Handler" &&
         !hasErr strictErrs "Impl.dslAliasHandler" do
    throwError s!"#32 strict forbidAuditImportImpl test FAILED: {strictErrs}"
  -- (c) `walkImplInAudit` traverses through `extraAllowed` deployed-program modules while still
  --     stopping at handler boundaries (`#32` P1-2)
  let env ← getEnv
  let instNames := (Meta.instanceExtension.getState env).instanceNames
  let extraVocab := walkImplInAudit env leakPfx instNames
    [`LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Audit.ExtraBridgeRoot] [env.mainModule]
  unless extraVocab.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.extraLeaked &&
         !extraVocab.contains `LeanSVM.Svm.CheckerTest.ImplVocabLeakProg.Impl.hiddenBehindExtraHandler do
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
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db =>
      Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2 ∧
      Impl.ownerOk x.2.1 x.2.2.1 = .ok x.2.2.1)
    (fun x => Impl.ownerOk x.2.1 x.2.2.2 = .ok x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)

def Audit.MarkedOk (ix : Ix) (db : Db) : Prop :=
  (db 0).owner = 0 → ∃ post, Impl.markedHandler ix db = .ok post

def Audit.MarkedOkNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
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
  have hInv1 : (post p).owner = p := LeanSVM.Svm.Decl.Reach.preserves_inv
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
  exact LeanSVM.Svm.Decl.Witnessed.of_promise
    (fun x hPre => Proofs.owner_kept x.1 x.2.1 x.2.2.1 x.2.2.2 hPre.1 hPre.2)
    (W, p, db, db) ⟨Reach.refl db, (Proofs.ownerOk_iff p db).mpr rfl⟩ rfl

theorem Proofs.marked_ok (ix : Ix) (db : Db) : Audit.MarkedOk ix db := by
  intro _
  exact ⟨db, rfl⟩

theorem Proofs.marked_ok_nv : Audit.MarkedOkNV := by
  let ix : Ix := ⟨0, #[], #[], #[], ByteArray.empty, 0⟩
  let db : Db := fun _ => ⟨0, 0, ByteArray.empty⟩
  exact LeanSVM.Svm.Decl.Witnessed.of_promise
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
  LeanSVM.Svm.Decl.Witnessed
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
  exact LeanSVM.Svm.Decl.Reach.preserves_inv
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
  exact LeanSVM.Svm.Decl.Witnessed.of_promise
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

/-! ### 4. Axiom and Statement-Hygiene Audit of `LeanSVM.Svm.` -/

#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.")

end LeanSVM.Svm.CheckerTest
