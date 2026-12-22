import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslWritesExtTest

Regression, theorem-witness, `#guard`, and strict compiler certification suite for
`LeanSVM.Verify.DslWritesExt`:
1. Composed `VerifiedHandler` using `Writes.putPubkey`, `Writes.putZeroWords`,
   `Writes.putU32InWord`, and `Writes.putU8sInWord` in a single straight-line `fields` block.
2. Generic `Fits`, readback, inter-word frame, `pubkeyCopy`, and `CPI.zeroWords` equivalence
   witnesses.
3. Executable `#guard` checks and concrete `eval` / `Contract.words` roundtrip proofs.
4. Live `compileEntrypointCertifiedStrict` 0-heap gate + `Hygiene.auditNamespace`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslWritesExtTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslWritesExt

/-! ### 1. Composed `VerifiedHandler` Using All Four `Writes.*` Combinators -/

/-- 96-byte account layout:
    - `[0..32)`:  `owner : Pubkey` (`Writes.putPubkey`)
    - `[32..40)`: `(lo, hi) : UInt32 × UInt32` (`Writes.putU32InWord`)
    - `[40..48)`: 8 status/config bytes (`Writes.putU8sInWord`)
    - `[48..80)`: 4 zeroed 8-byte words (`Writes.putZeroWords 48 4`)
    - `[80..96)`: preserved tail (untouched) -/
def initSpec : AccountSpec (Fin 2) where
  writable := true
  owner := .program
  minSize := 96

def authSpec : AccountSpec (Fin 2) where
  signer := true

def initRecordHandler : VerifiedHandler (Fin 2) 40 (Pubkey × UInt64) (Pubkey × UInt32 × UInt32) where
  target := 0
  specs := [(0, initSpec), (1, authSpec)]
  distinct := []
  read := do
    let pk ← DslPubkeyQuery.argPubkey 0
    let arg ← Query.arg 32
    return (pk, arg)
  compute := fun v _ =>
    let lo : UInt32 := v.2.toUInt32
    let hi : UInt32 := (v.2 >>> 32).toUInt32
    Scalar.pure (v.1, lo, hi)
  fields := fun _ _ res =>
    Writes.putPubkey 0 res.1
      (Writes.putU32InWord 32 res.2.1 res.2.2
        (Writes.putU8sInWord 40 1 2 3 4 5 6 7 8
          (Writes.putZeroWords 48 4 Writes.nil)))
  event := fun _ slot res => ⟨1, res.2.1.toUInt64, res.2.2.toUInt64, slot, 0⟩

/-- Straight-line 0-heap compiled body for the full 10-store `initRecordHandler`
    (`putPubkey` + `putU32InWord` + `putU8sInWord` + `putZeroWords 48 4`). -/
@[inline] private def initRecordBody (input : Ptr) : SolanaM Unit := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= 2) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  AccountView.requireNonDup a0 Err.invalidAccountData
  let a1 ← AccountView.nextCursor a0
  AccountView.requireNonDup a1 Err.invalidAccountData
  let afterAccs ← AccountView.nextCursor a1
  let after ← Input.skipAccounts afterAccs (num - 2)
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  let pid := ixPtr + ixLen
  SolanaM.require (ixLen >= 40) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable a0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr a0) pid) Err.illegalOwner
  SolanaM.require ((← AccountView.lamports a0) != 0) Err.accountNotRentExempt
  SolanaM.require ((← AccountView.dataLen a0) >= 96) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner a1) Err.missingRequiredSignature
  let w0 ← loadU64 ixPtr 0
  let w1 ← loadU64 ixPtr 8
  let w2 ← loadU64 ixPtr 16
  let w3 ← loadU64 ixPtr 24
  let arg ← loadU64 ixPtr 32
  let lo : UInt32 := arg.toUInt32
  let hi : UInt32 := (arg >>> 32).toUInt32
  let base := AccountView.dataPtr a0
  storeU64 base 0 w0
  storeU64 base 8 w1
  storeU64 base 16 w2
  storeU64 base 24 w3
  storeU64 base 32 (Writes.packU32Pair lo hi)
  storeU64 base 40 (Writes.packU8s 1 2 3 4 5 6 7 8)
  storeU64 base 48 0
  storeU64 base 56 0
  storeU64 base 64 0
  storeU64 base 72 0
  log64 1 lo.toUInt64 hi.toUInt64 0 0

private theorem initRecord_emit_eq (base : Ptr) (v : Pubkey × UInt64) (slot : UInt64)
    (res : Pubkey × UInt32 × UInt32) (done : SolanaM Unit) :
    (initRecordHandler.fields v slot res).emit base done =
    (do
      storeU64 base 0 res.1.w0
      storeU64 base 8 res.1.w1
      storeU64 base 16 res.1.w2
      storeU64 base 24 res.1.w3
      storeU64 base 32 (Writes.packU32Pair res.2.1 res.2.2)
      storeU64 base 40 (Writes.packU8s 1 2 3 4 5 6 7 8)
      storeU64 base 48 0
      storeU64 base 56 0
      storeU64 base 64 0
      storeU64 base 72 0
      done) := by
  have ha1 : (0 : UInt64) + 8 = 8 := by decide
  have ha2 : (0 : UInt64) + 16 = 16 := by decide
  have ha3 : (0 : UInt64) + 24 = 24 := by decide
  have hz1 : (48 : UInt64) + 8 = 56 := by decide
  have hz2 : (56 : UInt64) + 8 = 64 := by decide
  have hz3 : (64 : UInt64) + 8 = 72 := by decide
  dsimp only [initRecordHandler, Writes.putPubkey, Writes.putPubkeyWords, Writes.putU32InWord,
    Writes.putU8sInWord, Writes.putZeroWords, Writes.emitZeroWords, Writes.put, Writes.nil]
  rw [ha1, ha2, ha3, hz1, hz2, hz3]

private theorem initRecord_read_eq (a0 a1 ixPtr ixLen pid : UInt64) :
    (guardedRead initRecordHandler.specs initRecordHandler.errAlias initRecordHandler.distinct
      initRecordHandler.read).run
      (Query.Cursor.fixed (Fin.cases (motive := fun _ => AccountView) a0
        (Fin.cases (motive := fun _ => AccountView) a1 Fin.elim0))
        ⟨ixPtr, ixLen⟩ pid) =
    (do
      SolanaM.require (← AccountView.isWritable a0) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr a0) pid) Err.illegalOwner
      SolanaM.require ((← AccountView.lamports a0) != 0) Err.accountNotRentExempt
      SolanaM.require ((← AccountView.dataLen a0) >= 96) Err.invalidAccountData
      SolanaM.require (← AccountView.isSigner a1) Err.missingRequiredSignature
      let w0 ← loadU64 ixPtr 0
      let w1 ← loadU64 ixPtr 8
      let w2 ← loadU64 ixPtr 16
      let w3 ← loadU64 ixPtr 24
      let arg ← loadU64 ixPtr 32
      Pure.pure (Pubkey.mk w0 w1 w2 w3, arg)) := by
  have h96 : (96 : UInt64) > 0 := by decide
  have h0 : ¬ ((0 : UInt64) > 0) := by decide
  have ha1 : (0 : UInt64) + 8 = 8 := by decide
  have ha2 : (0 : UInt64) + 16 = 16 := by decide
  have ha3 : (0 : UInt64) + 24 = 24 := by decide
  have f0 : Fin.cases (motive := fun _ => AccountView) a0
      (Fin.cases (motive := fun _ => AccountView) a1 Fin.elim0) (0 : Fin 2) = a0 := rfl
  have f1 : Fin.cases (motive := fun _ => AccountView) a0
      (Fin.cases (motive := fun _ => AccountView) a1 Fin.elim0) (1 : Fin 2) = a1 := rfl
  have qBind : ∀ {α β : Type} (m : Query (Fin 2) 40 α) (f : α → Query (Fin 2) 40 β)
      (p : Query.Cursor (Fin 2)), (m >>= f).run p = (m.run p >>= fun a => (f a).run p) :=
    fun _ _ _ => rfl
  have qPure : ∀ {α : Type} (a : α) (p : Query.Cursor (Fin 2)),
      (Pure.pure a : Query (Fin 2) 40 α).run p = Pure.pure a :=
    fun _ _ => rfl
  simp only [guardedRead, checkSpecs, checkDistinct, AccountSpec.check, initRecordHandler,
    initSpec, authSpec, DslPubkeyQuery.argPubkey, Query.arg, Query.size, Query.check,
    Query.requireLamports, Query.lamports,
    Query.writable, Query.signer, Query.same, Query.Key.ptr,
    h96, h0, ↓reduceIte, Bool.false_eq_true, qBind, qPure, f0, f1,
    ha1, ha2, ha3, solanaM_bind_assoc, solanaM_pure_bind]

private theorem initRecordRun_eq (a0 a1 ixPtr ixLen pid : UInt64) :
    (do
      SolanaM.require (ixLen >= 40) Err.invalidInstructionData
      SolanaM.require (← AccountView.isWritable a0) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr a0) pid) Err.illegalOwner
      SolanaM.require ((← AccountView.lamports a0) != 0) Err.accountNotRentExempt
      SolanaM.require ((← AccountView.dataLen a0) >= 96) Err.invalidAccountData
      SolanaM.require (← AccountView.isSigner a1) Err.missingRequiredSignature
      let w0 ← loadU64 ixPtr 0
      let w1 ← loadU64 ixPtr 8
      let w2 ← loadU64 ixPtr 16
      let w3 ← loadU64 ixPtr 24
      let arg ← loadU64 ixPtr 32
      let lo : UInt32 := arg.toUInt32
      let hi : UInt32 := (arg >>> 32).toUInt32
      let base := AccountView.dataPtr a0
      storeU64 base 0 w0
      storeU64 base 8 w1
      storeU64 base 16 w2
      storeU64 base 24 w3
      storeU64 base 32 (Writes.packU32Pair lo hi)
      storeU64 base 40 (Writes.packU8s 1 2 3 4 5 6 7 8)
      storeU64 base 48 0
      storeU64 base 56 0
      storeU64 base 64 0
      storeU64 base 72 0
      log64 1 lo.toUInt64 hi.toUInt64 0 0) =
    initRecordHandler.run noClock
      (Query.Cursor.fixed (Fin.cases (motive := fun _ => AccountView) a0
        (Fin.cases (motive := fun _ => AccountView) a1 Fin.elim0))
        ⟨ixPtr, ixLen⟩ pid) := by
  have f0 : Fin.cases (motive := fun _ => AccountView) a0
      (Fin.cases (motive := fun _ => AccountView) a1 Fin.elim0) (0 : Fin 2) = a0 := rfl
  unfold VerifiedHandler.run VerifiedHandler.toUpdate Query.Update.run
  rw [initRecord_read_eq a0 a1 ixPtr ixLen pid]
  dsimp only [initRecordHandler, noClock, Query.Scalar.pure]
  rw [f0]
  refine congrArg (SolanaM.require (decide (ixLen ≥ 40)) Err.invalidInstructionData >>= ·)
    (funext fun _ => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (AccountView.isWritable a0 >>= ·) (funext fun b1 => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (SolanaM.require b1 Err.invalidAccountData >>= ·) (funext fun _ => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (pubkeyEq (AccountView.ownerPtr a0) pid >>= ·) (funext fun b2 => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (SolanaM.require b2 Err.illegalOwner >>= ·) (funext fun _ => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (AccountView.lamports a0 >>= ·) (funext fun lam => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (SolanaM.require (lam != 0) Err.accountNotRentExempt >>= ·) (funext fun _ => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (AccountView.dataLen a0 >>= ·) (funext fun len => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (SolanaM.require (decide (len ≥ 96)) Err.invalidAccountData >>= ·)
    (funext fun _ => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (AccountView.isSigner a1 >>= ·) (funext fun b3 => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (SolanaM.require b3 Err.missingRequiredSignature >>= ·) (funext fun _ => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (loadU64 ixPtr 0 >>= ·) (funext fun w0 => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (loadU64 ixPtr 8 >>= ·) (funext fun w1 => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (loadU64 ixPtr 16 >>= ·) (funext fun w2 => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (loadU64 ixPtr 24 >>= ·) (funext fun w3 => ?_)
  rw [solanaM_bind_assoc]
  refine congrArg (loadU64 ixPtr 32 >>= ·) (funext fun arg => ?_)
  rw [solanaM_pure_bind, solanaM_pure_bind, solanaM_pure_bind]
  exact (initRecord_emit_eq (AccountView.dataPtr a0) (Pubkey.mk w0 w1 w2 w3, arg) 0
    (Pubkey.mk w0 w1 w2 w3, arg.toUInt32, (arg >>> 32).toUInt32)
    (log64 1 arg.toUInt32.toUInt64 (arg >>> 32).toUInt32.toUInt64 0 0)).symm

private theorem initRecordBody_eq (input : Ptr) :
    initRecordBody input = initRecordHandler.entry noClock Err.invalidAccountData input := by
  unfold VerifiedHandler.entry
  rw [← withPrefixFlat_eq_parsePrefixStrict]
  unfold initRecordBody withPrefixFlat parseSlotsFlat
  refine congrArg (Input.numAccounts input >>= ·) (funext fun num => ?_)
  refine congrArg (SolanaM.require (num >= 2) Err.notEnoughAccountKeys >>= ·) (funext fun _ => ?_)
  refine congrArg (AccountView.requireNonDup (Input.firstAccount input) Err.invalidAccountData >>= ·)
    (funext fun _ => ?_)
  refine congrArg (AccountView.nextCursor (Input.firstAccount input) >>= ·) (funext fun a1 => ?_)
  refine congrArg (AccountView.requireNonDup a1 Err.invalidAccountData >>= ·) (funext fun _ => ?_)
  refine congrArg (AccountView.nextCursor a1 >>= ·) (funext fun afterAccs => ?_)
  refine congrArg (Input.skipAccounts afterAccs (num - 2) >>= ·) (funext fun after => ?_)
  refine congrArg (SolanaM.bind (rawLoadU64 after)) (funext fun ixLen => ?_)
  exact initRecordRun_eq (Input.firstAccount input) a1 (after + 8) ixLen (after + 8 + ixLen)

def initRecordEntry (input : Ptr) : SolanaM Unit :=
  verifiedBody (initRecordBody input) (initRecordBody_eq input)

theorem initRecordEntry_eq :
    initRecordEntry = initRecordHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-- Dedicated 0-heap certified handler exercising `Writes.putU32InWord` + `Writes.putU8sInWord`. -/
def packedWriteHandler : VerifiedHandler (Fin 2) 8 UInt64 (UInt32 × UInt32) where
  target := 0
  specs := [(0, initSpec), (1, authSpec)]
  distinct := []
  read := Query.arg 0
  compute := fun v _ => Scalar.pure (v.toUInt32, (v >>> 32).toUInt32)
  fields := fun _ _ res =>
    Writes.putU32InWord 32 res.1 res.2
      (Writes.putU8sInWord 40 1 2 3 4 5 6 7 8 Writes.nil)
  event := fun _ slot res => ⟨1, res.1.toUInt64, res.2.toUInt64, slot, 0⟩

/-- Dedicated 0-heap certified handler exercising `Writes.putZeroWords`. -/
def zeroWordsHandler : VerifiedHandler (Fin 2) 8 UInt64 UInt64 where
  target := 0
  specs := [(0, initSpec), (1, authSpec)]
  distinct := []
  read := Query.arg 0
  compute := fun v _ => Scalar.pure v
  fields := fun _ _ _ => Writes.putZeroWords 48 2 Writes.nil
  event := fun _ slot v => ⟨2, v, slot, 0, 0⟩

def packedWriteEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [Writes.putU32InWord, Writes.putU8sInWord]
    (packedWriteHandler.entry noClock Err.invalidAccountData input)

def zeroWordsEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [Writes.putZeroWords, Writes.emitZeroWords]
    (zeroWordsHandler.entry noClock Err.invalidAccountData input)

theorem packedWriteEntry_eq :
    packedWriteEntry = packedWriteHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem zeroWordsEntry_eq :
    zeroWordsEntry = zeroWordsHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem initRecordHandler_bounded : initRecordHandler.toUpdate.Bounded :=
  initRecordHandler.bounded
    (fun p hp => by
      simp only [initRecordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun _ _ _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

theorem initRecordHandler_safe : initRecordHandler.toUpdate.Safe := by
  refine initRecordHandler.safe (specT := initSpec) (by simp [initRecordHandler]) rfl rfl ?_
  intro _ _ _ _ _ _ _ _ _
  exact putPubkey_fits (by decide) (by decide)
    (putU32InWord_fits (by decide)
      (putU8sInWord_fits (by decide)
        (putZeroWords_fits 48 4 Writes.nil (by decide) (by decide)
          (fun _ h => by cases h))))

/-! ### 2. Concrete Execution, `#guard` Checks & Roundtrip Witnesses -/

private def testPid : Pubkey := ⟨1, 2, 3, 4⟩
private def testRecKey : Pubkey := ⟨10, 11, 12, 13⟩
private def testOwnerKey : Pubkey := ⟨0xAAA1, 0xBBB2, 0xCCC3, 0xDDD4⟩

private def dirtyInitData : ByteArray :=
  ByteArray.mk (Array.replicate 96 0xEE)

private def testPackedArg : UInt64 :=
  Writes.packU32Pair 0x12345678 0x9ABCDEF0

private def testIxBytes : ByteArray :=
  ByteArray.mk
    (u64ToLeBytes testOwnerKey.w0 ++ u64ToLeBytes testOwnerKey.w1 ++
     u64ToLeBytes testOwnerKey.w2 ++ u64ToLeBytes testOwnerKey.w3 ++
     u64ToLeBytes testPackedArg).toArray

private def testInputs : Query.Inputs (Fin 2) where
  pid := testPid
  ix := testIxBytes
  key
    | ⟨0, _⟩ => testRecKey
    | ⟨1, _⟩ => testOwnerKey
  acct
    | ⟨0, _⟩ => { key := testRecKey, owner := testPid, lamports := 1000, data := dirtyInitData,
                  executable := false }
    | ⟨1, _⟩ => { key := testOwnerKey, owner := Pubkey.zero, lamports := 500, data := ByteArray.empty,
                  executable := false }
  writable
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => false
  signer
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true

private def expectedInitWords : Contract.Words :=
  (Writes.putPubkey 0 testOwnerKey
    (Writes.putU32InWord 32 0x12345678 0x9ABCDEF0
      (Writes.putU8sInWord 40 1 2 3 4 5 6 7 8
        (Writes.putZeroWords 48 4 Writes.nil)))).words

private def appliedTestData : ByteArray :=
  let db : AccountDb := fun k => if k = testRecKey then testInputs.acct 0 else testInputs.acct 1
  ((Contract.words testRecKey expectedInitWords).apply db testRecKey).data

#guard (Writes.putZeroWords 48 4 Writes.nil).words.length == 4
#guard byteArrayReadPubkey appliedTestData 0 == testOwnerKey
#guard byteArrayReadU32 appliedTestData 32 == 0x12345678
#guard byteArrayReadU32 appliedTestData 36 == 0x9ABCDEF0
#guard byteArrayRead appliedTestData 40 == 1
#guard byteArrayRead appliedTestData 47 == 8
#guard byteArrayReadU64 appliedTestData 48 == 0
#guard byteArrayReadU64 appliedTestData 72 == 0
#guard byteArrayRead appliedTestData 80 == 0xEE

theorem initRecordHandler_eval_concrete :
    initRecordHandler.toUpdate.eval testInputs 42 = .ok expectedInitWords :=
  rfl

/-! ### 3. Generic Universal Readback, Frame, `pubkeyCopy`, & `zeroWords` Witnesses -/

theorem zeroWords_4_readback_and_frame (db : AccountDb) (k : Pubkey)
    (hSz : 96 ≤ (db k).data.size) :
    let out := ((Contract.words k (Writes.putZeroWords 48 4 Writes.nil).words).apply db k).data
    byteArrayReadU64 out 48 = 0 ∧
    byteArrayReadU64 out 56 = 0 ∧
    byteArrayReadU64 out 64 = 0 ∧
    byteArrayReadU64 out 72 = 0 ∧
    byteArrayReadU64 out 80 = byteArrayReadU64 (db k).data 80 := by
  have hFit : (48 : UInt64).toNat + 8 * 4 ≤ (db k).data.size := by
    change 48 + 8 * 4 ≤ (db k).data.size
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact apply_putZeroWords_read_u64 db k 48 4 hFit (by decide) (idx := 0) (by decide)
  · exact apply_putZeroWords_read_u64 db k 48 4 hFit (by decide) (idx := 1) (by decide)
  · exact apply_putZeroWords_read_u64 db k 48 4 hFit (by decide) (idx := 2) (by decide)
  · exact apply_putZeroWords_read_u64 db k 48 4 hFit (by decide) (idx := 3) (by decide)
  · exact apply_putZeroWords_preserves_other_u64 db k 48 4 80 hFit (by decide) (by decide)

theorem u32Pair_and_u8s_roundtrip (db : AccountDb) (k : Pubkey) (hSz : 64 ≤ (db k).data.size)
    (lo hi : UInt32) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let out32 := ((Contract.words k (Writes.putU32InWord 32 lo hi Writes.nil).words).apply db k).data
    let out8 := ((Contract.words k (Writes.putU8sInWord 40 b0 b1 b2 b3 b4 b5 b6 b7 Writes.nil).words).apply
      db k).data
    byteArrayReadU32 out32 32 = lo ∧
    byteArrayReadU32 out32 36 = hi ∧
    byteArrayReadU64 out32 40 = byteArrayReadU64 (db k).data 40 ∧
    byteArrayRead out8 40 = b0 ∧
    byteArrayRead out8 47 = b7 := by
  have hFit32 : (32 : UInt64).toNat + 8 ≤ (db k).data.size := by
    change 32 + 8 ≤ (db k).data.size
    omega
  have hFit40 : (40 : UInt64).toNat + 8 ≤ (db k).data.size := by
    change 40 + 8 ≤ (db k).data.size
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact apply_putU32InWord_read_lo db k 32 lo hi hFit32
  · exact apply_putU32InWord_read_hi db k 32 lo hi hFit32
  · exact apply_putU32InWord_preserves_other_u64 db k 32 lo hi 40 (by decide)
  · exact apply_putU8sInWord_read_byte db k 40 b0 b1 b2 b3 b4 b5 b6 b7 hFit40 (lane := 0) (by decide)
  · exact apply_putU8sInWord_read_byte db k 40 b0 b1 b2 b3 b4 b5 b6 b7 hFit40 (lane := 7) (by decide)

theorem emit_zeroWords_4_eq (base off : Ptr) :
    (Writes.putZeroWords off 4 Writes.nil).emit base (Pure.pure ()) =
      CPI.zeroWords base off 4 :=
  putZeroWords_emit_eq_zeroWords base off 4 (by decide)

theorem emit_putPubkey_eq_pubkeyCopy_example (s : SvmState) :
    (Writes.putPubkey 0 (readPubkey s (ACC_MEM_LO + 0x100)) Writes.nil).emit
      (ACC_MEM_LO + 0x200) (Pure.pure ()) s =
      pubkeyCopy (ACC_MEM_LO + 0x200 + 0) (ACC_MEM_LO + 0x100) s :=
  putPubkey_emit_eq_pubkeyCopy (ACC_MEM_LO + 0x200) 0 (ACC_MEM_LO + 0x100) s
    (by decide) (by decide) (by
      unfold spansDisjoint
      decide)

/-! ### 4. Live Strict Compiler Certification Gate + Hygiene & Axiom Audit -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``initRecordEntry, ``packedWriteEntry, ``zeroWordsEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      Lean.logInfo m!"[CERTIFIED STRICT] {nm}: insns={res.insnCount} stack={res.stackBytes}B heap={res.heapBytes}B"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslWritesExtTest."

end LeanSVM.Verify.DslWritesExtTest
