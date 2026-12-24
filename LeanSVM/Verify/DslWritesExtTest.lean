import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslWritesExtTest

Regression, theorem-witness, `#guard`, and strict compiler certification suite for
`LeanSVM.Verify.DslWritesExt`:
1. Composed `Handler` using `Writes.putPubkey`, `Writes.putZeroWords`,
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

/-! ### 1. Composed `Handler` Using All Four `Writes.*` Combinators -/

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

def initRecordHandler (_ : UInt64) : Handler 1 (Fin 2) 40 (Pubkey × UInt64) (Pubkey × UInt32 × UInt32) where
  targets := fun _ => 0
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
  fields := fun _ _ _ res =>
    Writes.putPubkey 0 res.1
      (Writes.putU32InWord 32 res.2.1 res.2.2
        (Writes.putU8sInWord 40 1 2 3 4 5 6 7 8
          (Writes.putZeroWords 48 4 Writes.nil)))
  event := fun _ slot res => ⟨1, res.2.1.toUInt64, res.2.2.toUInt64, slot, 0⟩

def initRecordEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [DslPubkeyQuery.argPubkey, Writes.putPubkey, Writes.putPubkeyWords, Writes.putU32InWord,
    Writes.putU8sInWord, Writes.putZeroWords, Writes.emitZeroWords]
    (Handler.entry initRecordHandler noClock Err.invalidAccountData input)

theorem initRecordEntry_eq :
    initRecordEntry = Handler.entry initRecordHandler noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-- Dedicated 0-heap certified handler exercising `Writes.putU32InWord` + `Writes.putU8sInWord`. -/
def packedWriteHandler (_ : UInt64) : Handler 1 (Fin 2) 8 UInt64 (UInt32 × UInt32) where
  targets := fun _ => 0
  specs := [(0, initSpec), (1, authSpec)]
  distinct := []
  read := Query.arg 0
  compute := fun v _ => Scalar.pure (v.toUInt32, (v >>> 32).toUInt32)
  fields := fun _ _ _ res =>
    Writes.putU32InWord 32 res.1 res.2
      (Writes.putU8sInWord 40 1 2 3 4 5 6 7 8 Writes.nil)
  event := fun _ slot res => ⟨1, res.1.toUInt64, res.2.toUInt64, slot, 0⟩

/-- Dedicated 0-heap certified handler exercising `Writes.putZeroWords`. -/
def zeroWordsHandler (_ : UInt64) : Handler 1 (Fin 2) 8 UInt64 UInt64 where
  targets := fun _ => 0
  specs := [(0, initSpec), (1, authSpec)]
  distinct := []
  read := Query.arg 0
  compute := fun v _ => Scalar.pure v
  fields := fun _ _ _ _ => Writes.putZeroWords 48 2 Writes.nil
  event := fun _ slot v => ⟨2, v, slot, 0, 0⟩

def packedWriteEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [Writes.putU32InWord, Writes.putU8sInWord]
    (Handler.entry packedWriteHandler noClock Err.invalidAccountData input)

def zeroWordsEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [Writes.putZeroWords, Writes.emitZeroWords]
    (Handler.entry zeroWordsHandler noClock Err.invalidAccountData input)

theorem packedWriteEntry_eq :
    packedWriteEntry = Handler.entry packedWriteHandler noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem zeroWordsEntry_eq :
    zeroWordsEntry = Handler.entry zeroWordsHandler noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem initRecordHandler_bounded (now : UInt64) : (initRecordHandler now).toUpdateN.Bounded := by
  dsl_bounded initRecordHandler now

theorem initRecordHandler_safe (now : UInt64) : (initRecordHandler now).toUpdateN.Safe := by
  refine (initRecordHandler now).safe (tSpecs := fun _ => initSpec) (fun i j ne => absurd (Subsingleton.elim i j) ne)
    (fun _ => by simp [initRecordHandler]) (fun _ => rfl) (fun _ => rfl) ?_
  intro _ _ _ _ _ _ _ _ _ _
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
    (initRecordHandler 0).toUpdateN.eval testInputs 42 = .ok (fun _ => expectedInitWords) :=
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
