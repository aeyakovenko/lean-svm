import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.VerifiedHandlerCert
import LeanSVM.Verify.SplExitAuto
import LeanSVM.Svm.WitnessKit
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCheckedResultTest

From a certified binary to the chain (`lean-svm#132`): `depositEntry` compiles and certifies, `checked_result` speaks
of the binary that comes out, and on concrete accounts a deposit commits and a deposit of 0 is refused.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslCheckedResultTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.CheckedProgramAuto LeanSVM.Svm.WitnessKit

def VAULT_MAGIC : UInt64 := 0x434845434B454431
def POOL_MAGIC  : UInt64 := 0x434845434B454432
def ERR_ZERO    : UInt64 := 0x4101

def mkVaultSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner := .program
  minSize := 24
  magic := some (0, VAULT_MAGIC)

def mkAuthSpec (n : Nat) : AccountSpec (Fin n) where
  signer := true

theorem fits_put24 (v1 v2 : UInt64) :
    Contract.Fits 24 (Writes.put 8 v1 (Writes.put 16 v2 Writes.nil)).words := by
  intro f hf
  simp only [Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  all_goals dsimp only
  all_goals decide

theorem fits_put0_16 (v1 v2 : UInt64) :
    Contract.Fits 24 (Writes.put 0 v1 (Writes.put 16 v2 Writes.nil)).words := by
  intro f hf
  simp only [Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  all_goals dsimp only
  all_goals decide

/-! ### 1. `VerifiedHandler` (`depositHandler`) -> `depositEntry` -> `checked_result` -/

def depositHandler : VerifiedHandler (Fin 2) 8 (UInt64 × UInt64) UInt64 where
  target := 0
  specs := [(0, mkVaultSpec 2), (1, mkAuthSpec 2)]
  distinct := [(0, 1)]
  read := do
    let bal ← Query.word 0 8
    let amt ← Query.arg 0
    return (bal, amt)
  compute := fun v _slot => do
    requirePos v.2 ERR_ZERO
    checkedAdd v.1 v.2
  fields := fun _ slot newBal => Writes.put 8 newBal (Writes.put 16 slot Writes.nil)
  event := fun v slot newBal => ⟨1, v.1, v.2, newBal, slot⟩

def depositEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry depositHandler getClockSlot Err.invalidAccountData input

theorem depositEntry_eq :
    depositEntry = depositHandler.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem depositHandler_bounded : depositHandler.toUpdate.Bounded :=
  depositHandler.bounded
    (fun p hp => by
      simp only [depositHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : (mkVaultSpec 2).Sat x 0 := hSat (0, mkVaultSpec 2) (by simp [depositHandler])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

theorem depositHandler_safe : depositHandler.toUpdate.Safe :=
  depositHandler.safe (specT := mkVaultSpec 2) (by simp [depositHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => fits_put24 _ _)

/-- Generic `VerifiedHandler.checked_result` instance directly over compiled `depositEntry`. -/
theorem depositEntry_checked_result {sz hex} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input}
    (S : StrictInput.Prefix 2 c ms sg ix pid) (sp slot : UInt64) (hLen : 2 ≤ ms.length)
    {w : SvmState}
    (time : TxExecState (fun _ => False) getClockSlot { S.slots.sPre with stackSp := sp } slot w)
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art depositEntry lowerPriv xIn
        { S.slots.sPre with stackSp := sp } ∨
      DirectRuntimeObligations art depositEntry lowerPriv xIn
        { S.slots.sPre with stackSp := sp }) :
    Contract.CheckedResult art xIn
      (depositHandler.model (Query.inputs c ms sg ix pid (prefixIndex 2 hLen)) slot)
      (fun _ _ => False) ⟨pid, ms, sg⟩ c :=
  depositHandler.checked_result art depositHandler_safe depositHandler_bounded S
    Err.invalidAccountData sp slot hLen time ptr (depositEntry_eq ▸ obs)

/-! ### 3. Shared Real `Chain`-Consistent Fixture Builders (`WitnessKit.mkChain`) -/

def testPid      : Pubkey := ⟨1, 0, 0, 0⟩
def testVaultKey : Pubkey := ⟨2, 0, 0, 0⟩
def testPoolKey  : Pubkey := ⟨3, 0, 0, 0⟩
def testSrcKey   : Pubkey := ⟨4, 0, 0, 0⟩
def testMintKey  : Pubkey := ⟨5, 0, 0, 0⟩
def testDstKey   : Pubkey := ⟨6, 0, 0, 0⟩
def testAuthKey  : Pubkey := ⟨7, 0, 0, 0⟩

def mkVaultData (magic bal slot : UInt64) : ByteArray :=
  patchFieldList 24 [(0, u64ToLeBytes magic), (8, u64ToLeBytes bal), (16, u64ToLeBytes slot)]

def testVaultAcct (bal : UInt64) : ChainAcct :=
  ⟨testVaultKey, testPid, 5000, mkVaultData VAULT_MAGIC bal 0, false⟩

def testPoolAcct (bal : UInt64) : ChainAcct :=
  ⟨testPoolKey, testPid, 5000, mkVaultData POOL_MAGIC bal 0, false⟩

def testTokProgAcct : ChainAcct :=
  ⟨splTokenProgId, systemProgId, 1, ByteArray.empty, true⟩

def testSrcAcct (bal : UInt64) : ChainAcct :=
  ⟨testSrcKey, splTokenProgId, 2039280,
    patchFieldList 165
      [(0, pubkeyToBytes testMintKey), (32, pubkeyToBytes testAuthKey),
       (64, u64ToLeBytes bal), (108, [1])], false⟩

def testMintAcct : ChainAcct :=
  ⟨testMintKey, splTokenProgId, 1461600, patchFieldList 82 [(44, [6, 1])], false⟩

def testDstAcct (bal : UInt64) : ChainAcct :=
  ⟨testDstKey, splTokenProgId, 2039280,
    patchFieldList 165
      [(0, pubkeyToBytes testMintKey), (32, pubkeyToBytes testVaultKey),
       (64, u64ToLeBytes bal), (108, [1])], false⟩

def testAuthAcct : ChainAcct :=
  ⟨testAuthKey, systemProgId, 1000, ByteArray.empty, false⟩

def u64Ix (v : UInt64) : ByteArray := ⟨(u64ToLeBytes v).toArray⟩

theorem chain_acctOrEmpty_key (c : Chain) (k : Pubkey) :
    (c.acctOrEmpty k).key = k := by
  simp only [Chain.acctOrEmpty]
  cases h : c.accts k with
  | none => rfl
  | some a => exact c.keysConsistent k a h

theorem clock_on_sPre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} :
    ∃ w, getClockSlot b.sPre = .ok c.slot w ∧
      TxExecState (fun _ => False) getClockSlot b.sPre c.slot w ∧
      w.stackSp = STACK_MEM_HI - 40 ∧
      ∃ m, w = { b.sPre with mem := m, stackSp := STACK_MEM_HI - 40 } := by
  have hRoom : MathSpecs.StackRoom b.sPre 41 :=
    ⟨by change 41 ≤ STACK_MEM_HI.toNat
        decide, Nat.le_refl _⟩
  have hAlign : b.sPre.stackSp.toNat % 8 = 0 := by
    change STACK_MEM_HI.toNat % 8 = 0
    decide
  obtain ⟨r, w, hExec, rfl, hSp, m, hw⟩ := SplExitAuto.clock_plain b.sPre hRoom hAlign
  exact ⟨w, hExec.run, hExec, hSp, m, hw⟩

/-! ### 4. End-to-End `serializeTx` -> `depositEntry` -> `commitTx` + Rejections -/

private def depositChain : Chain :=
  mkChain [(testVaultKey, testVaultAcct 100), (testAuthKey, testAuthAcct)] 99

private def depositMetas : List TxAccMeta :=
  [⟨testVaultKey, true⟩, ⟨testAuthKey, false⟩]

private def depositSigners : List Pubkey := [testAuthKey]

theorem depositChain_keysConsistent :
    ∀ k, (depositChain.acctOrEmpty k).key = k :=
  chain_acctOrEmpty_key depositChain

private theorem depositSetup (amt : UInt64) :
    LocalTxSetup depositChain depositMetas depositSigners (u64Ix amt) testPid := by
  have hMax : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
  refine ⟨fun m hm => ?_, by decide, by
    show (u64Ix amt).size ≤ 1232
    simp only [u64Ix, ByteArray.size, List.size_toArray, length_u64ToLeBytes]
    decide, by decide⟩
  simp only [depositMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · change (mkVaultData VAULT_MAGIC 100 0).size ≤ _
    rw [mkVaultData, size_patchFieldList 24 _, hMax]
    omega
  · exact Nat.zero_le _

private theorem deposit_eval_50 :
    depositHandler.toUpdate.eval
      (Query.inputs depositChain depositMetas depositSigners (u64Ix 50) testPid
        (prefixIndex 2 (by decide))) 99 = .ok [(8, 150), (16, 99)] :=
  rfl

private theorem deposit_eval_0 :
    depositHandler.toUpdate.eval
      (Query.inputs depositChain depositMetas depositSigners (u64Ix 0) testPid
        (prefixIndex 2 (by decide))) 99 = .error ERR_ZERO :=
  rfl

/-- End-to-end `serializeTx` -> `depositEntry` -> `commitTx` execution witness (vault 100 -> 150,
    slot = 99). -/
theorem depositEntry_exec_commit :
    ∃ post : SvmState,
      depositEntry ACC_MEM_LO
        (serializeTx depositChain depositMetas depositSigners (u64Ix 50) testPid) = .ok () post ∧
      let cPost := commitTx depositChain depositMetas depositSigners post
      byteArrayReadU64 (cPost.acctOrEmpty testVaultKey).data 8 = 150 ∧
      byteArrayReadU64 (cPost.acctOrEmpty testVaultKey).data 16 = 99 := by
  let S := StrictInput.Prefix.ofLocal 2 (depositSetup 50)
  obtain ⟨w, _, hTime, _, _, _⟩ := clock_on_sPre (b := S.slots)
  have hSp : ({ S.slots.sPre with stackSp := STACK_MEM_HI } : SvmState) = S.slots.sPre := rfl
  have hSer : ({ S.slots.sPre with stackSp := STACK_MEM_HI } : SvmState) =
      serializeTx depositChain depositMetas depositSigners (u64Ix 50) testPid := rfl
  have hVal := (depositHandler.verify_prefix depositHandler_safe depositHandler_bounded S
    Err.invalidAccountData STACK_MEM_HI 99 (by decide) (hSp.symm ▸ hTime)).valid
  rw [← depositEntry_eq, hSer] at hVal
  have hEn : (depositHandler.model
      (Query.inputs depositChain depositMetas depositSigners (u64Ix 50) testPid
        (prefixIndex 2 (by decide))) 99).Enabled (fun _ _ => False)
      ⟨testPid, depositMetas, depositSigners⟩ depositChain.acctOrEmpty := by
    simp only [VerifiedHandler.model, Query.Update.model, deposit_eval_50]
    exact Contract.words_enabled (by decide) rfl (by
      change Contract.Fits (mkVaultData VAULT_MAGIC 100 0).size _
      rw [mkVaultData, size_patchFieldList 24 _]
      exact fits_put24 150 99)
  cases hRun : depositEntry ACC_MEM_LO
      (serializeTx depositChain depositMetas depositSigners (u64Ix 50) testPid) with
  | err e post =>
    rw [hRun] at hVal
    cases hVal with
    | err hNotEn => exact absurd hEn hNotEn
  | ok u post =>
    cases u
    rw [hRun] at hVal
    cases hVal with
    | ok _ hEnc =>
      refine ⟨post, rfl, ?_, ?_⟩
      · have hCom := congrFun (Contract.commit_eq hEnc) testVaultKey
        dsimp only [Chain.acctOrEmpty]
        rw [hCom]
        simp only [Contract.commit, VerifiedHandler.model, Query.Update.model,
          deposit_eval_50, Query.Update.contract]
        rfl
      · have hCom := congrFun (Contract.commit_eq hEnc) testVaultKey
        dsimp only [Chain.acctOrEmpty]
        rw [hCom]
        simp only [Contract.commit, VerifiedHandler.model, Query.Update.model,
          deposit_eval_50, Query.Update.contract]
        rfl

/-- Real rejection witness: `depositEntry` rejects a zero deposit (`amt = 0`) on `serializeTx`. -/
theorem depositEntry_rejects_zero :
    ∃ e post,
      depositEntry ACC_MEM_LO
        (serializeTx depositChain depositMetas depositSigners (u64Ix 0) testPid) = .err e post := by
  let S := StrictInput.Prefix.ofLocal 2 (depositSetup 0)
  obtain ⟨w, _, hTime, _, _, _⟩ := clock_on_sPre (b := S.slots)
  have hSp : ({ S.slots.sPre with stackSp := STACK_MEM_HI } : SvmState) = S.slots.sPre := rfl
  have hSer : ({ S.slots.sPre with stackSp := STACK_MEM_HI } : SvmState) =
      serializeTx depositChain depositMetas depositSigners (u64Ix 0) testPid := rfl
  have hVal := (depositHandler.verify_prefix depositHandler_safe depositHandler_bounded S
    Err.invalidAccountData STACK_MEM_HI 99 (by decide) (hSp.symm ▸ hTime)).valid
  rw [← depositEntry_eq, hSer] at hVal
  cases hRun : depositEntry ACC_MEM_LO
      (serializeTx depositChain depositMetas depositSigners (u64Ix 0) testPid) with
  | ok u post =>
    cases u
    rw [hRun] at hVal
    cases hVal with
    | ok hEn _ =>
      exfalso
      simp only [VerifiedHandler.model, Query.Update.model, deposit_eval_0,
        Query.Update.contract, Contract.Enabled] at hEn
      exact Bool.noConfusion hEn
  | err e post => exact ⟨e, post, rfl⟩

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``depositEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      Lean.logInfo m!"[CERTIFIED STRICT] {nm}: insns={res.insnCount} stack={res.stackBytes}B heap={res.heapBytes}B"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCheckedResultTest."

end LeanSVM.Verify.DslCheckedResultTest
