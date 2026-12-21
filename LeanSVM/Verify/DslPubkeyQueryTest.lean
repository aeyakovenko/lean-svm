import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPubkeyQueryTest

Regression & strict compiler certification suite for `lean-svm#128` Item `#23` (`DslPubkeyQuery`):
1. `initAdminHandler` — checks that the 32-byte admin pubkey field at offset 8 is `Pubkey.zero`
   (`requirePubkeyFieldIsZero`), reads the new 32-byte admin pubkey from instruction bytes `0..31`
   (`argPubkey 0`), and writes all 32 bytes via `putPubkey 8 newAdmin Writes.nil`.
2. `updateCfgHandler` — guards the 32-byte admin pubkey field against a constant `EXPECTED_ADMIN`
   (`requirePubkeyFieldEqConst 0 8 EXPECTED_ADMIN`) AND account 1's key (`requireKeyEqConst`),
   reads the 32-byte pubkey field (`pubkeyField 0 8`), and updates the `u64` parameter at offset 40.
3. Concrete non-vacuous witnesses proving accept + reject with exact error codes, `putPubkey`
   roundtrip + frame (`apply_putPubkey_read_self`, `apply_putPubkey_preserves_other_u64`), AND
   `compileEntrypointCertifiedStrict` (0 heap, `lowerValid = true`) on both compiled entrypoints!
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPubkeyQueryTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslPubkeyQuery

def ADMIN_MAGIC : UInt64 := 0x0000000041444D31
def EXPECTED_ADMIN : Pubkey := ⟨0x1111, 0x2222, 0x3333, 0x4444⟩
def ERR_ALREADY_INIT : UInt64 := 801
def ERR_BAD_ADMIN : UInt64 := 802
def ERR_BAD_SIGNER : UInt64 := 803
def ERR_ZERO_NEW_ADMIN : UInt64 := 804

def adminAcctSpec : AccountSpec (Fin 2) where
  writable := true
  owner := .program
  minSize := 48
  magic := some (0, ADMIN_MAGIC)

def signerSpec : AccountSpec (Fin 2) where
  signer := true

/-! ### 1. `initAdminHandler`: `requirePubkeyFieldIsZero` + `argPubkey` + `putPubkey` -/

def initAdminHandler : VerifiedHandler (Fin 2) 32 Pubkey Pubkey where
  target := 0
  specs := [(0, adminAcctSpec), (1, signerSpec)]
  distinct := [(0, 1)]
  read := do
    requirePubkeyFieldIsZero 0 8 ERR_ALREADY_INIT
    argPubkey 0
  compute := fun pk _ => do
    Scalar.require ((pk.w0 ||| pk.w1 ||| pk.w2 ||| pk.w3) != 0) ERR_ZERO_NEW_ADMIN
    return pk
  fields := fun _ _ pk => putPubkey 8 pk Writes.nil
  event := fun _ _ pk => ⟨1, pk.w0, pk.w1, pk.w2, pk.w3⟩

def initAdminEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [requirePubkeyFieldIsZero, pubkeyFieldIsZero, argPubkey, putPubkey]
    (initAdminHandler.entry getClockSlot Err.invalidAccountData input)

theorem initAdminEntry_eq :
    initAdminEntry = initAdminHandler.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem initAdminHandler_bounded : initAdminHandler.toUpdate.Bounded :=
  initAdminHandler.bounded
    (fun p hp => by
      simp only [initAdminHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : adminAcctSpec.Sat x 0 := hSat (0, adminAcctSpec) (by simp [initAdminHandler])
      exact ⟨requirePubkeyFieldIsZero_bounded 0 8 ERR_ALREADY_INIT (h0.fits (by decide) (by decide)),
        fun _ _ => trivial⟩)

theorem initAdminHandler_safe : initAdminHandler.toUpdate.Safe :=
  initAdminHandler.safe (specT := adminAcctSpec) (by simp [initAdminHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ =>
      putPubkey_fits (by decide) (by decide) (fun _ hf => nomatch hf))

/-! ### 2. `updateCfgHandler`: `requirePubkeyFieldEqConst` + `requireKeyEqConst` + `pubkeyField` -/

def updateCfgHandler : VerifiedHandler (Fin 2) 8 (Pubkey × UInt64) UInt64 where
  target := 0
  specs := [(0, adminAcctSpec), (1, signerSpec)]
  distinct := [(0, 1)]
  read := do
    requirePubkeyFieldEqConst 0 8 EXPECTED_ADMIN ERR_BAD_ADMIN
    requireKeyEqConst (.account 1) EXPECTED_ADMIN ERR_BAD_SIGNER
    let pk ← pubkeyField 0 8
    let val ← Query.arg 0
    return (pk, val)
  compute := fun v _ => Scalar.pure v.2
  fields := fun _ _ val => Writes.put 40 val Writes.nil
  event := fun v _ val => ⟨2, v.1.w0, val, 0, 0⟩

def updateCfgEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [requirePubkeyFieldEqConst, pubkeyFieldEqConst, requireKeyEqConst, keyEqConst,
    pubkeyField, EXPECTED_ADMIN]
    (updateCfgHandler.entry noClock Err.invalidAccountData input)

theorem updateCfgEntry_eq :
    updateCfgEntry = updateCfgHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem updateCfgHandler_bounded : updateCfgHandler.toUpdate.Bounded :=
  updateCfgHandler.bounded
    (fun p hp => by
      simp only [updateCfgHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : adminAcctSpec.Sat x 0 := hSat (0, adminAcctSpec) (by simp [updateCfgHandler])
      have hFit : Fits x 0 8 32 := h0.fits (by decide) (by decide)
      refine ⟨requirePubkeyFieldEqConst_bounded 0 8 EXPECTED_ADMIN ERR_BAD_ADMIN hFit, fun _ _ => ?_⟩
      refine ⟨requireKeyEqConst_bounded (.account 1) EXPECTED_ADMIN ERR_BAD_SIGNER trivial, fun _ _ => ?_⟩
      exact ⟨hFit, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

theorem updateCfgHandler_safe : updateCfgHandler.toUpdate.Safe :=
  updateCfgHandler.safe (specT := adminAcctSpec) (by simp [updateCfgHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [updateCfgHandler, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl
      dsimp only
      decide)

/-! ### 3. Concrete Non-Vacuous Witnesses (Accept, Reject, `putPubkey` Readback & Frame) -/

private def testPid : Pubkey := ⟨1, 2, 3, 4⟩
private def testCfgKey : Pubkey := ⟨10, 0, 0, 0⟩
private def wrongAdmin : Pubkey := ⟨0x9999, 0, 0, 0⟩

private def pubkeyBytes (pk : Pubkey) : List UInt8 :=
  u64ToLeBytes pk.w0 ++ u64ToLeBytes pk.w1 ++ u64ToLeBytes pk.w2 ++ u64ToLeBytes pk.w3

private def mkAdminData (admin : Pubkey) : ByteArray :=
  patch (patch (ByteArray.mk (Array.replicate 48 0)) 0 (u64ToLeBytes ADMIN_MAGIC)) 8 (pubkeyBytes admin)

private def mkInitInputs (curAdmin newAdmin : Pubkey) : Query.Inputs (Fin 2) where
  pid := testPid
  ix := ByteArray.mk (pubkeyBytes newAdmin).toArray
  key
    | ⟨0, _⟩ => testCfgKey
    | ⟨1, _⟩ => EXPECTED_ADMIN
  acct
    | ⟨0, _⟩ => { key := testCfgKey, owner := testPid, lamports := 1000, data := mkAdminData curAdmin,
                  executable := false }
    | ⟨1, _⟩ => { key := EXPECTED_ADMIN, owner := Pubkey.zero, lamports := 500, data := ByteArray.empty,
                  executable := false }
  writable
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => false
  signer
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true

private def mkUpdateInputs (storedAdmin signerKey : Pubkey) (val : UInt64) : Query.Inputs (Fin 2) where
  pid := testPid
  ix := ByteArray.mk (u64ToLeBytes val).toArray
  key
    | ⟨0, _⟩ => testCfgKey
    | ⟨1, _⟩ => signerKey
  acct
    | ⟨0, _⟩ => { key := testCfgKey, owner := testPid, lamports := 1000, data := mkAdminData storedAdmin,
                  executable := false }
    | ⟨1, _⟩ => { key := signerKey, owner := Pubkey.zero, lamports := 500, data := ByteArray.empty,
                  executable := false }
  writable
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => false
  signer
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true

theorem initAdmin_zero_accepts :
    initAdminHandler.toUpdate.eval (mkInitInputs Pubkey.zero EXPECTED_ADMIN) 0 =
      .ok (putPubkey 8 EXPECTED_ADMIN Writes.nil).words :=
  rfl

theorem initAdmin_nonzero_rejects :
    initAdminHandler.toUpdate.eval (mkInitInputs EXPECTED_ADMIN wrongAdmin) 0 =
      .error ERR_ALREADY_INIT :=
  rfl

theorem updateCfg_matching_accepts :
    updateCfgHandler.toUpdate.eval (mkUpdateInputs EXPECTED_ADMIN EXPECTED_ADMIN 77) 0 =
      .ok (Writes.put 40 77 Writes.nil).words :=
  rfl

theorem updateCfg_wrong_admin_rejects :
    updateCfgHandler.toUpdate.eval (mkUpdateInputs wrongAdmin EXPECTED_ADMIN 77) 0 =
      .error ERR_BAD_ADMIN :=
  rfl

theorem updateCfg_wrong_signer_rejects :
    updateCfgHandler.toUpdate.eval (mkUpdateInputs EXPECTED_ADMIN wrongAdmin 77) 0 =
      .error ERR_BAD_SIGNER :=
  rfl

theorem initAdmin_putPubkey_roundtrip_and_frame (db : AccountDb) (k : Pubkey)
    (hSz : 48 ≤ (db k).data.size) (pk : Pubkey) :
    let db' := (Contract.words k (putPubkey 8 pk Writes.nil).words).apply db
    byteArrayReadPubkey (db' k).data 8 = pk ∧
    byteArrayReadU64 (db' k).data 0 = byteArrayReadU64 (db k).data 0 ∧
    byteArrayReadU64 (db' k).data 40 = byteArrayReadU64 (db k).data 40 := by
  have hFit : (8 : UInt64).toNat + 32 ≤ (db k).data.size := by
    change 8 + 32 ≤ (db k).data.size
    omega
  exact ⟨apply_putPubkey_read_self db k 8 pk hFit (by decide),
    apply_putPubkey_preserves_other_u64 db k 8 pk 0 (by decide) (by decide),
    apply_putPubkey_preserves_other_u64 db k 8 pk 40 (by decide) (by decide)⟩

/-! ### 4. Live Strict Compiler Certification Gate + Hygiene & Axiom Audit -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``initAdminEntry, ``updateCfgEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      Lean.logInfo m!"[CERTIFIED STRICT] {nm}: insns={res.insnCount} stack={res.stackBytes}B heap={res.heapBytes}B"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPubkeyQueryTest."

end LeanSVM.Verify.DslPubkeyQueryTest
