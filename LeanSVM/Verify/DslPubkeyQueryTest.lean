import LeanSVM.Verify.Arguments
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPubkeyQueryTest

Regression & strict compiler certification suite for `DslPubkeyQuery`:
1. `initAdminHandler` — checks that the 32-byte admin pubkey field at offset 8 is `Pubkey.zero`
   (`requirePubkeyFieldIsZero`), reads the new 32-byte admin pubkey from instruction bytes `0..31`
   (`argPubkey 0`), and writes all 32 bytes via `putPubkey 8 newAdmin Writes.nil`.
2. `updateCfgHandler` — guards the 32-byte admin pubkey field against a constant `EXPECTED_ADMIN`
   (`requirePubkeyFieldEqConst 0 8 EXPECTED_ADMIN`) AND account 1's key (`requireKeyEqConst`),
   reads the 32-byte pubkey field (`pubkeyField 0 8`), and updates the `u64` parameter at offset 40.
3. Concrete non-vacuous witnesses proving accept + reject with exact error codes, `putPubkey`
   roundtrip + frame (`apply_putPubkey_read_self`, `apply_putPubkey_preserves_other_u64`), AND
   `compileEntrypointCertifiedStrict` (0 heap, `lowerValid = true`) on both compiled entrypoints.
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

arguments AdminArgs where
  admin : pubkey @ 0

def initAdminHandler (_ : UInt64) : Handler 1 (Fin 2) 32 Pubkey Pubkey where
  targets := fun _ => 0
  specs := [(0, adminAcctSpec), (1, signerSpec)]
  distinct := [(0, 1)]
  read := do
    requirePubkeyFieldIsZero 0 8 ERR_ALREADY_INIT
    AdminArgs.arg.admin
  compute := fun pk _ => do
    Scalar.require ((pk.w0 ||| pk.w1 ||| pk.w2 ||| pk.w3) != 0) ERR_ZERO_NEW_ADMIN
    return pk
  fields := fun _ _ _ pk => putPubkey 8 pk Writes.nil
  event := fun _ _ pk => ⟨1, pk.w0, pk.w1, pk.w2, pk.w3⟩

def initAdminEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [requirePubkeyFieldIsZero, pubkeyFieldIsZero, argPubkey, putPubkey]
    (Handler.entry initAdminHandler getClockSlot Err.invalidAccountData input)

theorem initAdminEntry_eq :
    initAdminEntry = Handler.entry initAdminHandler getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem initAdminHandler_bounded (now : UInt64) : (initAdminHandler now).toUpdateN.Bounded := by
  dsl_bounded initAdminHandler now

theorem initAdminHandler_safe (now : UInt64) : (initAdminHandler now).toUpdateN.Safe := by
  dsl_safe initAdminHandler now

/-! ### 2. `updateCfgHandler`: `requirePubkeyFieldEqConst` + `requireKeyEqConst` + `pubkeyField` -/

arguments CfgArgs where
  value : u64 @ 0

def updateCfgHandler (_ : UInt64) : Handler 1 (Fin 2) 8 (Pubkey × UInt64) UInt64 where
  targets := fun _ => 0
  specs := [(0, adminAcctSpec), (1, signerSpec)]
  distinct := [(0, 1)]
  read := do
    requirePubkeyFieldEqConst 0 8 EXPECTED_ADMIN ERR_BAD_ADMIN
    requireKeyEqConst (.account 1) EXPECTED_ADMIN ERR_BAD_SIGNER
    let pk ← pubkeyField 0 8
    let val ← CfgArgs.arg.value
    return (pk, val)
  compute := fun v _ => Scalar.pure v.2
  fields := fun _ _ _ val => Writes.put 40 val Writes.nil
  event := fun v _ val => ⟨2, v.1.w0, val, 0, 0⟩

def updateCfgEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [requirePubkeyFieldEqConst, pubkeyFieldEqConst, requireKeyEqConst, keyEqConst,
    pubkeyField, EXPECTED_ADMIN]
    (Handler.entry updateCfgHandler noClock Err.invalidAccountData input)

theorem updateCfgEntry_eq :
    updateCfgEntry = Handler.entry updateCfgHandler noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem updateCfgHandler_bounded (now : UInt64) : (updateCfgHandler now).toUpdateN.Bounded := by
  dsl_bounded updateCfgHandler now

theorem updateCfgHandler_safe (now : UInt64) : (updateCfgHandler now).toUpdateN.Safe := by
  dsl_safe updateCfgHandler now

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
    (initAdminHandler 0).toUpdateN.eval (mkInitInputs Pubkey.zero EXPECTED_ADMIN) 0 =
      .ok (fun _ => (putPubkey 8 EXPECTED_ADMIN Writes.nil).words) :=
  rfl

theorem initAdmin_nonzero_rejects :
    (initAdminHandler 0).toUpdateN.eval (mkInitInputs EXPECTED_ADMIN wrongAdmin) 0 =
      .error ERR_ALREADY_INIT :=
  rfl

theorem updateCfg_matching_accepts :
    (updateCfgHandler 0).toUpdateN.eval (mkUpdateInputs EXPECTED_ADMIN EXPECTED_ADMIN 77) 0 =
      .ok (fun _ => (Writes.put 40 77 Writes.nil).words) :=
  rfl

theorem updateCfg_wrong_admin_rejects :
    (updateCfgHandler 0).toUpdateN.eval (mkUpdateInputs wrongAdmin EXPECTED_ADMIN 77) 0 =
      .error ERR_BAD_ADMIN :=
  rfl

theorem updateCfg_wrong_signer_rejects :
    (updateCfgHandler 0).toUpdateN.eval (mkUpdateInputs EXPECTED_ADMIN wrongAdmin 77) 0 =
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
