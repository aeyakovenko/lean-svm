import LeanSVM.Verify.DslIxSysvar
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
`queryIxSysvarAccountKey` in a compiled program, and on concrete bytes: the second account of a two-account entry is
read, a third is refused.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslIxSysvarKeyTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslIxSysvar
open LeanSVM.Verify.DslPubkeyQuery

private abbrev Role := Fin 2

@[inline] private def two (a0 a1 : AccountView) (i : Role) : AccountView :=
  match i.val with | 0 => a0 | _ => a1

/-! ### Compiled -/

/-- Stores the key of account 3 of the running instruction in the target's data. -/
@[inline] def storeKeySpec (target ixSys : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) : SolanaM Unit := do
  let wr ← AccountView.isWritable target
  SolanaM.require wr Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr target) pid
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen target
  SolanaM.require (dlen >= 32) Err.invalidAccountData
  let cur : Query.Cursor Role := Query.Cursor.fixed (two target ixSys) ix pid
  (requireIxSysvar (l := 0) 1 Err.invalidAccountData).run cur
  let (_, entry) ← (queryIxSysvarCurrentEntry (l := 0) 1 Err.invalidAccountData).run cur
  let key ← (queryIxSysvarAccountKey (l := 0) 1 entry 3 Err.invalidAccountData).run cur
  storeU64 (AccountView.dataPtr target) 0 key.w0
  storeU64 (AccountView.dataPtr target) 8 key.w1
  storeU64 (AccountView.dataPtr target) 16 key.w2
  storeU64 (AccountView.dataPtr target) 24 key.w3

def storeKey (input : Ptr) : SolanaM Unit := do
  let (target, ixSys, ix, pid) ← Input.parseStrict2 input Err.invalidAccountData
  unroll_handler [storeKeySpec, two, requireIxSysvar, requireKeyEqConst, keyEqConst, queryIxSysvarCurrentEntry,
    queryIxSysvarCurrentIndex, queryIxSysvarEntry, queryIxSysvarAccountKey, queryU16, pubkeyField, Query.size,
    Query.bind, Query.pure, Query.check, Query.Key.ptr, sysvarInstructionsId]
    (storeKeySpec target ixSys ix pid)

theorem storeKey_eq (input : Ptr) :
    storeKey input = (Input.parseStrict2 input Err.invalidAccountData >>= fun r =>
      storeKeySpec r.1 r.2.1 r.2.2.1 r.2.2.2) := rfl

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``storeKey with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "storeKey: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] storeKey: insns={res.insnCount}"
  | .error err => throwError "storeKey does not certify: {err}"

/-! ### On concrete bytes -/

private def key : Pubkey := ⟨1, 2, 3, 4⟩

/-- An entry at offset 4 with two accounts, so the second key starts at 4 + 3 + 33. -/
private def bytes : ByteArray := ByteArray.mk (Array.replicate 40 0 ++ (pubkeyToBytes key).toArray)

private def entry : IxSysvarEntry := ⟨4, 2, 72, Pubkey.zero, 0, 106⟩

private def inputs : Query.Inputs Unit :=
  { key := fun _ => sysvarInstructionsId
    acct := fun _ => { key := sysvarInstructionsId, owner := Pubkey.zero, lamports := 1, data := bytes,
                       executable := false }
    writable := fun _ => false
    signer := fun _ => false
    ix := ByteArray.empty
    pid := Pubkey.zero }

theorem second_account_read : (queryIxSysvarAccountKey (l := 0) () entry 1).eval inputs = .ok key := by
  refine (queryIxSysvarAccountKey_eval_ok_iff () entry 1 _ inputs key).mpr ⟨by decide, by decide, ?_⟩
  decide

theorem third_account_refused :
    (queryIxSysvarAccountKey (l := 0) () entry 2).eval inputs = .error Err.invalidInstructionData := by rfl

/-- The account count allows account 1, but its key is not inside an account of 40 bytes. -/
theorem short_account_refused :
    (queryIxSysvarAccountKey (l := 0) () entry 1).eval
      { inputs with acct := fun _ => { inputs.acct () with data := ByteArray.mk (Array.replicate 40 0) } } =
        .error Err.invalidInstructionData := by rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslIxSysvarKeyTest."

end LeanSVM.Verify.DslIxSysvarKeyTest
