import LeanSVM.Verify.DslSubWordAndSize
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslSubWordAndSizeTest

Regression & strict compiler certification suite for `lean-svm#128` Items `#20`, `#21`, and
`VerifiedHandlerEv.nonTarget_unchanged`:
1. **Item `#20` (Exact-size account check):** `exactCfgHandler` (`withExactSizes [(0, 24, 701)]`)
   and `ExactAccountSpec.exact` accept exact 24B accounts and reject 25B oversize and 16B
   undersize accounts with exact error code `701` (not `IAD`).
2. **Item `#21` (Sub-word `u8` / `u16` / `u32` writes + generic frame):** `flagHandler`
   (`VerifiedHandlerEv`) writes a `u8` flag at byte 4, a `u16` fee at byte 6, and a `u32` counter
   at byte 12 via `putU8` / `putU16` / `putU32`, proving self-readback, intra-word preservation,
   inter-word preservation, and 1-line `VerifiedHandlerEv.nonTarget_unchanged`.
3. **Live Strict Certification:** `compileEntrypointCertifiedStrict` certifies both compiled
   `dsl_entry` entrypoints (`exactCfgEntry`, `flagEntry`) with `0` heap and `lowerValid = true`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSubWordAndSizeTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslSubWordAndSize

def CFG_MAGIC : UInt64 := 0x0000000043464731
def ERR_EXACT : UInt64 := 701

def cfgSpec : AccountSpec (Fin 2) where
  writable := true
  owner := .program
  minSize := 24
  errSize := ERR_EXACT
  magic := some (0, CFG_MAGIC)

def cfgExactSpec : ExactAccountSpec (Fin 2) :=
  ExactAccountSpec.exact cfgSpec 24 ERR_EXACT

def authSpec : AccountSpec (Fin 2) where
  signer := true

def baseCfgHandler : VerifiedHandler (Fin 2) 8 UInt64 UInt64 where
  target := 0
  specs := [(0, cfgSpec), (1, authSpec)]
  distinct := []
  read := Query.arg 0
  compute := fun v _ => Scalar.pure v
  fields := fun _ slot v => Writes.put 8 v (Writes.put 16 slot Writes.nil)
  event := fun v slot _ => ⟨1, v, slot, 0, 0⟩

/-- Item `#20` handler: rejects both undersize and oversize accounts in slot 0 with exact `701`. -/
def exactCfgHandler : VerifiedHandler (Fin 2) 8 UInt64 UInt64 :=
  withExactSizes [(0, 24, ERR_EXACT)] baseCfgHandler

def exactCfgEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [requireExactSizes, requireExactSize]
    (exactCfgHandler.entry noClock Err.invalidAccountData input)

theorem exactCfgEntry_eq :
    exactCfgEntry = exactCfgHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem exactCfgHandler_bounded : exactCfgHandler.toUpdate.Bounded :=
  withExactSizes_bounded [(0, 24, ERR_EXACT)] baseCfgHandler
    (fun p hp => by
      simp only [baseCfgHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun _ _ _ _ _ => trivial)

theorem exactCfgHandler_safe : exactCfgHandler.toUpdate.Safe := by
  refine withExactSizes_safe [(0, 24, ERR_EXACT)] baseCfgHandler ?_
  refine baseCfgHandler.safe (specT := cfgSpec) (by simp [baseCfgHandler]) rfl rfl ?_
  intro _ _ _ _ _ _ _ _ _ f hf
  simp only [baseCfgHandler, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  all_goals dsimp only
  all_goals decide

theorem exactCfgHandler_eval_ok_iff (x : Query.Inputs (Fin 2)) (slot : UInt64) (fs : Contract.Words) :
    exactCfgHandler.toUpdate.eval x slot = .ok fs ↔
      UInt64.ofNat (x.acct 0).data.size = 24 ∧ baseCfgHandler.toUpdate.eval x slot = .ok fs := by
  rw [exactCfgHandler, withExactSizes_eval_ok_iff]
  simp only [List.mem_singleton, forall_eq]

/-! ### Concrete Non-Vacuous Witnesses for Item `#20` (24B accept, 25B -> 701, 16B -> 701) -/

private def testPid : Pubkey := ⟨1, 2, 3, 4⟩
private def testCfgKey : Pubkey := ⟨10, 0, 0, 0⟩
private def testAuthKey : Pubkey := ⟨20, 0, 0, 0⟩

private def mkCfgBytes (sz : Nat) : ByteArray :=
  patch (ByteArray.mk (Array.replicate sz 0)) 0 (u64ToLeBytes CFG_MAGIC)

private def mkCfgInputs (sz : Nat) : Query.Inputs (Fin 2) where
  pid := testPid
  ix := ByteArray.mk (u64ToLeBytes 42).toArray
  key
    | ⟨0, _⟩ => testCfgKey
    | ⟨1, _⟩ => testAuthKey
  acct
    | ⟨0, _⟩ => { key := testCfgKey, owner := testPid, lamports := 1000, data := mkCfgBytes sz, executable := false }
    | ⟨1, _⟩ => { key := testAuthKey, owner := Pubkey.zero, lamports := 500, data := ByteArray.empty,
                  executable := false }
  writable
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => false
  signer
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true

theorem exact24_accepts :
    exactCfgHandler.toUpdate.eval (mkCfgInputs 24) 7 =
      .ok (Writes.put 8 42 (Writes.put 16 7 Writes.nil)).words :=
  rfl

theorem oversize25_rejects_701 :
    exactCfgHandler.toUpdate.eval (mkCfgInputs 25) 7 = .error ERR_EXACT :=
  rfl

theorem undersize16_rejects_701 :
    exactCfgHandler.toUpdate.eval (mkCfgInputs 16) 7 = .error ERR_EXACT :=
  rfl

theorem exactSpec_rejects_oversize_701 :
    (cfgExactSpec.check (l := 8) 0).eval (mkCfgInputs 25) = .error ERR_EXACT := by
  have hBase : cfgExactSpec.toAccountSpec.Sat (mkCfgInputs 25) 0 :=
    (cfgExactSpec.toAccountSpec.check_eval_ok_iff (l := 8) 0 (mkCfgInputs 25)).mp rfl
  have hSz : ((mkCfgInputs 25).acct 0).data.size = 25 := by
    dsimp only [mkCfgInputs, mkCfgBytes]
    rw [patch_size]
    rfl
  exact ExactAccountSpec.check_rejects_oversize (l := 8) hBase rfl (by
    rw [hSz]
    decide)

/-! ### Section 2: Item `#21` (Sub-word `u8`/`u16`/`u32` Writes + Frame) + `VerifiedHandlerEv` -/

def flagSpec : AccountSpec (Fin 2) where
  writable := true
  owner := .program
  minSize := 24

/-- Item `#21` handler: updates a `u8` flag at byte 4, a `u16` fee at byte 6 (same word 0 as a
    4-byte magic at bytes `0..3`), and a `u32` counter at byte 12 (word 8, alongside a sibling
    `u32` at bytes `8..11`), leaving a `u64` balance at bytes `16..23` untouched. -/
def flagHandler : VerifiedHandlerEv (Fin 2) 8 (UInt64 × UInt64 × UInt64) (UInt8 × UInt16 × UInt32) where
  target := 0
  specs := [(0, flagSpec), (1, authSpec)]
  distinct := []
  read := do
    let w0 ← Query.word 0 0
    let w1 ← Query.word 0 8
    let arg ← Query.arg 0
    return (w0, w1, arg)
  compute := fun v _ =>
    let flag : UInt8 := v.2.2.toUInt8
    let fee : UInt16 := (v.2.2 >>> 8).toUInt16
    let ctr : UInt32 := (v.2.2 >>> 24).toUInt32
    Scalar.pure (flag, fee, ctr)
  fields := fun v _ res =>
    let w0' := patchWordU8 v.1 4 res.1
    putU16 0 6 w0' res.2.1 (putU32 8 4 v.2.1 res.2.2 Writes.nil)
  event := fun _ slot res =>
    some ⟨2, res.1.toUInt64, res.2.1.toUInt64, res.2.2.toUInt64, slot⟩

def flagEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [putU16, putU32, patchWordU8, patchWordU16, patchWordU32]
    (flagHandler.entry noClock Err.invalidAccountData input)

theorem flagEntry_eq :
    flagEntry = flagHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem flagHandler_bounded : flagHandler.toUpdateEv.Bounded :=
  flagHandler.bounded
    (fun p hp => by
      simp only [flagHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : flagSpec.Sat x 0 := hSat (0, flagSpec) (by simp [flagHandler])
      refine ⟨h0.fits (by decide) (by decide), fun _ _ => ?_⟩
      refine ⟨h0.fits (by decide) (by decide), fun _ _ => ?_⟩
      exact ⟨trivial, fun _ _ => trivial⟩)

theorem flagHandler_safe : flagHandler.toUpdateEv.Safe :=
  flagHandler.safe (specT := flagSpec) (by simp [flagHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [flagHandler, putU16, putU32, Writes.put, Writes.nil, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      all_goals dsimp only
      all_goals decide)

/-- 1-line `VerifiedHandlerEv.nonTarget_unchanged` frame for `flagHandler` (`00:18Z` nit)! -/
theorem flagHandler_nonTarget_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (x : Query.Inputs (Fin 2)) (slot : UInt64)
    (step : (flagHandler.model x slot).Outcome pda s c ok result)
    (ne : k ≠ x.key 0) (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    result k = c.accts k :=
  flagHandler.nonTarget_unchanged x slot step ne live

/-! ### Concrete Combined `flagHandler.toUpdateEv.eval` Witness (`u8` + `u16` + `u32` + Event) -/

private def flagInitData : ByteArray :=
  patch (patch (patch (ByteArray.mk (Array.replicate 24 0)) 0 (u64ToLeBytes 0x0000000043464731))
    8 (u64ToLeBytes 0x00000000DEADBEEF)) 16 (u64ToLeBytes 0x1122334455667788)

private def flagPackedArg : UInt64 :=
  (0x05 : UInt64) ||| ((0x1234 : UInt64) <<< 8) ||| ((0x00ABCDEF : UInt64) <<< 24)

private def flagInputs : Query.Inputs (Fin 2) where
  pid := testPid
  ix := ByteArray.mk (u64ToLeBytes flagPackedArg).toArray
  key
    | ⟨0, _⟩ => testCfgKey
    | ⟨1, _⟩ => testAuthKey
  acct
    | ⟨0, _⟩ => { key := testCfgKey, owner := testPid, lamports := 1000, data := flagInitData,
                  executable := false }
    | ⟨1, _⟩ => { key := testAuthKey, owner := Pubkey.zero, lamports := 500, data := ByteArray.empty,
                  executable := false }
  writable
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => false
  signer
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true

/-- Concrete end-to-end `flagHandler.toUpdateEv.eval` witness verifying combined `u8` (`0x05` at byte 4),
    `u16` (`0x1234` at bytes `6..7`), and `u32` (`0x00ABCDEF` at bytes `12..15`) word patches, preserved
    intra-word magic/sibling fields, untouched tail `u64`, AND emitted `DeclEvent`. -/
theorem flagHandler_eval_concrete :
    let expectedWords : Contract.Words :=
      [(0, 0x1234000543464731), (8, 0x00ABCDEFDEADBEEF)]
    let expectedEv : DeclEvent :=
      DeclEvent.of 2 0x05 0x1234 0x00ABCDEF 19
    flagHandler.toUpdateEv.eval flagInputs 19 = .ok (expectedWords, expectedEv) ∧
    let out := (((Contract.words testCfgKey expectedWords).apply
      (fun k => if k = testCfgKey then flagInputs.acct 0 else flagInputs.acct 1)) testCfgKey).data
    byteArrayReadU32 out 0 = 0x43464731 ∧
    byteArrayRead out 4 = 0x05 ∧
    byteArrayReadU16 out 6 = 0x1234 ∧
    byteArrayReadU32 out 8 = 0xDEADBEEF ∧
    byteArrayReadU32 out 12 = 0x00ABCDEF ∧
    byteArrayReadU64 out 16 = 0x1122334455667788 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Generic 1-Line Sub-Word Readback & Frame Proofs (Zero Manual Bit-Masking!) -/

theorem flag_putU8_self_and_frame (a : ByteArray) (hSz : 24 ≤ a.size) (flag : UInt8) :
    let a' := patch a 0 (u64ToLeBytes (patchWordU8 (byteArrayReadU64 a 0) 4 flag))
    byteArrayRead a' 4 = flag ∧
    byteArrayReadU32 a' 0 = byteArrayReadU32 a 0 ∧
    byteArrayReadU64 a' 16 = byteArrayReadU64 a 16 :=
  ⟨putU8_read_self a 0 4 flag (by omega) (by decide),
   putU8_preserves_other_u32 a 0 4 0 flag (by omega) (by decide) (by decide),
   putU8_preserves_other_u64 a 0 4 16 flag (by omega) (by decide) (by decide)⟩

theorem fee_putU16_self_and_frame (a : ByteArray) (hSz : 24 ≤ a.size) (fee : UInt16) :
    let a' := patch a 0 (u64ToLeBytes (patchWordU16 (byteArrayReadU64 a 0) 6 fee))
    byteArrayReadU16 a' 6 = fee ∧
    byteArrayReadU32 a' 0 = byteArrayReadU32 a 0 ∧
    byteArrayRead a' 4 = byteArrayRead a 4 :=
  ⟨putU16_read_self a 0 6 fee (by omega) (by decide),
   putU16_preserves_other_u32 a 0 6 0 fee (by omega) (by decide) (by decide),
   putU16_read_other_byte a 0 6 fee (by omega) (by decide) (by decide)⟩

theorem ctr_putU32_self_and_frame (a : ByteArray) (hSz : 24 ≤ a.size) (ctr : UInt32) :
    let a' := patch a 8 (u64ToLeBytes (patchWordU32 (byteArrayReadU64 a 8) 4 ctr))
    byteArrayReadU32 a' 12 = ctr ∧
    byteArrayReadU32 a' 8 = byteArrayReadU32 a 8 ∧
    byteArrayReadU64 a' 16 = byteArrayReadU64 a 16 :=
  ⟨putU32_read_self a 8 4 ctr (by omega) (by decide),
   putU32_preserves_other_u32 a 8 4 8 ctr (by omega) (by decide) (by decide),
   putU32_preserves_other_u64 a 8 4 16 ctr (by omega) (by decide) (by decide)⟩

theorem apply_subword_contract_roundtrip (db : AccountDb) (k : Pubkey)
    (hSz : 24 ≤ (db k).data.size) (flag : UInt8) (fee : UInt16) (ctr : UInt32) :
    byteArrayRead
      (((Contract.words k (putU8 0 4 (byteArrayReadU64 (db k).data 0) flag Writes.nil).words).apply db k).data) 4 =
      flag ∧
    byteArrayReadU16
      (((Contract.words k (putU16 0 6 (byteArrayReadU64 (db k).data 0) fee Writes.nil).words).apply db k).data) 6 =
      fee ∧
    byteArrayReadU32
      (((Contract.words k (putU32 8 4 (byteArrayReadU64 (db k).data 8) ctr Writes.nil).words).apply db k).data) 12 =
      ctr := by
  have hFit0 : (0 : UInt64).toNat + 8 ≤ (db k).data.size := by
    change 0 + 8 ≤ (db k).data.size
    omega
  have hFit8 : (8 : UInt64).toNat + 8 ≤ (db k).data.size := by
    change 8 + 8 ≤ (db k).data.size
    omega
  refine ⟨?_, ?_, ?_⟩
  · simpa using apply_putU8_byte db k 0 4 flag hFit0 (by decide) 4
  · exact apply_putU16_read_self db k 0 6 fee hFit0 (by decide)
  · exact apply_putU32_read_self db k 8 4 ctr hFit8 (by decide)

/-! ### Live Strict Compiler Certification Gate + Hygiene & Axiom Audit -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``exactCfgEntry, ``flagEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      Lean.logInfo m!"[CERTIFIED STRICT] {nm}: insns={res.insnCount} stack={res.stackBytes}B heap={res.heapBytes}B"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSubWordAndSizeTest."

end LeanSVM.Verify.DslSubWordAndSizeTest
