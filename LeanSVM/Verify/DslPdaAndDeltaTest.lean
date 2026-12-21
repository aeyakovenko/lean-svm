import LeanSVM.Verify.DslPdaAndDelta
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslPdaAndDeltaTest

Non-vacuous positive + negative witnesses and strict 0-heap certification for the
Issue #128 23:48Z addendum (`LeanSVM.Verify.DslPdaAndDelta`):
1. **Item #19 (`requirePdaEq`)**: real FIPS 180-4 SHA-256 PDA derivation accept witness +
   1-byte spoofed-key reject witness + `requirePdaEq_ok_frame` account-memory preservation +
   `compileEntrypointCertifiedStrict` (`heap=0B`, `lowerValid=true`).
2. **Item #11 refinement (`optAccountWhen` / `optAccountWhenCheck`)**: `flag = false` skips
   empty cursor, `flag = true` with `count = 1` validates signer, `flag = true` with `count = 0`
   rejects with `Err.notEnoughAccountKeys`.
3. **Item #12 refinement (`cpiReadBeforeAfter` / `balanceDeltaAcrossCpi`)**: real 170B
   `ImmutableOwner` Token-2022 ATA `token2022CpiHandler` (`20 -> 30`, measured `delta = 10`)
   via `balanceDeltaAcrossCpi_eq_token2022_transferChecked` + underflow rejection witness.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaAndDeltaTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Token2022Cpi LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslPdaAndDelta

/-! ### 1. Item #19 Witnesses: Real SHA-256 PDA Accept, Spoof Reject, and 0-Heap Strict Cert -/

private def testTag : UInt32 := 0x52455741
private def testBump : UInt8 := 253
private def testSeedKey : Pubkey := ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩
private def testProgKey : Pubkey := ⟨0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩

private def testSeedPtr : Ptr := 0x400001000
private def testProgPtr : Ptr := 0x400002000
private def testPdaView : AccountView := 0x400003000

private def testPdaSpec : PdaSpec :=
  { tag := testTag, seed := testSeedPtr, bump := testBump, progId := testProgPtr }

private def writeBytesMem (m : UInt64 → UInt8) (base : UInt64) : List UInt8 → (UInt64 → UInt8)
  | [] => m
  | b :: bs => writeBytesMem (fun a => if a == base then b else m a) (base + 1) bs

private def derivedPdaBytes : List UInt8 :=
  expectedPdaBytes testTag testSeedKey testProgKey testBump

private def spoofedPdaBytes : List UInt8 :=
  match derivedPdaBytes with
  | b :: bs => (b ^^^ 1) :: bs
  | [] => []

private def mkPdaState (pdaKeyBytes : List UInt8) : SvmState :=
  let m0 : UInt64 → UInt8 := fun _ => 0
  let m1 := writeBytesMem m0 testSeedPtr (pubkeyToBytes testSeedKey)
  let m2 := writeBytesMem m1 testProgPtr (pubkeyToBytes testProgKey)
  let m3 := writeBytesMem m2 (AccountView.keyPtr testPdaView) pdaKeyBytes
  { SvmState.empty with mem := m3, stackSp := STACK_MEM_HI }

private def goodPdaState : SvmState := mkPdaState derivedPdaBytes
private def badPdaState : SvmState := mkPdaState spoofedPdaBytes

private theorem pda_preconds (bs : List UInt8) :
    (STACK_MEM_LO.toNat + 160 ≤ (mkPdaState bs).stackSp.toNat ∧
      (mkPdaState bs).stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
    (mkPdaState bs).stackSp.toNat % 8 = 0 ∧
    ((mkPdaState bs).stackSp.toNat ≤ testPdaSpec.seed.toNat ∧ testPdaSpec.seed.toNat + 32 ≤ 2 ^ 64) ∧
    ((mkPdaState bs).stackSp.toNat ≤ testPdaSpec.progId.toNat ∧ testPdaSpec.progId.toNat + 32 ≤ 2 ^ 64) ∧
    ((mkPdaState bs).stackSp.toNat ≤ (AccountView.keyPtr testPdaView).toNat ∧
      (AccountView.keyPtr testPdaView).toNat + 32 ≤ 2 ^ 64) := by
  simp only [mkPdaState]
  exact ⟨⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Positive `#19` witness: `requirePdaEq` accepts the exact FIPS 180-4 SHA-256 PDA key, and
    `requirePdaEq_ok_frame` proves all account memory above `stackSp` is preserved. -/
theorem pdaCheck_accepts_derived_key :
    ∃ s', requirePdaEq testPdaSpec testPdaView Err.invalidSeeds goodPdaState = .ok () s' ∧
      s'.slot = goodPdaState.slot ∧
      s'.cpiTrace = goodPdaState.cpiTrace ∧
      ∀ x : Ptr, goodPdaState.stackSp.toNat ≤ x.toNat → s'.mem x = goodPdaState.mem x := by
  have ⟨hRoom, hAlign, hSeed, hProg, hPda⟩ := pda_preconds derivedPdaBytes
  have hMatch : pubkeyToBytes (accKey goodPdaState testPdaView) =
      expectedPdaBytes testPdaSpec.tag (readPubkey goodPdaState testPdaSpec.seed)
        (readPubkey goodPdaState testPdaSpec.progId) testPdaSpec.bump := by
    decide +kernel
  obtain ⟨s', hOk⟩ :=
    (requirePdaEq_ok_iff testPdaSpec testPdaView Err.invalidSeeds hRoom hAlign hSeed hProg hPda).mpr hMatch
  obtain ⟨_, hSlot, hTrace, _, hFrame⟩ :=
    requirePdaEq_ok_frame testPdaSpec testPdaView Err.invalidSeeds hRoom hAlign hSeed hProg hPda hOk
  exact ⟨s', hOk, hSlot, hTrace, hFrame⟩

/-- Negative `#19` witness: flipping 1 bit of the PDA key causes `requirePdaEq` to reject! -/
theorem pdaCheck_rejects_spoofed_key :
    ∀ s', requirePdaEq testPdaSpec testPdaView Err.invalidSeeds badPdaState ≠ .ok () s' := by
  intro s' hOk
  have ⟨hRoom, hAlign, hSeed, hProg, hPda⟩ := pda_preconds spoofedPdaBytes
  have hEq := (requirePdaEq_ok_iff testPdaSpec testPdaView Err.invalidSeeds
    hRoom hAlign hSeed hProg hPda).mp ⟨s', hOk⟩
  have hNe : pubkeyToBytes (accKey badPdaState testPdaView) ≠
      expectedPdaBytes testPdaSpec.tag (readPubkey badPdaState testPdaSpec.seed)
        (readPubkey badPdaState testPdaSpec.progId) testPdaSpec.bump := by
    decide +kernel
  exact hNe hEq

/-- Concrete 0-heap Solana entrypoint using `requirePdaEq` (compiles under strict cert!). -/
def pdaCheckEntry (input : Ptr) : SolanaM UInt64 := do
  let n ← loadU64 input 0
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  let a0 := input + 8
  let a1 ← AccountView.nextCursor a0
  let p ← AccountView.nextCursor a1
  let ixLen ← loadU64 p 0
  SolanaM.require (ixLen >= 1) Err.invalidInstructionData
  let bump ← loadU8 (p + 8) 0
  let progId := p + 8 + ixLen
  requirePdaEq { tag := 0x52455741, seed := AccountView.keyPtr a0, bump := bump, progId := progId } a1
  pure 0

/-! ### 2. Item #11 Refinement Witnesses: `optAccountWhen` & `optAccountWhenCheck` -/

private def emptyCursor : TrailCursor := { start := 0x400004000, count := 0 }
private def oneCursor : TrailCursor := { start := 0x400004000, count := 1 }

private def signerCursorState : SvmState :=
  (SvmState.empty.writeU8 oneCursor.start ABI.nonDupMarker).writeU8 (oneCursor.start + 1) 1

private def dupCursorState : SvmState :=
  (SvmState.empty.writeU8 oneCursor.start 0).writeU8 (oneCursor.start + 1) 1

/-- When `flag = false`, `optAccountWhenCheck` skips the trail cursor even when `count = 0`. -/
theorem optAccountWhen_false_skips_empty_cursor :
    optAccountWhenCheck false emptyCursor requireSigner Err.notEnoughAccountKeys
      Err.invalidAccountData SvmState.empty = .ok none SvmState.empty :=
  (optAccountWhenCheck_ok_iff false emptyCursor requireSigner Err.notEnoughAccountKeys
    Err.invalidAccountData none SvmState.empty SvmState.empty).mpr (Or.inl ⟨rfl, rfl, rfl⟩)

/-- When `flag = true`, `count = 1`, and `tc.start` carries `ABI.nonDupMarker` (`0xFF`),
    `optAccountWhenCheck` validates `requireSigner` and returns `some oneCursor.start`. -/
theorem optAccountWhenCheck_true_validates_signer :
    optAccountWhenCheck true oneCursor requireSigner Err.notEnoughAccountKeys
      Err.invalidAccountData signerCursorState = .ok (some oneCursor.start) signerCursorState := by
  refine (optAccountWhenCheck_ok_iff true oneCursor requireSigner Err.notEnoughAccountKeys
    Err.invalidAccountData (some oneCursor.start) signerCursorState signerCursorState).mpr
    (Or.inr ⟨rfl, by decide, by decide, rfl, ?_⟩)
  exact (requireSigner_ok_iff oneCursor.start Err.missingRequiredSignature
    signerCursorState signerCursorState).mpr ⟨by decide, rfl⟩

/-- Negative `#11` witness: when `flag = true` and `count = 0`, `optAccountWhen` rejects! -/
theorem optAccountWhen_true_empty_rejects :
    ∀ res s', optAccountWhen true emptyCursor Err.notEnoughAccountKeys
      Err.invalidAccountData SvmState.empty ≠ .ok res s' := by
  intro res s' hOk
  obtain ⟨_, hCases⟩ := (optAccountWhen_ok_iff true emptyCursor Err.notEnoughAccountKeys
    Err.invalidAccountData res SvmState.empty s').mp hOk
  rcases hCases with ⟨hF, _⟩ | ⟨_, hPos, _, _⟩
  · exact Bool.noConfusion hF
  · exact absurd hPos (by decide)

/-- Negative `#11` dup witness: when `flag = true` and `tc.start` is a duplicate account
    (`dupByte = 0 != 0xFF`), `optAccountWhen` rejects! -/
theorem optAccountWhen_true_dup_rejects :
    ∀ res s', optAccountWhen true oneCursor Err.notEnoughAccountKeys
      Err.invalidAccountData dupCursorState ≠ .ok res s' := by
  intro res s' hOk
  obtain ⟨_, hCases⟩ := (optAccountWhen_ok_iff true oneCursor Err.notEnoughAccountKeys
    Err.invalidAccountData res dupCursorState s').mp hOk
  rcases hCases with ⟨hF, _⟩ | ⟨_, _, hDup, _⟩
  · exact Bool.noConfusion hF
  · exact absurd hDup (by decide)

/-! ### 3. Item #12 Refinement Witnesses: `balanceDeltaAcrossCpi` Over Real 170B Token-2022 ATA -/

private def ata170Src : CpiAccountInfo := { Token2022Cpi.fixtureInfo 0 with dataLen := 170 }
private def ata170Mint : CpiAccountInfo := Token2022Cpi.fixtureInfo 1 82
private def ata170Dst : CpiAccountInfo := { Token2022Cpi.fixtureInfo 2 with dataLen := 170 }
private def ata170Auth : CpiAccountInfo := Token2022Cpi.fixtureInfo 3

private abbrev cpiMintView : AccountView := ACC_MEM_LO + 4096
private abbrev cpiTok22View : AccountView := ACC_MEM_LO + 4096 * 4

private def ata170Mem : UInt64 → UInt8 :=
  let m := Token2022Cpi.ata170Mem (Token2022Cpi.fixtureMem false) 0
  let m := Token2022Cpi.ata170Mem m 2
  let mintData := AccountView.dataPtr cpiMintView
  let m := memWriteU8 m cpiMintView ABI.nonDupMarker
  let m := memWriteU64 m (cpiMintView + ABI.accDataLenOffset) 82
  let m := memWriteU32 m (mintData + 46) 0
  let m := memWriteU8 m (mintData + 170) 1
  let m := memWriteU8 m cpiTok22View ABI.nonDupMarker
  Token2022Cpi.writeKey m (AccountView.keyPtr cpiTok22View) splToken2022ProgId

private def ata170Inv : CpiInvocation :=
  { Token2022Cpi.fixtureInv false 82 with
    infos := [ata170Src, ata170Mint, ata170Dst, ata170Auth] }

private def vaultView170 : AccountView := ata170Dst.dataPtr - 88

private def t22TransferCpi : SolanaM Unit := fun s =>
  let res := token2022CpiHandler s.mem ata170Inv
  if res.1 == 0 then .ok () { s with mem := res.2 } else .err res.1 s

private def ata170PreState : SvmState := { SvmState.empty with mem := ata170Mem }
private def ata170PostState : SvmState :=
  { SvmState.empty with mem := (token2022CpiHandler ata170Mem ata170Inv).2 }

/-- Positive `#12` refinement witness: `balanceDeltaAcrossCpi` measures `delta = 10` on a real
    170B `ImmutableOwner` Token-2022 ATA `TransferChecked` (`20 -> 30`), proved directly via
    `balanceDeltaAcrossCpi_ok_iff` and `balanceDeltaAcrossCpi_eq_token2022_transferChecked`! -/
theorem balanceDeltaAcrossCpi_ata170_exact_10 :
    balanceDeltaAcrossCpi vaultView170 t22TransferCpi Err.insufficientFunds ata170PreState =
      .ok 10 ata170PostState ∧
    (10 : UInt64) = memReadU64 ata170PreState.mem (ata170Inv.dataPtr + 1) := by
  have hDstPtr : ata170Dst.dataPtr = AccountView.dataPtr vaultView170 := by decide
  have hRc : (token2022CpiHandler ata170Mem ata170Inv).1 = 0 := by decide +kernel
  have hCpi : t22TransferCpi ata170PreState = .ok () ata170PostState := by
    simp [t22TransferCpi, ata170PreState, ata170PostState, hRc]
  have hPre : ata170PreState.readU64 (AccountView.dataPtr vaultView170 + 64) = 20 := by decide +kernel
  have hPost : ata170PostState.readU64 (AccountView.dataPtr vaultView170 + 64) = 30 := by decide +kernel
  have hRun : balanceDeltaAcrossCpi vaultView170 t22TransferCpi Err.insufficientFunds ata170PreState =
      .ok 10 ata170PostState :=
    (balanceDeltaAcrossCpi_ok_iff vaultView170 t22TransferCpi Err.insufficientFunds
      10 ata170PreState ata170PostState).mpr ⟨hCpi,
        by
          rw [hPre, hPost]
          decide,
        by
          rw [hPre, hPost]
          rfl,
        by
          rw [hPre, hPost]
          decide⟩
  have hTokOk : token2022CpiHandler ata170PreState.mem ata170Inv = (0, ata170PostState.mem) :=
    Prod.ext hRc rfl
  have h22 : isToken2022Inv ata170PreState.mem ata170Inv :=
    (isToken2022InvB_iff _ _).mp (by decide +kernel)
  have hOp : ata170PreState.mem ata170Inv.dataPtr = 12 := by decide +kernel
  have hDist : memEq32 ata170PreState.mem ata170Src.keyPtr ata170Dst.keyPtr = false := by decide +kernel
  have hFee : Token2022Cpi.transferFee ata170PreState.mem ata170Inv ata170Mint
      (memReadU64 ata170PreState.mem (ata170Inv.dataPtr + 1)) = 0 := by decide +kernel
  exact ⟨hRun, balanceDeltaAcrossCpi_eq_token2022_transferChecked vaultView170 t22TransferCpi
    Err.insufficientFunds 10 hDstPtr h22 hOp rfl hDist hFee hTokOk hRun⟩

/-- Negative `#12` refinement witness: if a CPI decreases the vault balance (`20 -> 15`),
    `balanceDeltaAcrossCpi` rejects with underflow error! -/
theorem balanceDeltaAcrossCpi_underflow_rejects :
    let drainCpi : SolanaM Unit := fun s =>
      .ok () (s.writeU64 (AccountView.dataPtr vaultView170 + 64) 15)
    ∀ delta post,
      balanceDeltaAcrossCpi vaultView170 drainCpi Err.insufficientFunds ata170PreState ≠
        .ok delta post := by
  intro drainCpi delta post hOk
  obtain ⟨hCpi, hLe, _, _⟩ :=
    (balanceDeltaAcrossCpi_ok_iff vaultView170 drainCpi Err.insufficientFunds
      delta ata170PreState post).mp hOk
  cases hCpi
  have hPre : ata170PreState.readU64 (AccountView.dataPtr vaultView170 + 64) = 20 := by decide +kernel
  rw [hPre, SvmState.readU64_writeU64_same] at hLe
  exact absurd hLe (by decide)

/-! ### 4. Strict 0-Heap Certification & Hygiene/Axiom Audit -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``pdaCheckEntry with
  | .ok res =>
    if !res.lowerValid then
      throwError "compileEntrypointCertifiedStrict lowerValid=false for pdaCheckEntry"
    if res.heapBytes != 0 then
      throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for pdaCheckEntry"
    IO.println s!"[STRICT-CERT OK] pdaCheckEntry: heap={res.heapBytes}B lowerValid={res.lowerValid}"
  | .error err =>
    throwError "compileEntrypointCertifiedStrict failed for pdaCheckEntry: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaAndDelta."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaAndDeltaTest."

end LeanSVM.Verify.DslPdaAndDeltaTest
