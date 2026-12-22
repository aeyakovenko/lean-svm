import LeanSVM.Verify.DslPdaExt
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslPdaExtTest

Non-vacuous `decide +kernel` + `serializeTx` witnesses and strict 0-heap ELF certification (`#137`):
1. Real off-curve PDA with 8B `u64Ix` seed (`[tag, mkt, epoch_u64, const_bump]`): `ok_iff`, `ok_frame`,
   spoof `err_iff`, and runtime out-of-bounds `oob_rejects` (short ix rejects at unchanged state `s0`).
2. Real off-curve PDA with `.u64Const` seed + dynamic `.ix` bump (`[tag, mkt, u64Const, ix_bump]`).
3. Real off-curve PDA with TWO 8B `u64` seeds (`u64Ix` + `u64Field`) and dynamic `.field` bump
   (`[tag, mkt, cooldown_u64, delay_u64, field_bump]`), matching Insurance pool derivation.
4. End-to-end `verify_close_silent_withPda` (`VerifiedCloseHandlerSilent`) on `serializeTx`.
5. End-to-end `create_withPda_rejects_mismatch` AND positive `backward_ok_create_withPda`
   (`VerifiedCreateHandler`) on `serializeTx`.
6. End-to-end `verify_cpiEffect_none_withPda` (`VerifiedCpiEffectHandler`) on `serializeTx`.
7. Live `compileEntrypointCertifiedStrict` certification of `pdaExtEntry` (`heapBytes = 0`, `lowerValid = true`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExtTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslCloseSilent LeanSVM.Verify.DslLifecycle LeanSVM.Verify.DslCpiEffect

/-! ### 1. Concrete Real Off-Curve PDAs with 8-Byte `u64` Seeds -/

private def poolTag : UInt32 := 0x494e4350
private def insTag : UInt32 := 0x494e5350
private def progId : Pubkey :=
  ⟨0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩
private def mktKey : Pubkey :=
  ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩
private def destKey : Pubkey :=
  ⟨0x090a0b0c0d0e0f10, 0x191a1b1c1d1e1f20, 0x292a2b2c2d2e2f30, 0x393a3b3c3d3e3f40⟩

private def epochVal : UInt64 := 42
private def cooldownVal : UInt64 := 86400
private def delayVal : UInt64 := 3600

private def epochBump : UInt8 := 254
private def insBump : UInt8 := 254

/-- Instruction payload: `[op=1] ++ u64Le(epochVal=42) ++ u64Le(cooldownVal=86400) ++ [epochBump]`. -/
private def demoIx : ByteArray :=
  ByteArray.mk (#[1] ++ (u64ToLeBytes epochVal).toArray ++ (u64ToLeBytes cooldownVal).toArray ++ #[epochBump])

private def epochSeedBytes : List ByteArray :=
  [ByteArray.mk (u32ToLeBytes poolTag).toArray,
   ByteArray.mk (pubkeyToBytes mktKey).toArray,
   ByteArray.mk (u64ToLeBytes epochVal).toArray,
   ByteArray.mk #[epochBump]]

private def epochPdaKey : Pubkey :=
  createProgramAddress
    (u32ToLeBytes poolTag ++ pubkeyToBytes mktKey ++ u64ToLeBytes epochVal ++ [epochBump]) progId

private def epochSpoofKey : Pubkey :=
  ⟨epochPdaKey.w0 ^^^ 1, epochPdaKey.w1, epochPdaKey.w2, epochPdaKey.w3⟩

private def insSeedBytes : List ByteArray :=
  [ByteArray.mk (u32ToLeBytes insTag).toArray,
   ByteArray.mk (pubkeyToBytes mktKey).toArray,
   ByteArray.mk (u64ToLeBytes cooldownVal).toArray,
   ByteArray.mk (u64ToLeBytes delayVal).toArray,
   ByteArray.mk #[insBump]]

private def insPdaKey : Pubkey :=
  createProgramAddress
    (u32ToLeBytes insTag ++ pubkeyToBytes mktKey ++ u64ToLeBytes cooldownVal ++
      u64ToLeBytes delayVal ++ [insBump]) progId

/-- Kernel-decided proof that `[tag, mkt, epoch_u64, bump]` derives a real off-curve PDA. -/
theorem epochPdaKey_is_real_offcurve_pda :
    pdaMatchesBytes epochSeedBytes progId epochPdaKey = true ∧
    Ed25519.isOffCurveBytes (pubkeyToBytes epochPdaKey) = true := by
  decide +kernel

/-- Kernel-decided proof that 1-bit spoof of `epochPdaKey` fails `pdaMatchesBytes`. -/
theorem epochSpoofKey_fails_pda :
    pdaMatchesBytes epochSeedBytes progId epochSpoofKey = false := by
  decide +kernel

/-- Kernel-decided proof that `[tag, mkt, cooldown_u64, delay_u64, bump]` derives a real off-curve PDA. -/
theorem insPdaKey_is_real_offcurve_pda :
    pdaMatchesBytes insSeedBytes progId insPdaKey = true ∧
    Ed25519.isOffCurveBytes (pubkeyToBytes insPdaKey) = true := by
  decide +kernel

/-- Account data for slot `0` (`mkt`): `u64Le(delayVal)` at offset 0, `insBump` at offset 8, padded to 16B. -/
private def mktData : ByteArray :=
  ByteArray.mk ((u64ToLeBytes delayVal).toArray ++ #[insBump, 0, 0, 0, 0, 0, 0, 0])

/-- Declarative `VerifiedPdaCheckExt` for Incentives/Governance: `[tag, key 0, u64Ix 1, const bump]`. -/
def epochPdaCheck : VerifiedPdaCheckExt (Fin 3) where
  spec :=
    { tag   := poolTag
      seed1 := .key (.account 0)
      seed2 := .u64Ix 1
      seed3 := .none
      bump  := .const epochBump
      prog  := .program }
  expected := .account 1
  err      := Err.invalidSeeds

/-- Declarative `VerifiedPdaCheckExt` for Insurance pool:
    `[tag, key 0, u64Ix 9 (cooldown), u64Field 0 0 (delay), field 0 8 (bump)]`. -/
@[inline] def insPdaCheck : VerifiedPdaCheckExt (Fin 3) where
  spec :=
    { tag   := insTag
      seed1 := .key (.account 0)
      seed2 := .u64Ix 9
      seed3 := .u64Field 0 0
      bump  := .field 0 8
      prog  := .program }
  expected := .account 1
  err      := Err.invalidSeeds

private def mkDemoChain (pdaKey : Pubkey) (pdaDataLen : Nat := 16) (pdaLam : UInt64 := 1000) : Chain where
  accts := fun k =>
    if k = mktKey then some ⟨mktKey, progId, 1000, mktData, false⟩
    else if k = pdaKey then
      some ⟨pdaKey, progId, pdaLam, ByteArray.mk (Array.replicate pdaDataLen 0), false⟩
    else if k = destKey then some ⟨destKey, progId, 500, ByteArray.mk (Array.replicate 16 0), false⟩
    else none
  keysConsistent := fun k a h => by
    split at h
    · rename_i h1
      cases h
      exact h1.symm
    · split at h
      · rename_i h2
        cases h
        exact h2.symm
      · split at h
        · rename_i h3
          cases h
          exact h3.symm
        · cases h

private def mkDemoMetas (pdaKey : Pubkey) : List TxAccMeta :=
  [⟨mktKey, false⟩, ⟨pdaKey, true⟩, ⟨destKey, true⟩]

private theorem keys_ne_epoch : mktKey ≠ epochPdaKey ∧ mktKey ≠ destKey ∧ epochPdaKey ≠ destKey := by
  decide +kernel

private theorem keys_ne_spoof : mktKey ≠ epochSpoofKey ∧ mktKey ≠ destKey ∧ epochSpoofKey ≠ destKey := by
  decide +kernel

private theorem keys_ne_ins : mktKey ≠ insPdaKey ∧ mktKey ≠ destKey ∧ insPdaKey ≠ destKey := by
  decide +kernel

private def mkDemoBundle (pdaKey : Pubkey) (hNe : mktKey ≠ pdaKey ∧ mktKey ≠ destKey ∧ pdaKey ≠ destKey)
    (pdaDataLen : Nat := 16) (pdaLam : UInt64 := 1000) (hLen : pdaDataLen ≤ MAX_PERMITTED_DATA_LENGTH) :
    TxSlotBundle (mkDemoChain pdaKey pdaDataLen pdaLam) (mkDemoMetas pdaKey) [] demoIx progId 3 :=
  TxBuilderAuto.mkBundle
    (c := mkDemoChain pdaKey pdaDataLen pdaLam) (metas := mkDemoMetas pdaKey)
    (signers := []) (ix := demoIx) (pid := progId)
    (by simp [mkDemoMetas, hNe.1, hNe.2.1, hNe.2.2])
    (by simp [mkDemoMetas, MAX_TX_ACCOUNTS])
    (by decide)
    (fun m hm => by
      simp only [mkDemoMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · simp [Chain.acctOrEmpty, mkDemoChain, mktData, ByteArray.size, MAX_PERMITTED_DATA_LENGTH, u64ToLeBytes]
      · simp [Chain.acctOrEmpty, mkDemoChain, Ne.symm hNe.1, ByteArray.size, Array.size_replicate, hLen]
      · simp [Chain.acctOrEmpty, mkDemoChain, Ne.symm hNe.2.1, Ne.symm hNe.2.2,
          ByteArray.size, MAX_PERMITTED_DATA_LENGTH])

private def demoIdx : Fin 3 → Fin 3 := id

private theorem demoNonDup (pdaKey : Pubkey) (hNe : mktKey ≠ pdaKey ∧ mktKey ≠ destKey ∧ pdaKey ≠ destKey)
    (pdaDataLen : Nat := 16) (pdaLam : UInt64 := 1000) (hLen : pdaDataLen ≤ MAX_PERMITTED_DATA_LENGTH) :
    ∀ i : Fin 3, (mkDemoBundle pdaKey hNe pdaDataLen pdaLam hLen).nonDup (demoIdx i) = true := fun i => by
  simp [mkDemoBundle, TxBuilderAuto.mkBundle, AgaveConstructiveStep.ofBounds, demoIdx]

private theorem demoIx_read_epoch : byteArrayReadU64 demoIx 1 = epochVal := by decide +kernel
private theorem demoIx_read_cooldown : byteArrayReadU64 demoIx 9 = cooldownVal := by decide +kernel
private theorem mktData_read_delay : byteArrayReadU64 mktData 0 = delayVal := by decide +kernel
private theorem mktData_read_bump : byteArrayRead mktData 8 = insBump := by decide +kernel

private theorem epochPdaCheck_bnd (pdaKey : Pubkey) (pdaDataLen : Nat) (pdaLam : UInt64) :
    epochPdaCheck.bounded
      (Query.inputs (mkDemoChain pdaKey pdaDataLen pdaLam) (mkDemoMetas pdaKey) [] demoIx progId demoIdx) := by
  refine ⟨⟨trivial, trivial, ?_, trivial, trivial⟩, trivial⟩
  change (1 : UInt64).toNat + 8 ≤ (UInt64.ofNat demoIx.size).toNat
  decide

private theorem insPdaCheck_bnd :
    insPdaCheck.bounded
      (Query.inputs (mkDemoChain insPdaKey) (mkDemoMetas insPdaKey) [] demoIx progId demoIdx) := by
  refine ⟨⟨trivial, trivial, ?_, ?_, ?_⟩, trivial⟩
  · change (9 : UInt64).toNat + 8 ≤ (UInt64.ofNat demoIx.size).toNat
    decide
  · change AccountRegion.fits (UInt64.ofNat mktData.size).toNat (0 : UInt64).toNat 8
    decide
  · change AccountRegion.fits (UInt64.ofNat mktData.size).toNat (8 : UInt64).toNat 1
    decide

/-- Declarative `VerifiedPdaCheckExt` exercising `.u64Const` + dynamic `.ix` bump (`off = 17`). -/
def constAndIxBumpCheck : VerifiedPdaCheckExt (Fin 3) where
  spec :=
    { tag   := poolTag
      seed1 := .key (.account 0)
      seed2 := .u64Const epochVal
      seed3 := .none
      bump  := .ix 17
      prog  := .program }
  expected := .account 1
  err      := Err.invalidSeeds

private theorem demoIx_read_bump : byteArrayRead demoIx 17 = epochBump := by decide +kernel

private theorem constAndIxBumpCheck_bnd :
    constAndIxBumpCheck.bounded
      (Query.inputs (mkDemoChain epochPdaKey) (mkDemoMetas epochPdaKey) [] demoIx progId demoIdx) := by
  refine ⟨⟨trivial, trivial, trivial, trivial, ?_⟩, trivial⟩
  change (17 : UInt64).toNat + 1 ≤ (UInt64.ofNat demoIx.size).toNat
  decide

/-- End-to-end `serializeTx` ACCEPT witness for `.u64Const` seed + dynamic `.ix` bump. -/
theorem serializeTx_constAndIxBump_accepts :
    let b := mkDemoBundle epochPdaKey keys_ne_epoch 16 1000 (by decide)
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', constAndIxBumpCheck.run (Query.slotCursor b demoIdx) s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ SameMeta s0 s' := by
  let b := mkDemoBundle epochPdaKey keys_ne_epoch 16 1000 (by decide)
  let s0 := { b.sPre with stackSp := STACK_MEM_HI }
  let x := Query.inputs (mkDemoChain epochPdaKey) (mkDemoMetas epochPdaKey) [] demoIx progId demoIdx
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIdx) s0 :=
    Query.decodeSlots b demoIdx (demoNonDup epochPdaKey keys_ne_epoch 16 1000 (by decide))
      (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := constAndIxBumpCheck.ptrsAbove_slotCursor b demoIdx
    (demoNonDup epochPdaKey keys_ne_epoch 16 1000 (by decide)) (Nat.le_refl _) constAndIxBumpCheck_bnd
  have hMatch : constAndIxBumpCheck.matchesPda x = true := by
    change pdaMatchesBytes
      ([ByteArray.mk (u32ToLeBytes poolTag).toArray] ++
       [ByteArray.mk (pubkeyToBytes mktKey).toArray] ++
       [ByteArray.mk (u64ToLeBytes epochVal).toArray] ++ [] ++
       [ByteArray.mk #[byteArrayRead demoIx 17]]) progId epochPdaKey = true
    rw [demoIx_read_bump]
    exact epochPdaKey_is_real_offcurve_pda.1
  obtain ⟨s', hOk⟩ :=
    (constAndIxBumpCheck.ok_iff hDec constAndIxBumpCheck_bnd ⟨by decide, by decide⟩ (by decide) hPtrs).mpr hMatch
  obtain ⟨_, hFrame, hMeta, _⟩ :=
    constAndIxBumpCheck.ok_frame hDec constAndIxBumpCheck_bnd ⟨by decide, by decide⟩ (by decide) hPtrs hOk
  exact ⟨s', hOk, hFrame, hMeta⟩

/-- End-to-end `serializeTx` spoof REJECT witness via `VerifiedPdaCheckExt.err_iff`. -/
theorem serializeTx_epochPda_rejects_spoof :
    let b := mkDemoBundle epochSpoofKey keys_ne_spoof 16 1000 (by decide)
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', epochPdaCheck.run (Query.slotCursor b demoIdx) s0 = .err Err.invalidSeeds s' := by
  let b := mkDemoBundle epochSpoofKey keys_ne_spoof 16 1000 (by decide)
  let s0 := { b.sPre with stackSp := STACK_MEM_HI }
  let x := Query.inputs (mkDemoChain epochSpoofKey) (mkDemoMetas epochSpoofKey) [] demoIx progId demoIdx
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIdx) s0 :=
    Query.decodeSlots b demoIdx (demoNonDup epochSpoofKey keys_ne_spoof 16 1000 (by decide))
      (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hBnd := epochPdaCheck_bnd epochSpoofKey 16 1000
  have hPtrs := epochPdaCheck.ptrsAbove_slotCursor b demoIdx
    (demoNonDup epochSpoofKey keys_ne_spoof 16 1000 (by decide)) (Nat.le_refl _) hBnd
  have hNoMatch : epochPdaCheck.matchesPda x = false := by
    change pdaMatchesBytes
      ([ByteArray.mk (u32ToLeBytes poolTag).toArray] ++
       [ByteArray.mk (pubkeyToBytes mktKey).toArray] ++
       [ByteArray.mk (u64ToLeBytes (byteArrayReadU64 demoIx 1)).toArray] ++ [] ++
       [ByteArray.mk #[epochBump]]) progId epochSpoofKey = false
    rw [demoIx_read_epoch]
    exact epochSpoofKey_fails_pda
  exact (epochPdaCheck.err_iff hDec hBnd ⟨by decide, by decide⟩ (by decide) hPtrs).mpr hNoMatch

/-- Runtime out-of-bounds witness: a short 4-byte instruction rejects immediately at unchanged state `s0`. -/
theorem serializeTx_epochPda_rejects_short_ix :
    let shortIx : ByteArray := ByteArray.mk #[1, 2, 3, 4]
    let b := TxBuilderAuto.mkBundle
      (c := mkDemoChain epochPdaKey) (metas := mkDemoMetas epochPdaKey)
      (signers := []) (ix := shortIx) (pid := progId)
      (by simp [mkDemoMetas, keys_ne_epoch.1, keys_ne_epoch.2.1, keys_ne_epoch.2.2])
      (by simp [mkDemoMetas, MAX_TX_ACCOUNTS]) (by decide)
      (fun m hm => by
        simp only [mkDemoMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · simp [Chain.acctOrEmpty, mkDemoChain, mktData, ByteArray.size, MAX_PERMITTED_DATA_LENGTH, u64ToLeBytes]
        · simp [Chain.acctOrEmpty, mkDemoChain, Ne.symm keys_ne_epoch.1, ByteArray.size, MAX_PERMITTED_DATA_LENGTH]
        · simp [Chain.acctOrEmpty, mkDemoChain, Ne.symm keys_ne_epoch.2.1, Ne.symm keys_ne_epoch.2.2,
            ByteArray.size, MAX_PERMITTED_DATA_LENGTH])
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    epochPdaCheck.run (Query.slotCursor b demoIdx) s0 = .err Err.invalidSeeds s0 := by
  intro shortIx b s0
  let x := Query.inputs (mkDemoChain epochPdaKey) (mkDemoMetas epochPdaKey) [] shortIx progId demoIdx
  have hNd : ∀ i : Fin 3, b.nonDup (demoIdx i) = true := fun i => by
    simp [b, TxBuilderAuto.mkBundle, AgaveConstructiveStep.ofBounds, demoIdx]
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIdx) s0 :=
    Query.decodeSlots b demoIdx hNd (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hOob : ¬ epochPdaCheck.bounded x := fun hB => by
    have h9 : (1 : UInt64).toNat + 8 ≤ (UInt64.ofNat shortIx.size).toNat := hB.1.2.2.1
    exact absurd h9 (by decide)
  exact epochPdaCheck.oob_rejects hDec hOob

/-- End-to-end `serializeTx` ACCEPT witness for 8B `u64Ix` seed (`[tag, mkt, epoch_u64, bump]`). -/
theorem serializeTx_epochPda_accepts :
    let b := mkDemoBundle epochPdaKey keys_ne_epoch 16 1000 (by decide)
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', epochPdaCheck.run (Query.slotCursor b demoIdx) s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ SameMeta s0 s' := by
  let b := mkDemoBundle epochPdaKey keys_ne_epoch 16 1000 (by decide)
  let s0 := { b.sPre with stackSp := STACK_MEM_HI }
  let x := Query.inputs (mkDemoChain epochPdaKey) (mkDemoMetas epochPdaKey) [] demoIx progId demoIdx
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIdx) s0 :=
    Query.decodeSlots b demoIdx (demoNonDup epochPdaKey keys_ne_epoch 16 1000 (by decide))
      (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hBnd := epochPdaCheck_bnd epochPdaKey 16 1000
  have hPtrs := epochPdaCheck.ptrsAbove_slotCursor b demoIdx
    (demoNonDup epochPdaKey keys_ne_epoch 16 1000 (by decide)) (Nat.le_refl _) hBnd
  have hMatch : epochPdaCheck.matchesPda x = true := by
    change pdaMatchesBytes
      ([ByteArray.mk (u32ToLeBytes poolTag).toArray] ++
       [ByteArray.mk (pubkeyToBytes mktKey).toArray] ++
       [ByteArray.mk (u64ToLeBytes (byteArrayReadU64 demoIx 1)).toArray] ++ [] ++
       [ByteArray.mk #[epochBump]]) progId epochPdaKey = true
    rw [demoIx_read_epoch]
    exact epochPdaKey_is_real_offcurve_pda.1
  obtain ⟨s', hOk⟩ := (epochPdaCheck.ok_iff hDec hBnd ⟨by decide, by decide⟩ (by decide) hPtrs).mpr hMatch
  obtain ⟨_, hFrame, hMeta, _⟩ := epochPdaCheck.ok_frame hDec hBnd ⟨by decide, by decide⟩ (by decide) hPtrs hOk
  exact ⟨s', hOk, hFrame, hMeta⟩

/-- End-to-end `serializeTx` ACCEPT witness for Insurance-pool multi-`u64` + dynamic `.field` bump! -/
theorem serializeTx_insPda_accepts :
    let b := mkDemoBundle insPdaKey keys_ne_ins 16 1000 (by decide)
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', insPdaCheck.run (Query.slotCursor b demoIdx) s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ SameMeta s0 s' := by
  let b := mkDemoBundle insPdaKey keys_ne_ins 16 1000 (by decide)
  let s0 := { b.sPre with stackSp := STACK_MEM_HI }
  let x := Query.inputs (mkDemoChain insPdaKey) (mkDemoMetas insPdaKey) [] demoIx progId demoIdx
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIdx) s0 :=
    Query.decodeSlots b demoIdx (demoNonDup insPdaKey keys_ne_ins 16 1000 (by decide))
      (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hBnd := insPdaCheck_bnd
  have hPtrs := insPdaCheck.ptrsAbove_slotCursor b demoIdx
    (demoNonDup insPdaKey keys_ne_ins 16 1000 (by decide)) (Nat.le_refl _) hBnd
  have hMatch : insPdaCheck.matchesPda x = true := by
    change pdaMatchesBytes
      ([ByteArray.mk (u32ToLeBytes insTag).toArray] ++
       [ByteArray.mk (pubkeyToBytes mktKey).toArray] ++
       [ByteArray.mk (u64ToLeBytes (byteArrayReadU64 demoIx 9)).toArray] ++
       [ByteArray.mk (u64ToLeBytes (byteArrayReadU64 mktData 0)).toArray] ++
       [ByteArray.mk #[byteArrayRead mktData 8]]) progId insPdaKey = true
    rw [demoIx_read_cooldown, mktData_read_delay, mktData_read_bump]
    exact insPdaKey_is_real_offcurve_pda.1
  obtain ⟨s', hOk⟩ := (insPdaCheck.ok_iff hDec hBnd ⟨by decide, by decide⟩ (by decide) hPtrs).mpr hMatch
  obtain ⟨_, hFrame, hMeta, _⟩ := insPdaCheck.ok_frame hDec hBnd ⟨by decide, by decide⟩ (by decide) hPtrs hOk
  exact ⟨s', hOk, hFrame, hMeta⟩

/-! ### 2. Silent Close Handler (`VerifiedCloseHandlerSilent`) Behind `epochPdaCheck` -/

def demoCloseSilent : VerifiedCloseHandlerSilent (Fin 3) 17 Unit Unit where
  target   := 1
  dest     := 2
  specs    := [(1, { writable := true, owner := .program, minSize := 16 }),
               (2, { writable := true, owner := .any, minSize := 0 })]
  distinct := [(1, 2)]
  read     := Query.pure ()
  compute  := fun _ _ => Query.Scalar.pure ()
  fields   := fun _ _ _ => Writes.put 0 0 Writes.nil

private theorem demoCloseSilent_bounded : demoCloseSilent.Bounded :=
  demoCloseSilent.bounded (by simp [demoCloseSilent, AccountSpec.WellFormed]) (fun _ _ _ _ => trivial)

private theorem demoCloseSilent_safe : demoCloseSilent.Safe :=
  demoCloseSilent.safe (specT := { writable := true, owner := .program, minSize := 16 })
    (specD := { writable := true, owner := .any, minSize := 0 })
    (Or.inl (by simp [demoCloseSilent])) (by simp [demoCloseSilent]) rfl rfl
    (by simp [demoCloseSilent]) rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [demoCloseSilent, Writes.put, Writes.nil, List.mem_singleton] at hf
      subst hf
      decide)

/-- End-to-end `verify_close_silent_withPda` on `serializeTx`: validates
    `guardContract (epochPdaCheck.matchesPda x) (demoCloseSilent.model x 0)`. -/
theorem serializeTx_closeSilent_withPda (pdaKey : Pubkey)
    (hNe : mktKey ≠ pdaKey ∧ mktKey ≠ destKey ∧ pdaKey ≠ destKey) :
    let b := mkDemoBundle pdaKey hNe 16 1000 (by decide)
    let x := Query.inputs (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx progId demoIdx
    (guardContract (epochPdaCheck.matchesPda x) (demoCloseSilent.model x 0)).Validates
      (fun _ _ => False) ⟨progId, mkDemoMetas pdaKey, []⟩ (mkDemoChain pdaKey)
      (runCloseSilentWithPda epochPdaCheck demoCloseSilent noClock
        (Query.slotCursor b demoIdx) { b.sPre with stackSp := STACK_MEM_HI }) :=
  verify_close_silent_withPda epochPdaCheck demoCloseSilent demoCloseSilent_safe demoCloseSilent_bounded
    (mkDemoBundle pdaKey hNe 16 1000 (by decide)) demoIdx
    (demoNonDup pdaKey hNe 16 1000 (by decide))
    (epochPdaCheck_bnd pdaKey 16 1000) STACK_MEM_HI 0 ⟨by decide, by decide⟩ (by decide)
    (fun s1 _ _ _ => ⟨s1, noClock_exec s1⟩)

/-! ### 3. Create Handler (`VerifiedCreateHandler`) Behind `epochPdaCheck` -/

/-- Fixture for the PDA prefix only: `createCpi` is a no-op, so the declared amounts are zero. -/
def demoCreate : VerifiedCreateHandler (Fin 3) 17 Unit Unit where
  system    := 0
  payer     := 2
  target    := 1
  specs     := [(1, { writable := true, owner := .any, minSize := 0 }),
                (2, { writable := true, owner := .any, minSize := 0 })]
  distinct  := [(1, 2)]
  read      := Query.pure ()
  compute   := fun _ _ => Query.Scalar.pure ()
  lamports  := fun _ _ _ => 0
  space     := fun _ _ _ => 0
  fields    := fun _ _ _ => Writes.nil
  createCpi := fun _ _ _ _ => pure ()

private theorem demoCreate_bounded : demoCreate.Bounded :=
  demoCreate.bounded (by simp [demoCreate, AccountSpec.WellFormed]) (fun _ _ _ _ => trivial)

/-- Positive backward extraction for `runCreateWithPda`: any `.ok` execution on `epochPdaKey`
    certifies BOTH `epochPdaCheck.matchesPda x = true` AND `demoCreate.PostSpec`. -/
theorem serializeTx_create_withPda_backward_ok {post : SvmState}
    (hOk : let b := mkDemoBundle epochPdaKey keys_ne_epoch 0 0 (by decide)
      runCreateWithPda epochPdaCheck demoCreate noClock (Query.slotCursor b demoIdx)
        { b.sPre with stackSp := STACK_MEM_HI } = .ok () post) :
    let b := mkDemoBundle epochPdaKey keys_ne_epoch 0 0 (by decide)
    let x := Query.inputs (mkDemoChain epochPdaKey 0 0) (mkDemoMetas epochPdaKey) [] demoIx progId demoIdx
    epochPdaCheck.matchesPda x = true ∧
    ∃ s1 w, MemStackOr b.sPre s1 (fun _ => False) ∧ noClock s1 = .ok 0 w ∧
      demoCreate.PostSpec x 0 (Query.slotCursor b demoIdx) w post :=
  backward_ok_create_withPda epochPdaCheck demoCreate demoCreate_bounded
    (mkDemoBundle epochPdaKey keys_ne_epoch 0 0 (by decide)) demoIdx
    (demoNonDup epochPdaKey keys_ne_epoch 0 0 (by decide))
    (epochPdaCheck_bnd epochPdaKey 0 0) STACK_MEM_HI 0 ⟨by decide, by decide⟩ (by decide)
    (fun s1 _ _ _ => ⟨s1, rfl⟩) hOk

/-- End-to-end reject-before-mutation witness for `runCreateWithPda`:
    spoofing 1 bit in the PDA rejects BEFORE `createCpi` with zero chain changes! -/
theorem serializeTx_create_withPda_rejects_spoof :
    let b := mkDemoBundle epochSpoofKey keys_ne_spoof 0 0 (by decide)
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s1, runCreateWithPda epochPdaCheck demoCreate noClock (Query.slotCursor b demoIdx) s0 =
        .err Err.invalidSeeds s1 ∧
      MemStackOr s0 s1 (fun _ => False) ∧ SameMeta s0 s1 ∧
      commitStep (mkDemoChain epochSpoofKey 0 0) ⟨progId, mkDemoMetas epochSpoofKey, []⟩
        (runCreateWithPda epochPdaCheck demoCreate noClock (Query.slotCursor b demoIdx) s0) =
        mkDemoChain epochSpoofKey 0 0 := by
  have hMis : epochPdaCheck.matchesPda
      (Query.inputs (mkDemoChain epochSpoofKey 0 0) (mkDemoMetas epochSpoofKey) [] demoIx progId demoIdx) = false := by
    change pdaMatchesBytes
      ([ByteArray.mk (u32ToLeBytes poolTag).toArray] ++
       [ByteArray.mk (pubkeyToBytes mktKey).toArray] ++
       [ByteArray.mk (u64ToLeBytes (byteArrayReadU64 demoIx 1)).toArray] ++ [] ++
       [ByteArray.mk #[epochBump]]) progId epochSpoofKey = false
    rw [demoIx_read_epoch]
    exact epochSpoofKey_fails_pda
  exact create_withPda_rejects_mismatch epochPdaCheck demoCreate
    (mkDemoBundle epochSpoofKey keys_ne_spoof 0 0 (by decide)) demoIdx
    (demoNonDup epochSpoofKey keys_ne_spoof 0 0 (by decide))
    (epochPdaCheck_bnd epochSpoofKey 0 0) STACK_MEM_HI ⟨by decide, by decide⟩ (by decide) noClock hMis

/-! ### 4. CPI Effect Handler (`VerifiedCpiEffectHandler`) Behind `epochPdaCheck` -/

def demoCpiEffect : VerifiedCpiEffectHandler (Fin 3) 17 Unit Unit where
  first    := 1
  second   := 2
  specs    := [(1, { writable := true, owner := .program, minSize := 16 }),
               (2, { writable := true, owner := .program, minSize := 16 })]
  distinct := [(1, 2)]
  read     := Query.pure ()
  compute  := fun _ _ => Query.Scalar.pure ()
  fields₁  := fun _ _ _ => Writes.put 0 7 Writes.nil
  fields₂  := fun _ _ _ => Writes.put 0 9 Writes.nil
  effect   := .none

private theorem demoCpiEffect_bounded : demoCpiEffect.toCpiUpdate2.Bounded :=
  demoCpiEffect.toCpiHandler.bounded
    (by simp [demoCpiEffect, VerifiedCpiEffectHandler.toCpiHandler, AccountSpec.WellFormed])
    (fun _ _ _ _ => trivial)

private theorem demoCpiEffect_safe : demoCpiEffect.toCpiUpdate2.Safe :=
  demoCpiEffect.toCpiHandler.safe
    (spec₁ := { writable := true, owner := .program, minSize := 16 })
    (spec₂ := { writable := true, owner := .program, minSize := 16 })
    (Or.inl (by simp [demoCpiEffect, VerifiedCpiEffectHandler.toCpiHandler]))
    (by simp [demoCpiEffect, VerifiedCpiEffectHandler.toCpiHandler]) rfl rfl
    (by simp [demoCpiEffect, VerifiedCpiEffectHandler.toCpiHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => ⟨fun f hf => by
      simp only [demoCpiEffect, VerifiedCpiEffectHandler.toCpiHandler, Writes.put, Writes.nil,
        List.mem_singleton] at hf
      subst hf
      decide,
      fun f hf => by
      simp only [demoCpiEffect, VerifiedCpiEffectHandler.toCpiHandler, Writes.put, Writes.nil,
        List.mem_singleton] at hf
      subst hf
      decide⟩)

/-- End-to-end `verify_cpiEffect_none_withPda` on `serializeTx`: validates
    `guardContract (epochPdaCheck.matchesPda x) (demoCpiEffect.model x 0 c.acctOrEmpty)`. -/
theorem serializeTx_cpiEffect_withPda (pdaKey : Pubkey)
    (hNe : mktKey ≠ pdaKey ∧ mktKey ≠ destKey ∧ pdaKey ≠ destKey) :
    let b := mkDemoBundle pdaKey hNe 16 1000 (by decide)
    let x := Query.inputs (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx progId demoIdx
    (guardContract (epochPdaCheck.matchesPda x) (demoCpiEffect.model x 0 (mkDemoChain pdaKey).acctOrEmpty)).Validates
      (fun _ _ => False) ⟨progId, mkDemoMetas pdaKey, []⟩ (mkDemoChain pdaKey)
      (runCpiEffectWithPda epochPdaCheck demoCpiEffect noClock
        (Query.slotCursor b demoIdx) { b.sPre with stackSp := STACK_MEM_HI }) :=
  verify_cpiEffect_none_withPda epochPdaCheck demoCpiEffect rfl
    demoCpiEffect_safe demoCpiEffect_bounded
    (mkDemoBundle pdaKey hNe 16 1000 (by decide)) demoIdx
    (demoNonDup pdaKey hNe 16 1000 (by decide))
    (epochPdaCheck_bnd pdaKey 16 1000) STACK_MEM_HI 0 ⟨by decide, by decide⟩ (by decide)
    (fun s1 _ _ _ => ⟨s1, noClock_exec s1⟩)

/-! ### 5. Strict 0-Heap ELF Certification (`compileEntrypointCertifiedStrict`) -/

/-- Representative sBPF entrypoint unpacking 3 accounts flatly and running the extended multi-`u64`
    + dynamic `.field`-bump PDA check (`insPdaCheck`) with overflow-safe runtime bounds guards. -/
def pdaExtEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let a0 := input + 8
  AccountView.requireNonDup a0 Err.invalidAccountData
  let a1 ← AccountView.nextCursor a0
  AccountView.requireNonDup a1 Err.invalidAccountData
  let a2 ← AccountView.nextCursor a1
  AccountView.requireNonDup a2 Err.invalidAccountData
  let p ← AccountView.nextCursor a2
  let ixLen ← loadU64 p 0
  let ixPtr := p + 8
  let progId := ixPtr + ixLen
  requireSpanFits ixLen 9 8 Err.invalidSeeds
  (do
    let sz0 ← AccountView.dataLen a0
    requireSpanFits sz0 0 8 Err.invalidSeeds)
  (do
    let sz0b ← AccountView.dataLen a0
    requireSpanFits sz0b 8 1 Err.invalidSeeds)
  let buf ← stackAlloc 144
  storeU64 buf 0 (buf + 112)
  storeU64 buf 8 4
  storeU64 buf 16 (AccountView.keyPtr a0)
  storeU64 buf 24 32
  storeU64 buf 32 (ixPtr + 9)
  storeU64 buf 40 8
  storeU64 buf 48 (AccountView.dataPtr a0 + 0)
  storeU64 buf 56 8
  storeU64 buf 64 (AccountView.dataPtr a0 + 8)
  storeU64 buf 72 1
  storeU32 buf 112 insTag
  storeU8 buf 116 0
  storeU64 buf 120 0
  storeU64 buf 128 0
  storeU64 buf 136 0
  let rc ← LeanSVM.createProgramAddress buf 5 progId (buf + 80)
  SolanaM.require (rc == 0) Err.invalidSeeds
  let eq ← pubkeyEq (buf + 80) (AccountView.keyPtr a1)
  SolanaM.require eq Err.invalidSeeds

/-- Kernel-definitional (`rfl`) equivalence linking the flat sBPF entrypoint `pdaExtEntry`
    to the declarative `insPdaCheck.run` over a `Query.Cursor (Fin 3)`. -/
theorem pdaExtEntry_eq (input : Ptr) :
    pdaExtEntry input = (do
      let n ← loadU64 input 0
      SolanaM.require (n >= 3) Err.notEnoughAccountKeys
      let a0 := input + 8
      AccountView.requireNonDup a0 Err.invalidAccountData
      let a1 ← AccountView.nextCursor a0
      AccountView.requireNonDup a1 Err.invalidAccountData
      let a2 ← AccountView.nextCursor a1
      AccountView.requireNonDup a2 Err.invalidAccountData
      let p ← AccountView.nextCursor a2
      let ixLen ← loadU64 p 0
      let ixPtr := p + 8
      let progId := ixPtr + ixLen
      insPdaCheck.run (Query.Cursor.fixed (fun i => match i.val with | 0 => a0 | 1 => a1 | _ => a2)
        ⟨ixPtr, ixLen⟩ progId)) := by
  funext s
  unfold pdaExtEntry
  simp only [insPdaCheck, VerifiedPdaCheckExt.run, requirePdaMatchesExt, requireKeyFits,
    PdaSeedItem.requireFits, PdaBump.requireFits, PdaSeedItem.pair, PdaBump.ptr,
    PdaSeedItem.constVal, PdaBump.constVal, Query.Key.ptr, Pure.pure, SolanaM.pure,
    Bind.bind, SolanaM.bind]
  rfl

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``pdaExtEntry with
  | .ok res =>
    if !res.lowerValid then
      throwError "compileEntrypointCertifiedStrict lowerValid=false for pdaExtEntry"
    if res.heapBytes != 0 then
      throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for pdaExtEntry"
    IO.println s!"[STRICT-CERT OK] pdaExtEntry: heap={res.heapBytes}B lowerValid={res.lowerValid}"
  | .error err =>
    throwError "compileEntrypointCertifiedStrict failed for pdaExtEntry: {err}"

end LeanSVM.Verify.DslPdaExtTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExtTest."
