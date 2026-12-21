import LeanSVM.Verify.DslPdaQuery
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaQueryTest

Non-vacuous `decide` + `serializeTx` witnesses for declarative `Query`-level PDA checks (`#19`):
1. Real FIPS 180-4 SHA-256 + Ed25519 off-curve PDA check (`pdaMatchesBytes = true` by `decide +kernel`).
2. End-to-end `serializeTx` + `TxSlotBundle` witness proving `VerifiedPdaCheck.ok_iff` and
   `VerifiedPdaCheck.ok_frame` (including `MemStackOr`) on the real serialized transaction buffer.
3. Negative spoofed-key witness proving `VerifiedPdaCheck.err_iff` rejects with `Err.invalidSeeds`.
4. End-to-end `verifySlots_withPda` composition with a declarative `Query.Update` handler.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaQueryTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPdaQuery

private def demoTag : UInt32 := 0x52455741
private def demoProgId : Pubkey :=
  ⟨0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩
private def demoSeedKey : Pubkey :=
  ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩

private def demoSeedBytes (bump : UInt8) : List ByteArray :=
  [ByteArray.mk (u32ToLeBytes demoTag).toArray,
   ByteArray.mk (pubkeyToBytes demoSeedKey).toArray,
   ByteArray.mk #[bump]]

private def demoBump : UInt8 := 253

private def demoPdaKey : Pubkey :=
  createProgramAddress (u32ToLeBytes demoTag ++ pubkeyToBytes demoSeedKey ++ [demoBump]) demoProgId

private def demoSpoofKey : Pubkey :=
  ⟨demoPdaKey.w0 ^^^ 1, demoPdaKey.w1, demoPdaKey.w2, demoPdaKey.w3⟩

/-- Concrete kernel-decided proof that `demoPdaKey` is a genuine off-curve Solana PDA! -/
theorem demoPdaKey_is_real_offcurve_pda :
    pdaMatchesBytes (demoSeedBytes demoBump) demoProgId demoPdaKey = true ∧
    Ed25519.isOffCurveBytes (pubkeyToBytes demoPdaKey) = true := by
  decide +kernel

/-- Concrete kernel-decided proof that flipping 1 bit of `demoPdaKey` fails `pdaMatchesBytes`. -/
theorem demoSpoofKey_fails_pda :
    pdaMatchesBytes (demoSeedBytes demoBump) demoProgId demoSpoofKey = false := by
  decide +kernel

/-- Declarative `VerifiedPdaCheck` over 2 slots: slot `0` = seed account, slot `1` = PDA account. -/
def demoPdaCheck : VerifiedPdaCheck (Fin 2) where
  spec     := { tag := demoTag, seed1 := some (.account 0), seed2 := none, bump := demoBump, prog := .program }
  expected := .account 1
  err      := Err.invalidSeeds

private def mkDemoChain (pdaKey : Pubkey) : Chain where
  accts := fun k =>
    if k = demoSeedKey then some ⟨demoSeedKey, demoProgId, 1000, ByteArray.mk (Array.replicate 16 0), false⟩
    else if k = pdaKey then some ⟨pdaKey, demoProgId, 1000, ByteArray.mk (Array.replicate 16 0), false⟩
    else none
  keysConsistent := fun k a h => by
    split at h
    · rename_i hEq
      cases h
      exact hEq.symm
    · split at h
      · rename_i hEq
        cases h
        exact hEq.symm
      · cases h

private def mkDemoMetas (pdaKey : Pubkey) : List TxAccMeta :=
  [⟨demoSeedKey, false⟩, ⟨pdaKey, true⟩]

private def demoIx : ByteArray := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0]

private theorem demoPdaKey_ne_seed : demoSeedKey ≠ demoPdaKey := by decide +kernel
private theorem demoSpoofKey_ne_seed : demoSeedKey ≠ demoSpoofKey := by decide +kernel

private def mkDemoBundle (pdaKey : Pubkey) (hNe : demoSeedKey ≠ pdaKey) :
    TxSlotBundle (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx demoProgId 2 :=
  TxBuilderAuto.mkBundle
    (c := mkDemoChain pdaKey) (metas := mkDemoMetas pdaKey) (signers := []) (ix := demoIx) (pid := demoProgId)
    (by simp [mkDemoMetas, hNe])
    (by simp [mkDemoMetas, MAX_TX_ACCOUNTS])
    (by decide)
    (fun m hm => by
      simp only [mkDemoMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · simp [Chain.acctOrEmpty, mkDemoChain, ByteArray.size, MAX_PERMITTED_DATA_LENGTH]
      · simp [Chain.acctOrEmpty, mkDemoChain, Ne.symm hNe, ByteArray.size, MAX_PERMITTED_DATA_LENGTH])

private def demoIndex : Fin 2 → Fin 2 := id

private theorem demoNonDup (pdaKey : Pubkey) (hNe : demoSeedKey ≠ pdaKey) :
    ∀ i : Fin 2, (mkDemoBundle pdaKey hNe).nonDup (demoIndex i) = true := fun i => by
  simp [mkDemoBundle, TxBuilderAuto.mkBundle, AgaveConstructiveStep.ofBounds, demoIndex]

/-- End-to-end `serializeTx` + `VerifiedPdaCheck` ACCEPT witness:
    on the serialized transaction containing the real off-curve PDA `demoPdaKey`,
    `demoPdaCheck.run` succeeds AND preserves `MemStackOr` + all metadata! -/
theorem serializeTx_pdaCheck_accepts :
    let b := mkDemoBundle demoPdaKey demoPdaKey_ne_seed
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', demoPdaCheck.run (Query.slotCursor b demoIndex) s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ SameMeta s0 s' := by
  let b := mkDemoBundle demoPdaKey demoPdaKey_ne_seed
  let s0 := { b.sPre with stackSp := STACK_MEM_HI }
  let x := Query.inputs (mkDemoChain demoPdaKey) (mkDemoMetas demoPdaKey) [] demoIx demoProgId demoIndex
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIndex) s0 :=
    Query.decodeSlots b demoIndex (demoNonDup demoPdaKey demoPdaKey_ne_seed)
      (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hBnd : demoPdaCheck.bounded x := ⟨⟨trivial, trivial, trivial⟩, trivial⟩
  have hPtrs : demoPdaCheck.ptrsAbove (Query.slotCursor b demoIndex) s0.stackSp :=
    demoPdaCheck.ptrsAbove_slotCursor b demoIndex (demoNonDup demoPdaKey demoPdaKey_ne_seed) (Nat.le_refl _) hBnd
  have hMatch : demoPdaCheck.matchesPda x = true := by
    change pdaMatchesBytes (demoSeedBytes demoBump) demoProgId demoPdaKey = true
    exact demoPdaKey_is_real_offcurve_pda.1
  obtain ⟨s', hOk⟩ := (demoPdaCheck.ok_iff hDec hBnd ⟨by decide, by decide⟩ (by decide) hPtrs).mpr hMatch
  obtain ⟨_, hFrame, hMeta, _⟩ := demoPdaCheck.ok_frame hDec hBnd ⟨by decide, by decide⟩ (by decide) hPtrs hOk
  exact ⟨s', hOk, hFrame, hMeta⟩

/-- End-to-end `serializeTx` + `VerifiedPdaCheck` REJECT witness:
    flipping 1 bit in the PDA account key rejects with `Err.invalidSeeds`! -/
theorem serializeTx_pdaCheck_rejects_spoof :
    let b := mkDemoBundle demoSpoofKey demoSpoofKey_ne_seed
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', demoPdaCheck.run (Query.slotCursor b demoIndex) s0 = .err Err.invalidSeeds s' := by
  let b := mkDemoBundle demoSpoofKey demoSpoofKey_ne_seed
  let s0 := { b.sPre with stackSp := STACK_MEM_HI }
  let x := Query.inputs (mkDemoChain demoSpoofKey) (mkDemoMetas demoSpoofKey) [] demoIx demoProgId demoIndex
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIndex) s0 :=
    Query.decodeSlots b demoIndex (demoNonDup demoSpoofKey demoSpoofKey_ne_seed)
      (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hBnd : demoPdaCheck.bounded x := ⟨⟨trivial, trivial, trivial⟩, trivial⟩
  have hPtrs : demoPdaCheck.ptrsAbove (Query.slotCursor b demoIndex) s0.stackSp :=
    demoPdaCheck.ptrsAbove_slotCursor b demoIndex (demoNonDup demoSpoofKey demoSpoofKey_ne_seed) (Nat.le_refl _) hBnd
  have hNoMatch : demoPdaCheck.matchesPda x = false := by
    change pdaMatchesBytes (demoSeedBytes demoBump) demoProgId demoSpoofKey = false
    exact demoSpoofKey_fails_pda
  exact (demoPdaCheck.err_iff hDec hBnd ⟨by decide, by decide⟩ (by decide) hPtrs).mpr hNoMatch

/-- Simple 1-target `Query.Update` incrementing word 0 of the PDA account, composed with `demoPdaCheck`. -/
def demoPdaUpdate : Query.Update (Fin 2) 8 UInt64 UInt64 where
  target  := 1
  read    := do
    let w ← Query.writable 1
    Query.check w Err.invalidAccountData
    let own ← Query.same (.owner 1) .program
    Query.check own Err.illegalOwner
    let sz ← Query.size 1
    Query.check (sz >= 16) Err.invalidAccountData
    Query.word 1 0
  compute := fun cur _ => Query.Scalar.pure (cur + 1)
  fields  := fun _ _ nxt => Writes.put 0 nxt Writes.nil
  event   := fun _ _ nxt => ⟨19, nxt, 0, 0, 0⟩

private theorem demoPdaUpdate_safe : demoPdaUpdate.Safe := by
  intro x slot fs hEv
  simp only [Query.Update.eval, demoPdaUpdate, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Query.bind, Query.writable, Query.check, Query.same, Query.size, Query.word,
    Query.Scalar.pure, Query.Key.get, throw, throwThe, MonadExceptOf.throw] at hEv
  split at hEv
  · cases hEv
  · cases hWr : x.writable 1 with
    | false => simp [hWr] at hEv
    | true =>
      by_cases hOwn : (x.acct 1).owner = x.pid
      · by_cases hSz : (16 : UInt64) ≤ UInt64.ofNat (x.acct 1).data.size
        · simp only [hWr, hOwn, hSz, decide_true, ↓reduceIte, Except.ok.injEq] at hEv
          subst hEv
          refine ⟨hWr, hOwn, fun f hf => ?_⟩
          simp only [Writes.put, Writes.nil, List.mem_singleton] at hf
          subst hf
          dsimp only [demoPdaUpdate]
          have hGe : (16 : UInt64).toNat ≤ (UInt64.ofNat (x.acct 1).data.size).toNat :=
            UInt64.le_iff_toNat_le.mp hSz
          rw [UInt64.toNat_ofNat'] at hGe
          have hMod := Nat.mod_le (x.acct 1).data.size (2 ^ 64)
          have h16 : (16 : UInt64).toNat = 16 := rfl
          have h0 : (0 : UInt64).toNat = 0 := rfl
          omega
        · simp [hWr, hOwn, hSz] at hEv
      · simp [hWr, hOwn] at hEv

private theorem demoPdaUpdate_bounded : demoPdaUpdate.Bounded := by
  intro x _
  simp only [demoPdaUpdate, Bind.bind, Query.bind, Query.writable, Query.check, Query.same,
    Query.size, Query.word, Query.Key.fits, Fits, AccountRegion.fits]
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨trivial, trivial⟩, fun _ _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun sz hSzEq => ⟨trivial, fun _ hChk => ?_⟩⟩⟩⟩⟩⟩
  cases hSzEq
  by_cases hGeB : (16 : UInt64) ≤ UInt64.ofNat (x.acct 1).data.size
  · have hGe : (16 : UInt64).toNat ≤ (UInt64.ofNat (x.acct 1).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp hGeB
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega
  · simp [hGeB] at hChk

private theorem serializeTx_verifySlots_withPda_of (pdaKey : Pubkey) (hNe : demoSeedKey ≠ pdaKey) :
    let b := mkDemoBundle pdaKey hNe
    let x := Query.inputs (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx demoProgId demoIndex
    Verified (modelWithPda demoPdaCheck demoPdaUpdate x 0) (fun _ _ => False)
      ⟨demoProgId, mkDemoMetas pdaKey, []⟩ (mkDemoChain pdaKey)
      { b.sPre with stackSp := STACK_MEM_HI }
      (runUpdateWithPda demoPdaCheck demoPdaUpdate (pure 0) (Query.slotCursor b demoIndex))
      (dirtyData b [1])
      (fun t => demoPdaCheck.matchesPda x = true ∧ demoPdaUpdate.Written x 0 (b.dataPtr 1) b.sPre t) :=
  verifySlots_withPda demoPdaCheck demoPdaUpdate demoPdaUpdate_safe demoPdaUpdate_bounded
    (mkDemoBundle pdaKey hNe) demoIndex (demoNonDup pdaKey hNe)
    ⟨⟨trivial, trivial, trivial⟩, trivial⟩ STACK_MEM_HI 0 ⟨by decide, by decide⟩ (by decide)
    (fun s1 _ _ _ => ⟨s1, ⟨rfl, MemStackOr.refl s1 (fun _ => False), Nat.le_refl _, rfl, rfl, rfl⟩⟩)
    rfl

/-- End-to-end `verifySlots_withPda` theorem on `serializeTx`: proves `modelWithPda` validates
    and writes the incremented word ONLY when the off-curve PDA matches! -/
theorem serializeTx_verifySlots_withPda :
    let b := mkDemoBundle demoPdaKey demoPdaKey_ne_seed
    let x := Query.inputs (mkDemoChain demoPdaKey) (mkDemoMetas demoPdaKey) [] demoIx demoProgId demoIndex
    Verified (modelWithPda demoPdaCheck demoPdaUpdate x 0) (fun _ _ => False)
      ⟨demoProgId, mkDemoMetas demoPdaKey, []⟩ (mkDemoChain demoPdaKey)
      { b.sPre with stackSp := STACK_MEM_HI }
      (runUpdateWithPda demoPdaCheck demoPdaUpdate (pure 0) (Query.slotCursor b demoIndex))
      (dirtyData b [1])
      (fun t => demoPdaCheck.matchesPda x = true ∧ demoPdaUpdate.Written x 0 (b.dataPtr 1) b.sPre t) :=
  serializeTx_verifySlots_withPda_of demoPdaKey demoPdaKey_ne_seed

end LeanSVM.Verify.DslPdaQueryTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaQueryTest."
