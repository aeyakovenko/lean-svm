import LeanSVM.Verify.DslMultiPda
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslMultiPdaTest

Non-vacuous `decide +kernel` + `serializeTx` witnesses for multi-seed `PdaSpecN` (`#137`):
1. Multi-seed `PdaSpecN` combining `.key`, `.field`, `.ix`, `.const`, and cross-program
   `prog := .account otherProg` (covering Gov 2-key PDAs, Insurance cooldown PDAs, and
   cross-program token/governance PDAs).
2. Real FIPS 180-4 SHA-256 + Ed25519 off-curve PDA accept AND spoofed-key reject via
   `requirePda_exec`, `requirePda_ok_iff`, and `requirePda_ok_frame` on `TxSlotBundle`.
3. Canonical bump discovery (`findPda`) via `findPda_eval_ok_iff`, `findPda_eval_ok_props`,
   `findPda_exec`, and `findPda_ok_iff`.
4. `PdaSpecN.signerGroup` witness via `signerGroup_exec` proving `decodeSignerSeedGroup`
   matches `spec.seedBytes x` with `MemStackOr` and `SameMeta`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslMultiPdaTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiPda

/-! ### Fixtures -/

private def demoTag : UInt32 := 0x494e5332
private def demoProgId : Pubkey :=
  ⟨0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩
private def demoOtherProg : Pubkey :=
  ⟨0x8182838485868788, 0x9192939495969798, 0xa1a2a3a4a5a6a7a8, 0xb1b2b3b4b5b6b7b8⟩
private def demoMktKey : Pubkey :=
  ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩

private def demoMktData : ByteArray :=
  ByteArray.mk #[0x10, 0x20, 0x30, 0x40, 0x05, 0x06, 0x07, 0x08,
                 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x11, 0x22]

private def demoIx : ByteArray :=
  ByteArray.mk #[0x07, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]

private def demoConstSeed : List UInt8 := [0xde, 0xad, 0xbe, 0xef]

/-- Multi-seed prefix `[tag, mkt.key, mkt.data[4..12], ix[2..6], const 4B]`. -/
private def demoPrefixBytes : List UInt8 :=
  u32ToLeBytes demoTag ++
  pubkeyToBytes demoMktKey ++
  [0x05, 0x06, 0x07, 0x08, 0xaa, 0xbb, 0xcc, 0xdd] ++
  [0x01, 0x02, 0x03, 0x04] ++
  demoConstSeed

/-- Canonical bump (`255`) and off-curve PDA under cross-program `demoOtherProg`. -/
private def demoBump : UInt8 := 255

private def demoPdaKey : Pubkey :=
  ⟨139764074548539852, 13794396252035832891, 12873292905602628797, 3767937174697246258⟩

private def demoSpoofKey : Pubkey :=
  ⟨demoPdaKey.w0 ^^^ 1, demoPdaKey.w1, demoPdaKey.w2, demoPdaKey.w3⟩

/-- Concrete kernel-decided proof of the SHA-256 digest and Ed25519 off-curve property. -/
theorem demoDigest_eq :
    Sha256.hash (demoPrefixBytes ++ [demoBump] ++ pubkeyToBytes demoOtherProg ++ pdaMarkerBytes) =
      pubkeyToBytes demoPdaKey := by
  decide +kernel

theorem demoPdaKey_offCurve :
    Ed25519.isOffCurveBytes (pubkeyToBytes demoPdaKey) = true := by
  decide +kernel

private theorem tryFindPda_at_255 (seeds progId digest : List UInt8)
    (hH : Sha256.hash (seeds ++ [255] ++ progId ++ pdaMarkerBytes) = digest)
    (hOff : Ed25519.isOffCurveBytes digest = true) :
    tryFindPda seeds progId = some (digest, 255) := by
  rw [tryFindPda, show (255 : Nat) = 254 + 1 from rfl, tryFindPdaLoop.eq_2]
  rw [show UInt8.ofNat (254 + 1) = (255 : UInt8) from rfl, hH, hOff]
  rfl

/-- Concrete proof that `tryFindPda` succeeds with canonical bump `255` and off-curve PDA. -/
theorem demoFound_is_canonical_pda :
    tryFindPda demoPrefixBytes (pubkeyToBytes demoOtherProg) =
      some (pubkeyToBytes demoPdaKey, demoBump) ∧
    Ed25519.isOffCurveBytes (pubkeyToBytes demoPdaKey) = true :=
  ⟨tryFindPda_at_255 demoPrefixBytes (pubkeyToBytes demoOtherProg) (pubkeyToBytes demoPdaKey)
    demoDigest_eq demoPdaKey_offCurve, demoPdaKey_offCurve⟩

/-- 3 slots: slot `0` = market account, slot `1` = cross-program id, slot `2` = target PDA. -/
def demoSpec : PdaSpecN (Fin 3) where
  tag := demoTag
  seeds := [
    .key 0,
    .field 0 4 8,
    .ix 2 4,
    .const demoConstSeed
  ]
  bump := .const [demoBump]
  prog := .account 1

private theorem demoMkt_ne_other : demoMktKey ≠ demoOtherProg := by decide +kernel
private theorem demoMkt_ne_pda : demoMktKey ≠ demoPdaKey := by decide +kernel
private theorem demoOther_ne_pda : demoOtherProg ≠ demoPdaKey := by decide +kernel
private theorem demoMkt_ne_spoof : demoMktKey ≠ demoSpoofKey := by decide +kernel
private theorem demoOther_ne_spoof : demoOtherProg ≠ demoSpoofKey := by decide +kernel

private def mkDemoChain (pdaKey : Pubkey) : Chain where
  accts := fun k =>
    if k = demoMktKey then some ⟨demoMktKey, demoProgId, 1000, demoMktData, false⟩
    else if k = demoOtherProg then some ⟨demoOtherProg, Pubkey.zero, 1000, ByteArray.empty, true⟩
    else if k = pdaKey then some ⟨pdaKey, demoOtherProg, 1000, ByteArray.mk (Array.replicate 16 0), false⟩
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
  [⟨demoMktKey, false⟩, ⟨demoOtherProg, false⟩, ⟨pdaKey, true⟩]

private def mkDemoBundle (pdaKey : Pubkey)
    (h1 : demoMktKey ≠ pdaKey) (h2 : demoOtherProg ≠ pdaKey) :
    TxSlotBundle (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx demoProgId 3 :=
  TxBuilderAuto.mkBundle
    (c := mkDemoChain pdaKey) (metas := mkDemoMetas pdaKey) (signers := [])
    (ix := demoIx) (pid := demoProgId)
    (by simp [mkDemoMetas, demoMkt_ne_other, h1, h2])
    (by simp [mkDemoMetas, MAX_TX_ACCOUNTS])
    (by decide)
    (fun m hm => by
      simp only [mkDemoMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · simp [Chain.acctOrEmpty, mkDemoChain, demoMktData, ByteArray.size, MAX_PERMITTED_DATA_LENGTH]
      · simp [Chain.acctOrEmpty, mkDemoChain, Ne.symm demoMkt_ne_other, ByteArray.size,
          MAX_PERMITTED_DATA_LENGTH]
      · simp [Chain.acctOrEmpty, mkDemoChain, Ne.symm h1, Ne.symm h2, ByteArray.size,
          MAX_PERMITTED_DATA_LENGTH])

private def demoIndex : Fin 3 → Fin 3 := id

private theorem demoNonDup (pdaKey : Pubkey)
    (h1 : demoMktKey ≠ pdaKey) (h2 : demoOtherProg ≠ pdaKey) :
    ∀ i : Fin 3, (mkDemoBundle pdaKey h1 h2).nonDup (demoIndex i) = true := fun i => by
  simp [mkDemoBundle, TxBuilderAuto.mkBundle, AgaveConstructiveStep.ofBounds, demoIndex]

private theorem stack_room_440 :
    STACK_MEM_LO.toNat + 440 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat := by
  have h1 : STACK_MEM_LO.toNat = 0x200000000 := rfl
  have h2 : STACK_MEM_HI.toNat = 0x300000000 := rfl
  omega

private theorem stack_align_8 : STACK_MEM_HI.toNat % 8 = 0 := by
  have h2 : STACK_MEM_HI.toNat = 0x300000000 := rfl
  omega

private theorem stack_le_acc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by
  have h2 : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h3 : ACC_MEM_LO.toNat = 0x400000000 := rfl
  omega

private theorem slotPtr_above_stack {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) (hn : n = metas.length)
    (i : Fin n) (hNd : b.nonDup i = true) :
    STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (b.slotPtr i)).toNat ∧
    (AccountView.keyPtr (b.slotPtr i)).toNat + 32 ≤ 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr i)).toNat ∧
    (AccountView.dataPtr (b.slotPtr i)).toNat + (UInt64.ofNat (b.acct i).data.size).toNat < 2 ^ 64 := by
  subst hn
  have hf := slotFacts b i.isLt hNd
  have hFits := hf.fits
  have hAbove := hf.above
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hKp : (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 := by
    change (b.slotPtr i + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), h8]
  exact ⟨by omega, by omega, hf.dataSpan.1, hf.dataSpan.2⟩

private theorem demoInputs_prefixBytes (pdaKey : Pubkey) :
    let x := Query.inputs (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx demoProgId demoIndex
    demoSpec.prefixSeedBytes x = demoPrefixBytes ∧
    demoSpec.progKey x = demoOtherProg ∧
    x.key 2 = pdaKey := by
  have hKey0 : (Query.inputs (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx demoProgId demoIndex).key 0 =
      demoMktKey := rfl
  have hAcct0 : (Query.inputs (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx demoProgId demoIndex).acct 0 =
      ⟨demoMktKey, demoProgId, 1000, demoMktData, false⟩ := by
    simp [Query.inputs, demoIndex, mkDemoMetas, Chain.acctOrEmpty, mkDemoChain]
  have hIxEq : (Query.inputs (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx demoProgId demoIndex).ix =
      demoIx := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold PdaSpecN.prefixSeedBytes PdaSpecN.prefixSeeds demoSpec
    simp only [List.flatMap_cons, List.flatMap_nil, SeedSrc.bytes, List.append_nil,
      hKey0, hAcct0, hIxEq]
    decide +kernel
  · simp [PdaSpecN.progKey, demoSpec, Query.Key.get, Query.inputs, demoIndex, mkDemoMetas]
  · simp [Query.inputs, demoIndex, mkDemoMetas]

private theorem demoSpec_valid_bundle (pdaKey : Pubkey)
    (b : TxSlotBundle (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx demoProgId 3)
    (hNd : ∀ i : Fin 3, b.nonDup i = true) :
    let x := Query.inputs (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx demoProgId demoIndex
    demoSpec.Valid x (Query.slotCursor b demoIndex) STACK_MEM_HI := by
  let x := Query.inputs (mkDemoChain pdaKey) (mkDemoMetas pdaKey) [] demoIx demoProgId demoIndex
  have h0 := slotPtr_above_stack b rfl (0 : Fin 3) (hNd 0)
  have h1p := slotPtr_above_stack b rfl (1 : Fin 3) (hNd 1)
  have hIxSz : x.ix.size = 10 := rfl
  have hMktSz : (x.acct 0).data.size = 16 := by
    change (Chain.acctOrEmpty (mkDemoChain pdaKey) demoMktKey).data.size = 16
    simp [Chain.acctOrEmpty, mkDemoChain, demoMktData, ByteArray.size]
  have hD0Sz : (UInt64.ofNat (b.acct (0 : Fin 3)).data.size).toNat = 16 := by
    have : (b.acct (0 : Fin 3)).data.size = 16 := by
      change (Chain.acctOrEmpty (mkDemoChain pdaKey) demoMktKey).data.size = 16
      simp [Chain.acctOrEmpty, mkDemoChain, demoMktData, ByteArray.size]
    rw [this]
    rfl
  have hBound := b.validInput.noWrap
  have hAfter : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl _)
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stack_le_acc
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIxPtr : b.ixSlice.ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 := by
    change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), h8]
  have hIxLen : b.ixSlice.len.toNat = 10 := by
    have := b.ixSlice_len_toNat
    simpa [demoIx, ByteArray.size] using this
  have hIxPtrLo : STACK_MEM_HI.toNat ≤ b.ixSlice.ptr.toNat := by omega
  have hIxPtrHi : b.ixSlice.ptr.toNat + 10 < 2 ^ 64 := by
    have hDemoSz : demoIx.size = 10 := rfl
    omega
  refine ⟨by decide, by decide, trivial, h1p.1, h1p.2.1, ?_⟩
  intro e he
  simp only [PdaSpecN.allSeeds, demoSpec, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | (rfl | rfl | rfl | rfl) | rfl
  · refine ⟨?_, trivial⟩
    change (u32ToLeBytes demoTag).length ≤ 32
    decide
  · exact ⟨trivial, h0.1, h0.2.1⟩
  · refine ⟨⟨by decide, ?_⟩, ?_⟩
    · change 4 + 8 ≤ (UInt64.ofNat (x.acct 0).data.size).toNat
      rw [hMktSz]
      decide
    · have hD0Lo : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (0 : Fin 3))).toNat := h0.2.2.1
      have hD0Hi : (AccountView.dataPtr (b.slotPtr (0 : Fin 3))).toNat + 16 < 2 ^ 64 := by
        have := h0.2.2.2
        omega
      change STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (0 : Fin 3)) + (4 : UInt64)).toNat ∧
        (AccountView.dataPtr (b.slotPtr (0 : Fin 3)) + (4 : UInt64)).toNat + 8 ≤ 2 ^ 64
      have hNW4 : (AccountView.dataPtr (b.slotPtr (0 : Fin 3))).toNat + (4 : UInt64).toNat < 2 ^ 64 := by
        change (AccountView.dataPtr (b.slotPtr (0 : Fin 3))).toNat + 4 < 2 ^ 64
        omega
      rw [u64_add_toNat_noWrap hNW4]
      change STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (0 : Fin 3))).toNat + 4 ∧
        (AccountView.dataPtr (b.slotPtr (0 : Fin 3))).toNat + 4 + 8 ≤ 2 ^ 64
      omega
  · refine ⟨⟨by decide, ?_, ?_⟩, ?_⟩
    · change 2 + 4 ≤ x.ix.size
      rw [hIxSz]
      omega
    · change 2 + 4 < 2 ^ 64
      omega
    · change STACK_MEM_HI.toNat ≤ (b.ixSlice.ptr + (2 : UInt64)).toNat ∧
        (b.ixSlice.ptr + (2 : UInt64)).toNat + 4 ≤ 2 ^ 64
      have hNW2 : b.ixSlice.ptr.toNat + (2 : UInt64).toNat < 2 ^ 64 := by
        change b.ixSlice.ptr.toNat + 2 < 2 ^ 64
        omega
      rw [u64_add_toNat_noWrap hNW2]
      change STACK_MEM_HI.toNat ≤ b.ixSlice.ptr.toNat + 2 ∧ b.ixSlice.ptr.toNat + 2 + 4 ≤ 2 ^ 64
      omega
  · refine ⟨?_, trivial⟩
    change demoConstSeed.length ≤ 32
    decide
  · refine ⟨?_, trivial⟩
    change [demoBump].length ≤ 32
    decide

/-! ### 1. Multi-seed `requirePda` ACCEPT witness (real `serializeTx` + `TxSlotBundle`) -/

private theorem demoSpec_seedBytes_eq (x : Query.Inputs (Fin 3))
    (hPre : demoSpec.prefixSeedBytes x = demoPrefixBytes) :
    demoSpec.seedBytes x = demoPrefixBytes ++ [demoBump] := by
  simp only [PdaSpecN.seedBytes, PdaSpecN.allSeeds, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, SeedSrc.bytes, List.append_nil]
  exact congrArg (· ++ [demoBump]) hPre

private theorem demoSpec_matches_true (x : Query.Inputs (Fin 3))
    (hPre : demoSpec.prefixSeedBytes x = demoPrefixBytes)
    (hProg : demoSpec.progKey x = demoOtherProg)
    (hKey2 : x.key 2 = demoPdaKey) :
    demoSpec.matchesPda x (x.key 2) = true := by
  unfold PdaSpecN.matchesPda
  rw [demoSpec_seedBytes_eq x hPre, hProg, hKey2]
  have hDigest := demoDigest_eq
  have hOff := demoPdaKey_offCurve
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hDigest ⊢
  rw [hDigest, hOff]
  simp only [beq_self_eq_true, Bool.and_true]

private theorem demoSpec_matches_false (x : Query.Inputs (Fin 3))
    (hPre : demoSpec.prefixSeedBytes x = demoPrefixBytes)
    (hProg : demoSpec.progKey x = demoOtherProg)
    (hKey2 : x.key 2 = demoSpoofKey) :
    demoSpec.matchesPda x (x.key 2) = false := by
  unfold PdaSpecN.matchesPda
  rw [demoSpec_seedBytes_eq x hPre, hProg, hKey2]
  have hDigest := demoDigest_eq
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hDigest ⊢
  rw [hDigest]
  have hNe : pubkeyToBytes demoPdaKey ≠ pubkeyToBytes demoSpoofKey := by decide +kernel
  rw [beq_false_of_ne hNe]
  rfl

private theorem multiPda_require_accepts_of_bundle
    (b : TxSlotBundle (mkDemoChain demoPdaKey) (mkDemoMetas demoPdaKey) [] demoIx demoProgId 3)
    (hNd : ∀ i : Fin 3, b.nonDup (demoIndex i) = true) :
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', demoSpec.requirePda 2 Err.invalidSeeds (Query.slotCursor b demoIndex) s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ SameMeta s0 s' := by
  intro s0
  let x := Query.inputs (mkDemoChain demoPdaKey) (mkDemoMetas demoPdaKey) [] demoIx demoProgId demoIndex
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIndex) s0 :=
    Query.decodeSlots b demoIndex hNd (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hVal := demoSpec_valid_bundle demoPdaKey b hNd
  have h2 := slotPtr_above_stack b rfl 2 (hNd 2)
  have hRoom : STACK_MEM_LO.toNat + 440 ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    stack_room_440
  have hAlign : s0.stackSp.toNat % 8 = 0 := stack_align_8
  obtain ⟨s', hRun, hFr, hMeta, _⟩ :=
    requirePda_exec demoSpec 2 Err.invalidSeeds hDec hVal ⟨h2.1, h2.2.1⟩ hRoom hAlign
  have hIn := demoInputs_prefixBytes demoPdaKey
  have hMatch := demoSpec_matches_true x hIn.1 hIn.2.1 hIn.2.2
  simp only [hMatch, ↓reduceIte] at hRun
  exact ⟨s', hRun, hFr, hMeta⟩

theorem serializeTx_multiPda_require_accepts :
    let b := mkDemoBundle demoPdaKey demoMkt_ne_pda demoOther_ne_pda
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', demoSpec.requirePda 2 Err.invalidSeeds (Query.slotCursor b demoIndex) s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ SameMeta s0 s' := by
  intro b
  exact multiPda_require_accepts_of_bundle b (demoNonDup demoPdaKey demoMkt_ne_pda demoOther_ne_pda)

/-! ### 2. Multi-seed `requirePda` SPOOFED-KEY REJECT witness -/

private theorem multiPda_require_rejects_of_bundle
    (b : TxSlotBundle (mkDemoChain demoSpoofKey) (mkDemoMetas demoSpoofKey) [] demoIx demoProgId 3)
    (hNd : ∀ i : Fin 3, b.nonDup (demoIndex i) = true) :
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', demoSpec.requirePda 2 Err.invalidSeeds (Query.slotCursor b demoIndex) s0 =
      .err Err.invalidSeeds s' := by
  intro s0
  let x := Query.inputs (mkDemoChain demoSpoofKey) (mkDemoMetas demoSpoofKey) [] demoIx demoProgId demoIndex
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIndex) s0 :=
    Query.decodeSlots b demoIndex hNd (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hVal := demoSpec_valid_bundle demoSpoofKey b hNd
  have h2 := slotPtr_above_stack b rfl 2 (hNd 2)
  have hRoom : STACK_MEM_LO.toNat + 440 ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    stack_room_440
  have hAlign : s0.stackSp.toNat % 8 = 0 := stack_align_8
  obtain ⟨s', hRun, _, _, _⟩ :=
    requirePda_exec demoSpec 2 Err.invalidSeeds hDec hVal ⟨h2.1, h2.2.1⟩ hRoom hAlign
  have hIn := demoInputs_prefixBytes demoSpoofKey
  have hNoMatch := demoSpec_matches_false x hIn.1 hIn.2.1 hIn.2.2
  have hF : ¬ demoSpec.matchesPda x (x.key 2) = true := by
    rw [hNoMatch]
    decide
  rw [ite_eq_right_iff.mpr (fun h => absurd h hF)] at hRun
  exact ⟨s', hRun⟩

theorem serializeTx_multiPda_require_rejects_spoof :
    let b := mkDemoBundle demoSpoofKey demoMkt_ne_spoof demoOther_ne_spoof
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', demoSpec.requirePda 2 Err.invalidSeeds (Query.slotCursor b demoIndex) s0 =
      .err Err.invalidSeeds s' := by
  intro b
  exact multiPda_require_rejects_of_bundle b
    (demoNonDup demoSpoofKey demoMkt_ne_spoof demoOther_ne_spoof)

/-! ### 3. Multi-seed `findPda` canonical bump execution witness -/

private theorem multiPda_find_canonical_of_bundle
    (b : TxSlotBundle (mkDemoChain demoPdaKey) (mkDemoMetas demoPdaKey) [] demoIx demoProgId 3)
    (hNd : ∀ i : Fin 3, b.nonDup (demoIndex i) = true) :
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', demoSpec.findPda Err.invalidSeeds (Query.slotCursor b demoIndex) s0 =
      .ok (demoPdaKey, demoBump) s' := by
  intro s0
  let x := Query.inputs (mkDemoChain demoPdaKey) (mkDemoMetas demoPdaKey) [] demoIx demoProgId demoIndex
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIndex) s0 :=
    Query.decodeSlots b demoIndex hNd (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hVal := demoSpec_valid_bundle demoPdaKey b hNd
  have hConstPre : constBytesTotal demoSpec.prefixSeeds ≤ MULTI_PDA_CONST_CAP := by decide
  have hAllPre : ∀ e ∈ demoSpec.prefixSeeds, e.Fits x ∧ e.PtrAbove (Query.slotCursor b demoIndex) s0.stackSp :=
    fun e he => hVal.2.2.2.2.2 e (List.mem_append_left _ he)
  have hRoom : STACK_MEM_LO.toNat + 440 ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    stack_room_440
  have hAlign : s0.stackSp.toNat % 8 = 0 := stack_align_8
  rw [findPda_ok_iff demoSpec Err.invalidSeeds demoPdaKey demoBump hDec hVal.1 hConstPre
    hVal.2.2.1 ⟨hVal.2.2.2.1, hVal.2.2.2.2.1⟩ hAllPre hRoom hAlign]
  have hIn := demoInputs_prefixBytes demoPdaKey
  rw [hIn.1, hIn.2.1]
  exact demoFound_is_canonical_pda.1

theorem serializeTx_multiPda_find_canonical :
    let b := mkDemoBundle demoPdaKey demoMkt_ne_pda demoOther_ne_pda
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    ∃ s', demoSpec.findPda Err.invalidSeeds (Query.slotCursor b demoIndex) s0 =
      .ok (demoPdaKey, demoBump) s' := by
  intro b
  exact multiPda_find_canonical_of_bundle b (demoNonDup demoPdaKey demoMkt_ne_pda demoOther_ne_pda)

/-! ### 4. Multi-seed `signerGroup` execution witness -/

private theorem multiPda_signerGroup_of_bundle
    (b : TxSlotBundle (mkDemoChain demoPdaKey) (mkDemoMetas demoPdaKey) [] demoIx demoProgId 3)
    (hNd : ∀ i : Fin 3, b.nonDup (demoIndex i) = true) :
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    let buf := STACK_MEM_HI - MULTI_PDA_FRAME
    ∃ s', demoSpec.signerGroup (Query.slotCursor b demoIndex) s0 =
        .ok (buf + MULTI_PDA_SIGNERS_OFF, 1) s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ SameMeta s0 s' ∧
      decodeSignerSeedGroup s'.mem buf demoSpec.allSeeds.length =
        some (demoPrefixBytes ++ [demoBump]) := by
  intro s0 buf
  let x := Query.inputs (mkDemoChain demoPdaKey) (mkDemoMetas demoPdaKey) [] demoIx demoProgId demoIndex
  have hDec : Query.Decodes 0 x (Query.slotCursor b demoIndex) s0 :=
    Query.decodeSlots b demoIndex hNd (MemStackOr.refl b.sPre (fun _ => False)) (Nat.zero_le _)
  have hVal := demoSpec_valid_bundle demoPdaKey b hNd
  have hRoom : STACK_MEM_LO.toNat + 440 ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    stack_room_440
  obtain ⟨s', hRun, hFr, hMeta, _, _, _, hDecG⟩ := signerGroup_exec demoSpec hDec hVal hRoom
  have hIn := demoInputs_prefixBytes demoPdaKey
  have hSeeds := demoSpec_seedBytes_eq x hIn.1
  rw [hSeeds] at hDecG
  exact ⟨s', hRun, hFr, hMeta, hDecG⟩

theorem serializeTx_multiPda_signerGroup_decodes :
    let b := mkDemoBundle demoPdaKey demoMkt_ne_pda demoOther_ne_pda
    let s0 := { b.sPre with stackSp := STACK_MEM_HI }
    let buf := STACK_MEM_HI - MULTI_PDA_FRAME
    ∃ s', demoSpec.signerGroup (Query.slotCursor b demoIndex) s0 =
        .ok (buf + MULTI_PDA_SIGNERS_OFF, 1) s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ SameMeta s0 s' ∧
      decodeSignerSeedGroup s'.mem buf demoSpec.allSeeds.length =
        some (demoPrefixBytes ++ [demoBump]) := by
  intro b
  exact multiPda_signerGroup_of_bundle b (demoNonDup demoPdaKey demoMkt_ne_pda demoOther_ne_pda)

/-! ### 5. Hygiene & Axiom Audit -/

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslMultiPda."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslMultiPdaTest."

end LeanSVM.Verify.DslMultiPdaTest
