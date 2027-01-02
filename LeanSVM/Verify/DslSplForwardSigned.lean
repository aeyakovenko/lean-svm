import LeanSVM.Verify.DslSplForwardCore

/-!
Forward 3-seed PDA signer validation (`pda3_buf_fwd_signed`) and constructive forward execution
of compiled `CPI.tokenTransferCheckedSigned` (`tokenTransferCheckedSigned_fwd_core`) over ANY
callee handler satisfying `TransferCalleeAdmits`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForward

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto

private theorem store4_accs_ok (tokProg src mint dst auth : AccountView)
    (amt : UInt64) (decimals : UInt8) (s0 : SvmState) :
    ∃ a sA, a = s0.stackSp - 32 ∧ sA = writePubkey { s0 with stackSp := a } a ⟨src, mint, dst, auth⟩ ∧
      CPI.tokenTransferChecked tokProg src mint dst auth amt decimals s0 =
        mirrorExecTransferChecked tokProg a amt decimals 0 sA := by
  have hAl32 : ((32 : UInt64) + 7 &&& 18446744073709551608) = 32 := by decide
  let a := s0.stackSp - 32
  let s1 := { s0 with stackSp := a }
  have hAlloc : stackAlloc 32 s0 = .ok a s1 := by
    unfold stackAlloc rawStackAlloc
    rw [hAl32]
  have hW0 : storeU64 a 0 src s1 = .ok () (s1.writeU64 a src) := by
    simp only [storeU64, rawStoreU64, u64_add_0]
  have hW1 : storeU64 a 8 mint (s1.writeU64 a src) = .ok () ((s1.writeU64 a src).writeU64 (a + 8) mint) := rfl
  have hW2 : storeU64 a 16 dst ((s1.writeU64 a src).writeU64 (a + 8) mint) =
      .ok () (((s1.writeU64 a src).writeU64 (a + 8) mint).writeU64 (a + 16) dst) := rfl
  have hW3 : storeU64 a 24 auth (((s1.writeU64 a src).writeU64 (a + 8) mint).writeU64 (a + 16) dst) =
      .ok () (writePubkey s1 a ⟨src, mint, dst, auth⟩) := rfl
  refine ⟨a, writePubkey s1 a ⟨src, mint, dst, auth⟩, rfl, rfl, ?_⟩
  have hEq : CPI.tokenTransferChecked tokProg src mint dst auth amt decimals =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 src
        storeU64 accs4 8 mint
        storeU64 accs4 16 dst
        storeU64 accs4 24 auth
        mirrorExecTransferChecked tokProg accs4 amt decimals 0) := rfl
  rw [hEq, bind_step_eq hAlloc, bind_step_eq hW0, bind_step_eq hW1, bind_step_eq hW2, bind_step_eq hW3]

/-- Constructive forward execution of compiled unsigned `CPI.tokenTransferChecked` for ANY callee
    handler satisfying `TransferCalleeAdmits`. -/
theorem tokenTransferChecked_fwd_core
    {tokProg src mint dst auth : AccountView} {amt : UInt64} {decimals : UInt8} {s0 : SvmState}
    (geom : TransferViewsGeom s0 tokProg src mint dst auth)
    (hSpLo : 377 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSrcOwn : accOwner s0 src = accKey s0 tokProg)
    (hDstOwn : accOwner s0 dst = accKey s0 tokProg)
    (hSrcLen : 165 ≤ (s0.readU64 (src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 165 ≤ (s0.readU64 (dst + ABI.accDataLenOffset)).toNat)
    (hAuthSig : accCallerSigner s0 auth = true)
    (hCallee : TransferCalleeAdmits s0 tokProg src mint dst auth amt decimals) :
    ∃ sPost, CPI.tokenTransferChecked tokProg src mint dst auth amt decimals s0 = .ok () sPost ∧
      SplTransferFwdPost s0 sPost src dst amt 376 := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have h376 : (376 : UInt64).toNat = 376 := rfl
  obtain ⟨a, sA, haEq, hsAEq, hDef⟩ := store4_accs_ok tokProg src mint dst auth amt decimals s0
  have hAToNat : a.toNat = s0.stackSp.toNat - 32 := haEq ▸ u64_sub_toNat_noWrap (by omega)
  have hS4 := store4_u64_spec (a := a) (v0 := src) (v1 := mint) (v2 := dst) (v3 := auth)
    (s := { s0 with stackSp := a }) (by omega)
  rw [← hsAEq] at hS4
  have hSAFields : sA.stackSp = a ∧ sA.cpiHandler = s0.cpiHandler ∧
      sA.callerProgramId = s0.callerProgramId ∧ sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA.slot = s0.slot ∧ sA.txDataAllocated = s0.txDataAllocated ∧
      sA.cpiBaselineMem = s0.cpiBaselineMem ∧ sA.linkedCalleeProgs = s0.linkedCalleeProgs ∧
      sA.cpiTrace = s0.cpiTrace ∧ sA.callerSlots = s0.callerSlots := by
    rw [hsAEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hAbvA : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sA.mem x = s0.mem x := fun x hx =>
    hS4.2.2.2.2 x fun hin => by
      unfold inSpanNat at hin
      omega
  have hSpEq : s0.stackSp - (sA.stackSp - 344) = 376 := by
    rw [hSAFields.1]
    apply UInt64.toNat_inj.mp
    have hA344 : (a - 344).toNat = s0.stackSp.toNat - 376 := by
      rw [u64_sub_toNat_noWrap (by omega), hAToNat]
      omega
    rw [u64_sub_toNat_noWrap (by omega), hA344, h376]
    omega
  have hSpSub : s0.stackSp - (s0.stackSp - (sA.stackSp - 344)) = sA.stackSp - 344 := by
    rw [hSpEq, hSAFields.1]
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega), hAToNat, h376, h344]
    omega
  have hALo : 345 ≤ sA.stackSp.toNat := by
    rw [hSAFields.1]
    omega
  have hAHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSAFields.1]
    omega
  obtain ⟨sPost, hExec, hPost⟩ := mirrorExecTransferChecked_fwd (s0 := s0) (sA := sA) (accs4Ptr := a)
    (signersPtr := 0) geom hSAFields.2.1 hSAFields.2.2.1 hSAFields.2.2.2.1 hSAFields.2.2.2.2.1
    hSAFields.2.2.2.2.2.1 hSAFields.2.2.2.2.2.2.1 hSAFields.2.2.2.2.2.2.2.1
    hSAFields.2.2.2.2.2.2.2.2.1 hSAFields.2.2.2.2.2.2.2.2.2 hALo hAHi hAbvA
    hS4.1 hS4.2.1 hS4.2.2.1 hS4.2.2.2.1 hSrcOwn hDstOwn hSrcLen hDstLen hSpSub
    (fun _ _ => ⟨rfl, Or.inl hAuthSig⟩) hCallee
  rw [hSpEq] at hPost
  exact ⟨sPost, hDef.trans hExec, hPost⟩

/-- Forward 3-seed PDA signer validation: from `Pda3BufAt`, matching `pdaDerive`, and
    `ConcreteIsOffCurvePda`, proves BOTH `cpiSignerSeedsValidLoop = true` AND `cpiSignedBySeeds = true`. -/
theorem pda3_buf_fwd_signed {u s0 : SvmState} {sbuf keySeedPtr keyPtr : Ptr}
    {tagU32 : UInt32} {bump : UInt8}
    (hSbufPos : 0 < sbuf.toNat) (hSbufNW : sbuf.toNat + 72 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hKeyLo : ACC_MEM_LO.toNat ≤ keyPtr.toNat) (hKeyNW : keyPtr.toNat + 32 < 2 ^ 64)
    (hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (hProgLen : u.callerProgramId.length = 32)
    (hBuf : Pda3BufAt u sbuf tagU32 keySeedPtr bump)
    (hDer : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) u.callerProgramId =
      pubkeyToBytes (readPubkey s0 keyPtr))
    (hOff : ConcreteIsOffCurvePda (readPubkey s0 keyPtr)) :
    cpiSignerSeedsValidLoop u.mem u.callerProgramId (sbuf + 56) 1 = true ∧
    cpiSignedBySeeds u.mem u.callerProgramId keyPtr (sbuf + 56) 1 = true := by
  rcases hBuf with ⟨hTag, hBump, hA0, hL0, hA1, hL1, hA2, hL2, hS0, hSL⟩
  have hNe : ∀ c : UInt64, c.toNat ≤ 64 → sbuf + c ≠ 0 := fun c hc => buf_add_ne_zero hSbufPos (by omega)
  have h0Nat : (0 : UInt64).toNat = 0 := rfl
  have hSeedNe : keySeedPtr ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    have : 0 < ACC_MEM_LO.toNat := by decide
    omega
  have hSbufNe : sbuf ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    omega
  have hS0' : memReadU64 u.mem (sbuf + 56) = sbuf + 8 := hS0
  have hSL' : memReadU64 u.mem (sbuf + 56 + 8) = 3 := by
    rw [u64_add_assoc, show (56 : UInt64) + 8 = 64 from rfl]
    exact hSL
  have hA0' : memReadU64 u.mem (sbuf + 8) = sbuf := hA0
  have hL0' : memReadU64 u.mem (sbuf + 8 + 8) = 4 := by
    rw [u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl]
    exact hL0
  have hA1' : memReadU64 u.mem (sbuf + 8 + 16) = keySeedPtr := by
    rw [u64_add_assoc, show (8 : UInt64) + 16 = 24 from rfl]
    exact hA1
  have hL1' : memReadU64 u.mem (sbuf + 8 + 16 + 8) = 32 := by
    rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 8) = 32 from rfl]
    exact hL1
  have hA2' : memReadU64 u.mem (sbuf + 8 + 16 + 16) = sbuf + 4 := by
    rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 16) = 40 from rfl]
    exact hA2
  have hL2' : memReadU64 u.mem (sbuf + 8 + 16 + 16 + 8) = 1 := by
    rw [u64_add_assoc, u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + (16 + 8)) = 48 from rfl]
    exact hL2
  have hDec : decodeSignerSeedGroup u.mem (sbuf + 8) 3 =
      some (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) := by
    have hTagB : memReadBytes u.mem sbuf 4 = u32ToLeBytes tagU32 := by
      rw [← hTag]
      exact memReadBytes_4_eq_u32ToLeBytes u.mem sbuf
    have hKeyB : memReadBytes u.mem keySeedPtr 32 = pubkeyToBytes (readPubkey s0 keySeedPtr) := by
      rw [memReadBytes_32_eq_pubkeyToBytes_mem]
      exact congrArg pubkeyToBytes (pk_eq_abv keySeedPtr hSeedLo (by omega) hAbv)
    have hBmpB : memReadBytes u.mem (sbuf + 4) 1 = [bump] := by simp [memReadBytes, hBump]
    simp only [decodeSignerSeedGroup, hA0', hL0', hA1', hL1', hA2', hL2',
      show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((4 : UInt64) != 0) = true by decide, show ((32 : UInt64) != 0) = true by decide,
      show ((1 : UInt64) != 0) = true by decide,
      beq_false_of_ne hSbufNe, beq_false_of_ne hSeedNe, beq_false_of_ne (hNe 4 (by decide)),
      Bool.true_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl,
      show (1 : UInt64).toNat = 1 from rfl, hTagB, hKeyB, hBmpB, List.append_nil, pda3SeedsBytes,
      List.append_assoc]
  have hKeyU : memReadBytes u.mem keyPtr 32 = pubkeyToBytes (readPubkey s0 keyPtr) := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem]
    exact congrArg pubkeyToBytes (pk_eq_abv keyPtr hKeyLo (by omega) hAbv)
  have hOffB : Ed25519.isOffCurveBytes (pubkeyToBytes (readPubkey s0 keyPtr)) = true := by
    unfold Ed25519.isOffCurveBytes
    rw [← ed25519IsOnCurve_eq_isOnCurveBytes]
    exact hOff
  have hHashEq : Sha256.hash (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump ++
      u.callerProgramId ++ pdaMarkerBytes) = pubkeyToBytes (readPubkey s0 keyPtr) := hDer
  constructor
  · simp only [cpiSignerSeedsValidLoop, hS0', hSL', hProgLen,
      show decide ((3 : UInt64) > MAX_PDA_SEEDS) = false by decide,
      show ((3 : UInt64) != 0) = true by decide, beq_false_of_ne (hNe 8 (by decide)),
      show ((32 : Nat) != 32) = false by decide, Bool.true_and, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, show (3 : UInt64).toNat = 3 from rfl, hDec, hHashEq, hOffB, Bool.and_self]
  · unfold cpiSignedBySeeds
    simp only [show ((1 : UInt64) == 0) = false by decide,
      show decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false by decide,
      beq_false_of_ne (hNe 56 (by decide)), Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show (1 : UInt64).toNat = 1 from rfl, cpiSignedBySeedsLoop, hS0', hSL', hProgLen,
      show decide ((3 : UInt64) > MAX_PDA_SEEDS) = false by decide,
      show ((3 : UInt64) != 0) = true by decide, beq_false_of_ne (hNe 8 (by decide)),
      show ((32 : Nat) != 32) = false by decide, Bool.true_and, Bool.or_self,
      show (3 : UInt64).toNat = 3 from rfl, hDec, hHashEq, hOffB, hKeyU,
      beq_self_eq_true, Bool.and_self, Bool.true_or]

/-- Constructive forward execution of compiled 3-seed PDA-signed `CPI.tokenTransferCheckedSigned`
    for ANY callee handler satisfying `TransferCalleeAdmits`. The authority is a fourth account or the source. -/
theorem tokenTransferCheckedSigned_fwd_core_keys
    {tokProg src mint dst pdaAuth : AccountView} {amt : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 : SvmState}
    (geom : TransferAccounts s0 tokProg src mint dst pdaAuth) (keys : TransferKeys s0 src mint dst pdaAuth)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hProgLen : s0.callerProgramId.length = 32)
    (hSrcOwn : accOwner s0 src = accKey s0 tokProg)
    (hDstOwn : accOwner s0 dst = accKey s0 tokProg)
    (hSrcLen : 165 ≤ (s0.readU64 (src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 165 ≤ (s0.readU64 (dst + ABI.accDataLenOffset)).toNat)
    (hDer : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
      pubkeyToBytes (accKey s0 pdaAuth))
    (hOff : ConcreteIsOffCurvePda (accKey s0 pdaAuth))
    (hCallee : TransferCalleeAdmits s0 tokProg src mint dst pdaAuth amt decimals) :
    ∃ sPost, CPI.tokenTransferCheckedSigned tokProg src mint dst pdaAuth amt decimals tagU32
      keySeedPtr bump s0 = .ok () sPost ∧ SplTransferFwdPost s0 sPost src dst amt 448 := by
  have hStackLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have h448 : (448 : UInt64).toNat = 448 := rfl
  let a := s0.stackSp - 104
  have hAToNat : a.toNat = s0.stackSp.toNat - 104 := u64_sub_toNat_noWrap (by omega)
  let s1 := { s0 with stackSp := a }
  obtain ⟨sA0, hSA0Eq⟩ : ∃ sA0 : SvmState, sA0 = writePubkey s1 a ⟨src, mint, dst, pdaAuth⟩ := ⟨_, rfl⟩
  have hS4 := store4_u64_spec (a := a) (v0 := src) (v1 := mint) (v2 := dst) (v3 := pdaAuth) (s := s1) (by omega)
  rw [← hSA0Eq] at hS4
  have ha32 : (a + 32).toNat = a.toNat + 32 := ptr_add 32 32 (by omega)
  have h40 : a + 32 + 8 = a + 40 := by
    rw [u64_add_assoc]
    rfl
  have h88 : a + 32 + 56 = a + 88 := by
    rw [u64_add_assoc]
    rfl
  obtain ⟨sA, hM, hABase, hALink, hATrace, hAPriv, hALens⟩ :
      ∃ sA, mirrorWritePdaSigner3 (a + 32) tagU32 keySeedPtr bump sA0 = .ok (a + 32 + 56) sA ∧
        sA.cpiBaselineMem = sA0.cpiBaselineMem ∧ sA.linkedCalleeProgs = sA0.linkedCalleeProgs ∧
        sA.cpiTrace = sA0.cpiTrace ∧ sA.callerSlotPrivileges = sA0.callerSlotPrivileges ∧
        sA.callerSlots = sA0.callerSlots := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, hASp, hAH, hAC, hATx, hASlot, hPdaBuf, hPdaOut⟩ :=
    mirrorWritePdaSigner3_ok_spec (a + 32) tagU32 keySeedPtr bump sA0 sA (a + 32 + 56) (by omega) hM
  have hSA0Fields : sA0.stackSp = a ∧ sA0.cpiHandler = s0.cpiHandler ∧
      sA0.callerProgramId = s0.callerProgramId ∧ sA0.txDataAllocated = s0.txDataAllocated ∧
      sA0.slot = s0.slot ∧ sA0.cpiBaselineMem = s0.cpiBaselineMem ∧
      sA0.linkedCalleeProgs = s0.linkedCalleeProgs ∧ sA0.cpiTrace = s0.cpiTrace ∧
      sA0.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA0.callerSlots = s0.callerSlots := by
    rw [hSA0Eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hASpA : sA.stackSp = a := hASp.trans hSA0Fields.1
  have hAbvA : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sA.mem x = s0.mem x := fun x hx => by
    have hO1 : ¬ inSpanNat (a + 32) 72 x := fun hin => by
      unfold inSpanNat at hin
      omega
    have hO2 : ¬ inSpanNat a 32 x := fun hin => by
      unfold inSpanNat at hin
      omega
    exact (hPdaOut x hO1).trans (hS4.2.2.2.2 x hO2)
  have hReadA : ∀ off : UInt64, off.toNat + 8 ≤ 32 → sA.readU64 (a + off) = sA0.readU64 (a + off) := by
    intro off hoff
    have h8Nat : (8 : UInt64).toNat = 8 := rfl
    have hAO := u64_add_toNat_noWrap (a := a) (b := off) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x fun hin => by
        have := hx.1
        have := hx.2
        unfold inSpanNat at hin
        omega
  have hA0 : sA.readU64 a = src := by
    have h0 := hReadA 0 (by decide)
    rw [u64_add_0] at h0
    exact h0.trans hS4.1
  have hA1 : sA.readU64 (a + 8) = mint := (hReadA 8 (by decide)).trans hS4.2.1
  have hA2 : sA.readU64 (a + 16) = dst := (hReadA 16 (by decide)).trans hS4.2.2.1
  have hA3 : sA.readU64 (a + 24) = pdaAuth := (hReadA 24 (by decide)).trans hS4.2.2.2.1
  have h88Nat : (88 : UInt64).toNat = 88 := rfl
  have hSignersNz : a + 88 ≠ 0 := buf_add_ne_zero (by omega) (by omega)
  have hA344Nat : (a - 344).toNat = s0.stackSp.toNat - 448 := by
    rw [u64_sub_toNat_noWrap (by omega), hAToNat]
    omega
  have hSpEq : s0.stackSp - (sA.stackSp - 344) = 448 := by
    rw [hASpA]
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), hA344Nat, h448]
    omega
  have hSpSub : s0.stackSp - (s0.stackSp - (sA.stackSp - 344)) = sA.stackSp - 344 := by
    rw [hSpEq, hASpA]
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), hA344Nat, h448]
  have hSeeds : ∀ u, CpiScratchFrame (sA.stackSp - 344) sA.stackSp sA u →
      let L := metasFirstLayout (sA.stackSp - 344)
        [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (pdaAuth, 0, 1)]
        [src, mint, dst, pdaAuth] (a + 88) (if (a + 88) == 0 then 0 else 1)
      cpiSignerSeedsValid u.mem (L.call.inv u) = true ∧
      (accCallerSigner s0 pdaAuth = true ∨
        cpiSignedBySeeds u.mem u.callerProgramId pdaAuth.keyPtr (a + 88)
          (if (a + 88) == 0 then 0 else 1) = true) := by
    intro u scU
    have hBeqF : ((a + 88) == 0) = false := beq_false_of_ne hSignersNz
    have hUAbvA : ∀ x : UInt64, a.toNat ≤ x.toNat → u.mem x = sA.mem x := fun x hx =>
      scU.outside x (by
        rw [hASpA]
        omega)
    have hRange : ∀ x : UInt64, inSpanNat (a + 32) 72 x → u.mem x = sA.mem x := fun x hx =>
      hUAbvA x (by
        unfold inSpanNat at hx
        omega)
    have hBufU : Pda3BufAt u (a + 32) tagU32 keySeedPtr bump := by
      rcases hPdaBuf with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
      have hRd64 : ∀ c : UInt64, c.toNat + 8 ≤ 72 →
          memReadU64 u.mem (a + 32 + c) = memReadU64 sA.mem (a + 32 + c) := fun c hc => by
        have hC := u64_add_toNat_noWrap (a := a + 32) (b := c) (by omega)
        exact Token2022Cpi.read_congr fun k hk => by
          have hCK := u64_add_toNat_noWrap (a := a + 32 + c) (b := k) (by omega)
          exact hRange _ ⟨by omega, by omega⟩
      have hRd32 : memReadU32 u.mem (a + 32) = memReadU32 sA.mem (a + 32) := by
        unfold memReadU32
        have hB : ∀ k : UInt64, k.toNat < 4 → u.mem (a + 32 + k) = sA.mem (a + 32 + k) := fun k hk => by
          have hK := u64_add_toNat_noWrap (a := a + 32) (b := k) (by omega)
          exact hRange _ ⟨by omega, by omega⟩
        have h0 := hB 0 (by decide)
        rw [u64_add_0] at h0
        rw [h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]
      have h4Nat : (4 : UInt64).toNat = 4 := rfl
      have h4 := u64_add_toNat_noWrap (a := a + 32) (b := 4) (by omega)
      refine ⟨hRd32.trans p1, (hRange (a + 32 + 4) ⟨by omega, by omega⟩).trans p2,
        (hRd64 8 (by decide)).trans p3, (hRd64 16 (by decide)).trans p4,
        (hRd64 24 (by decide)).trans p5, (hRd64 32 (by decide)).trans p6,
        (hRd64 40 (by decide)).trans p7, (hRd64 48 (by decide)).trans p8,
        (hRd64 56 (by decide)).trans p9, (hRd64 64 (by decide)).trans p10⟩
    have hUAbv0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x := fun x hx =>
      (hUAbvA x (by omega)).trans (hAbvA x (by omega))
    have hUC : u.callerProgramId = s0.callerProgramId := scU.caller.trans (hAC.trans hSA0Fields.2.2.1)
    have hAuth1 := geom.authOk.1
    have hAuth2 := geom.authOk.2
    have hAuthKeyLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr pdaAuth).toNat := by
      rw [keyPtr_toNat_of_lt (by omega)]
      omega
    have hAuthKeyNW : (AccountView.keyPtr pdaAuth).toNat + 32 < 2 ^ 64 := by
      rw [keyPtr_toNat_of_lt (by omega)]
      omega
    obtain ⟨hValidLoop, hSigned⟩ := pda3_buf_fwd_signed (u := u) (s0 := s0) (sbuf := a + 32)
      (keySeedPtr := keySeedPtr) (keyPtr := AccountView.keyPtr pdaAuth) (by omega) (by omega)
      hSeedLo hSeedNW hAuthKeyLo hAuthKeyNW hUAbv0 (hUC ▸ hProgLen) hBufU (hUC ▸ hDer) hOff
    rw [h88] at hValidLoop hSigned
    refine ⟨?_, Or.inr (by simpa [hBeqF] using hSigned)⟩
    unfold cpiSignerSeedsValid
    simp only [metasFirstLayout, CpiBufLayout.call, CpiCallArgs.inv, decodeCpiInvocation, hBeqF,
      Bool.false_eq_true, ↓reduceIte, show ((1 : UInt64) == 0) = false by decide,
      show decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false by decide,
      Bool.or_self, show (1 : UInt64).toNat = 1 from rfl]
    exact hValidLoop
  have hALo : 345 ≤ sA.stackSp.toNat := by
    rw [hASpA]
    omega
  have hAHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hASpA]
    omega
  obtain ⟨sPost, hExec, hPost⟩ := mirrorExecTransferChecked_fwd_keys (s0 := s0) (sA := sA) (accs4Ptr := a)
    (signersPtr := a + 88) geom keys (hAH.trans hSA0Fields.2.1) (hAC.trans hSA0Fields.2.2.1)
    (hAPriv.trans hSA0Fields.2.2.2.2.2.2.2.2.1) (hASlot.trans hSA0Fields.2.2.2.2.1)
    (hATx.trans hSA0Fields.2.2.2.1) (hABase.trans hSA0Fields.2.2.2.2.2.1)
    (hALink.trans hSA0Fields.2.2.2.2.2.2.1) (hATrace.trans hSA0Fields.2.2.2.2.2.2.2.1)
    (hALens.trans hSA0Fields.2.2.2.2.2.2.2.2.2) hALo hAHi hAbvA hA0 hA1 hA2 hA3
    hSrcOwn hDstOwn hSrcLen hDstLen hSpSub hSeeds hCallee
  have hDef : CPI.tokenTransferCheckedSigned tokProg src mint dst pdaAuth amt decimals tagU32
      keySeedPtr bump s0 = mirrorExecTransferChecked tokProg a amt decimals (a + 88) sA := by
    have hAl104 : ((104 : UInt64) + 7 &&& 18446744073709551608) = 104 := by decide
    have hAlloc : stackAlloc 104 s0 = .ok a s1 := by
      unfold stackAlloc rawStackAlloc
      rw [hAl104]
    have hW0 : storeU64 a 0 src s1 = .ok () (s1.writeU64 a src) := by
      simp only [storeU64, rawStoreU64, u64_add_0]
    have hW1 : storeU64 a 8 mint (s1.writeU64 a src) = .ok () ((s1.writeU64 a src).writeU64 (a + 8) mint) := rfl
    have hW2 : storeU64 a 16 dst ((s1.writeU64 a src).writeU64 (a + 8) mint) =
        .ok () (((s1.writeU64 a src).writeU64 (a + 8) mint).writeU64 (a + 16) dst) := rfl
    have hW3 : storeU64 a 24 pdaAuth (((s1.writeU64 a src).writeU64 (a + 8) mint).writeU64 (a + 16) dst) =
        .ok () sA0 := by
      rw [hSA0Eq]
      rfl
    have hEq : CPI.tokenTransferCheckedSigned tokProg src mint dst pdaAuth amt decimals tagU32
        keySeedPtr bump = (do
          let sbuf ← stackAlloc 104
          storeU64 sbuf 0 src
          storeU64 sbuf 8 mint
          storeU64 sbuf 16 dst
          storeU64 sbuf 24 pdaAuth
          storeU32 (sbuf + 32) 0 tagU32
          storeU8 (sbuf + 32) 4 bump
          storeU64 (sbuf + 40) 0 (sbuf + 32)
          storeU64 (sbuf + 40) 8 4
          storeU64 (sbuf + 40) 16 keySeedPtr
          storeU64 (sbuf + 40) 24 32
          storeU64 (sbuf + 40) 32 (sbuf + 32 + 4)
          storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40)
          storeU64 (sbuf + 88) 8 3
          mirrorExecTransferChecked tokProg sbuf amt decimals (sbuf + 88)) := rfl
    rw [hEq, bind_step_eq hAlloc, bind_step_eq hW0, bind_step_eq hW1, bind_step_eq hW2, bind_step_eq hW3]
    have hTailEq : (do
        storeU32 (a + 32) 0 tagU32
        storeU8 (a + 32) 4 bump
        storeU64 (a + 40) 0 (a + 32)
        storeU64 (a + 40) 8 4
        storeU64 (a + 40) 16 keySeedPtr
        storeU64 (a + 40) 24 32
        storeU64 (a + 40) 32 (a + 32 + 4)
        storeU64 (a + 40) 40 1
        storeU64 (a + 88) 0 (a + 40)
        storeU64 (a + 88) 8 3
        mirrorExecTransferChecked tokProg a amt decimals (a + 88)) sA0 =
        (mirrorWritePdaSigner3 (a + 32) tagU32 keySeedPtr bump >>= fun _ =>
          mirrorExecTransferChecked tokProg a amt decimals (a + 88)) sA0 := by
      simp only [mirrorWritePdaSigner3, h40, h88, bind_assoc, pure_bind]
    rw [hTailEq, bind_step_eq hM]
  rw [hSpEq] at hPost
  exact ⟨sPost, hDef.trans hExec, hPost⟩

/-- Constructive forward execution of compiled 3-seed PDA-signed `CPI.tokenTransferCheckedSigned`
    for ANY callee handler satisfying `TransferCalleeAdmits`, with four different accounts. -/
theorem tokenTransferCheckedSigned_fwd_core
    {tokProg src mint dst pdaAuth : AccountView} {amt : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 : SvmState}
    (geom : TransferViewsGeom s0 tokProg src mint dst pdaAuth)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hProgLen : s0.callerProgramId.length = 32)
    (hSrcOwn : accOwner s0 src = accKey s0 tokProg)
    (hDstOwn : accOwner s0 dst = accKey s0 tokProg)
    (hSrcLen : 165 ≤ (s0.readU64 (src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 165 ≤ (s0.readU64 (dst + ABI.accDataLenOffset)).toNat)
    (hDer : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
      pubkeyToBytes (accKey s0 pdaAuth))
    (hOff : ConcreteIsOffCurvePda (accKey s0 pdaAuth))
    (hCallee : TransferCalleeAdmits s0 tokProg src mint dst pdaAuth amt decimals) :
    ∃ sPost, CPI.tokenTransferCheckedSigned tokProg src mint dst pdaAuth amt decimals tagU32
      keySeedPtr bump s0 = .ok () sPost ∧ SplTransferFwdPost s0 sPost src dst amt 448 :=
  tokenTransferCheckedSigned_fwd_core_keys geom.toTransferAccounts (.separate geom.nodup)
    hSpLo hSpHi hSeedLo hSeedNW hProgLen hSrcOwn hDstOwn hSrcLen hDstLen hDer hOff hCallee

end LeanSVM.Verify.DslSplForward
