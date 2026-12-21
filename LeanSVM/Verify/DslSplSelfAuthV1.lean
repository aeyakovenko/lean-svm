import LeanSVM.Verify.DslSplSelfAuthCore

/-!
Self-authority (`auth = src`) unsigned/PDA-signed forward `TransferChecked` core and classic
SPL Token v1 callee admits (no `srcNoDel`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplSelfAuth

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiInvokeAuto.CpiMarshalForward
open LeanSVM.Verify.Token2022Cpi LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward TxCommitFrame

private theorem store4_accs_selfAuth (tokProg src mint dst : AccountView)
    (amt : UInt64) (decimals : UInt8) (s0 : SvmState) :
    ∃ a sA, a = s0.stackSp - 32 ∧ sA = writePubkey { s0 with stackSp := a } a ⟨src, mint, dst, src⟩ ∧
      CPI.tokenTransferChecked tokProg src mint dst src amt decimals s0 =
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
  have hW3 : storeU64 a 24 src (((s1.writeU64 a src).writeU64 (a + 8) mint).writeU64 (a + 16) dst) =
      .ok () (writePubkey s1 a ⟨src, mint, dst, src⟩) := rfl
  refine ⟨a, writePubkey s1 a ⟨src, mint, dst, src⟩, rfl, rfl, ?_⟩
  have hEq : CPI.tokenTransferChecked tokProg src mint dst src amt decimals =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 src
        storeU64 accs4 8 mint
        storeU64 accs4 16 dst
        storeU64 accs4 24 src
        mirrorExecTransferChecked tokProg accs4 amt decimals 0) := rfl
  rw [hEq, bind_step_eq hAlloc, bind_step_eq hW0, bind_step_eq hW1, bind_step_eq hW2, bind_step_eq hW3]

/-- Constructive forward execution of unsigned `CPI.tokenTransferChecked` for self-authority (`auth = src`). -/
theorem tokenTransferChecked_selfAuth_fwd_core
    {tokProg src mint dst : AccountView} {amt : UInt64} {decimals : UInt8} {s0 : SvmState}
    (geom : TransferViewsGeomSelfAuth s0 tokProg src mint dst)
    (hSpLo : 377 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSrcOwn : accOwner s0 src = accKey s0 tokProg)
    (hDstOwn : accOwner s0 dst = accKey s0 tokProg)
    (hSrcLen : 165 ≤ (s0.readU64 (src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 165 ≤ (s0.readU64 (dst + ABI.accDataLenOffset)).toNat)
    (hAuthSig : accCallerSigner s0 src = true)
    (hCallee : TransferCalleeAdmits s0 tokProg src mint dst src amt decimals) :
    ∃ sPost, CPI.tokenTransferChecked tokProg src mint dst src amt decimals s0 = .ok () sPost ∧
      SplTransferFwdPost s0 sPost src dst amt 376 := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have h376 : (376 : UInt64).toNat = 376 := rfl
  obtain ⟨a, sA, haEq, hsAEq, hDef⟩ := store4_accs_selfAuth tokProg src mint dst amt decimals s0
  have hAToNat : a.toNat = s0.stackSp.toNat - 32 := haEq ▸ u64_sub_toNat_noWrap (by omega)
  have hS4 := store4_u64_spec (a := a) (v0 := src) (v1 := mint) (v2 := dst) (v3 := src)
    (s := { s0 with stackSp := a }) (by omega)
  rw [← hsAEq] at hS4
  have hSAFields : sA.stackSp = a ∧ sA.cpiHandler = s0.cpiHandler ∧
      sA.callerProgramId = s0.callerProgramId ∧ sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA.slot = s0.slot ∧ sA.txDataAllocated = s0.txDataAllocated ∧
      sA.cpiBaselineMem = s0.cpiBaselineMem ∧ sA.linkedCalleeProgs = s0.linkedCalleeProgs ∧
      sA.cpiTrace = s0.cpiTrace ∧ sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens := by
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
  obtain ⟨sPost, hExec, hPost⟩ := mirrorExecTransferChecked_selfAuth_fwd (s0 := s0) (sA := sA)
    (accs4Ptr := a) (signersPtr := 0) geom hSAFields.2.1 hSAFields.2.2.1 hSAFields.2.2.2.1
    hSAFields.2.2.2.2.1 hSAFields.2.2.2.2.2.1 hSAFields.2.2.2.2.2.2.1 hSAFields.2.2.2.2.2.2.2.1
    hSAFields.2.2.2.2.2.2.2.2.1 hSAFields.2.2.2.2.2.2.2.2.2 (by
      rw [hSAFields.1]
      omega)
    (by
      rw [hSAFields.1]
      omega) hAbvA hS4.1 hS4.2.1 hS4.2.2.1 hS4.2.2.2.1 hSrcOwn hDstOwn
    hSrcLen hDstLen hSpSub (fun _ _ => ⟨rfl, Or.inl hAuthSig⟩) hCallee
  rw [hSpEq] at hPost
  exact ⟨sPost, hDef.trans hExec, hPost⟩

/-- Constructive forward execution of 3-seed PDA-signed `CPI.tokenTransferCheckedSigned`
    for self-authority (`auth = src`). -/
theorem tokenTransferCheckedSigned_selfAuth_fwd_core
    {tokProg src mint dst : AccountView} {amt : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 : SvmState}
    (geom : TransferViewsGeomSelfAuth s0 tokProg src mint dst)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hProgLen : s0.callerProgramId.length = 32)
    (hSrcOwn : accOwner s0 src = accKey s0 tokProg)
    (hDstOwn : accOwner s0 dst = accKey s0 tokProg)
    (hSrcLen : 165 ≤ (s0.readU64 (src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 165 ≤ (s0.readU64 (dst + ABI.accDataLenOffset)).toNat)
    (hDer : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
      pubkeyToBytes (accKey s0 src))
    (hOff : ConcreteIsOffCurvePda (accKey s0 src))
    (hCallee : TransferCalleeAdmits s0 tokProg src mint dst src amt decimals) :
    ∃ sPost, CPI.tokenTransferCheckedSigned tokProg src mint dst src amt decimals tagU32
      keySeedPtr bump s0 = .ok () sPost ∧ SplTransferFwdPost s0 sPost src dst amt 448 := by
  have hStackLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have h448 : (448 : UInt64).toNat = 448 := rfl
  let a := s0.stackSp - 104
  have hAToNat : a.toNat = s0.stackSp.toNat - 104 := u64_sub_toNat_noWrap (by omega)
  let s1 := { s0 with stackSp := a }
  obtain ⟨sA0, hSA0Eq⟩ : ∃ sA0 : SvmState, sA0 = writePubkey s1 a ⟨src, mint, dst, src⟩ := ⟨_, rfl⟩
  have hS4 := store4_u64_spec (a := a) (v0 := src) (v1 := mint) (v2 := dst) (v3 := src) (s := s1) (by omega)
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
        sA.callerSlotOrigDataLens = sA0.callerSlotOrigDataLens := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, hASp, hAH, hAC, hATx, hASlot, hPdaBuf, hPdaOut⟩ :=
    mirrorWritePdaSigner3_ok_spec (a + 32) tagU32 keySeedPtr bump sA0 sA (a + 32 + 56) (by omega) hM
  have hSA0Fields : sA0.stackSp = a ∧ sA0.cpiHandler = s0.cpiHandler ∧
      sA0.callerProgramId = s0.callerProgramId ∧ sA0.txDataAllocated = s0.txDataAllocated ∧
      sA0.slot = s0.slot ∧ sA0.cpiBaselineMem = s0.cpiBaselineMem ∧
      sA0.linkedCalleeProgs = s0.linkedCalleeProgs ∧ sA0.cpiTrace = s0.cpiTrace ∧
      sA0.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA0.callerSlotOrigDataLens = s0.callerSlotOrigDataLens := by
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
  have hA3 : sA.readU64 (a + 24) = src := (hReadA 24 (by decide)).trans hS4.2.2.2.1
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
        [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (src, 0, 1)]
        [src, mint, dst, src] (a + 88) (if (a + 88) == 0 then 0 else 1)
      cpiSignerSeedsValid u.mem (L.call.inv u) = true ∧
      (accCallerSigner s0 src = true ∨
        cpiSignedBySeeds u.mem u.callerProgramId src.keyPtr (a + 88)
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
    have hSrcK := accPtr_key_bounds geom.srcOk
    obtain ⟨hValidLoop, hSigned⟩ := pda3_buf_fwd_signed (u := u) (s0 := s0) (sbuf := a + 32)
      (keySeedPtr := keySeedPtr) (keyPtr := AccountView.keyPtr src) (by omega) (by omega)
      hSeedLo hSeedNW hSrcK.1 hSrcK.2 hUAbv0 (hUC ▸ hProgLen) hBufU (hUC ▸ hDer) hOff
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
  obtain ⟨sPost, hExec, hPost⟩ := mirrorExecTransferChecked_selfAuth_fwd (s0 := s0) (sA := sA)
    (accs4Ptr := a) (signersPtr := a + 88) geom (hAH.trans hSA0Fields.2.1)
    (hAC.trans hSA0Fields.2.2.1) (hAPriv.trans hSA0Fields.2.2.2.2.2.2.2.2.1)
    (hASlot.trans hSA0Fields.2.2.2.2.1) (hATx.trans hSA0Fields.2.2.2.1)
    (hABase.trans hSA0Fields.2.2.2.2.2.1) (hALink.trans hSA0Fields.2.2.2.2.2.2.1)
    (hATrace.trans hSA0Fields.2.2.2.2.2.2.2.1) (hALens.trans hSA0Fields.2.2.2.2.2.2.2.2.2)
    hALo hAHi hAbvA hA0 hA1 hA2 hA3 hSrcOwn hDstOwn hSrcLen hDstLen hSpSub hSeeds hCallee
  have hDef : CPI.tokenTransferCheckedSigned tokProg src mint dst src amt decimals tagU32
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
    have hW3 : storeU64 a 24 src (((s1.writeU64 a src).writeU64 (a + 8) mint).writeU64 (a + 16) dst) =
        .ok () sA0 := by
      rw [hSA0Eq]
      rfl
    have hEq : CPI.tokenTransferCheckedSigned tokProg src mint dst src amt decimals tagU32
        keySeedPtr bump = (do
          let sbuf ← stackAlloc 104
          storeU64 sbuf 0 src
          storeU64 sbuf 8 mint
          storeU64 sbuf 16 dst
          storeU64 sbuf 24 src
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

/-! ### 3. Self-Authority SPL Token v1 & Token-2022 170B ATA Callee Admits (No `srcNoDel`!) -/

/-- Semantic preconditions for classic SPL Token v1 self-authority (`auth = src`) `TransferChecked`.
    Drops `srcNoDel`: allows any delegate as long as `delegate ≠ src.key`. -/
structure SplV1SelfAuthPre (s0 : SvmState) (tokProg src mint dst : AccountView)
    (amt : UInt64) (decimals : UInt8) : Prop where
  tokKey        : accKey s0 tokProg = splTokenProgId
  srcOwn        : accOwner s0 src = splTokenProgId
  dstOwn        : accOwner s0 dst = splTokenProgId
  mintOwn       : accOwner s0 mint = splTokenProgId
  srcLen        : s0.readU64 (src + ABI.accDataLenOffset) = 165
  dstLen        : s0.readU64 (dst + ABI.accDataLenOffset) = 165
  mintLen       : s0.readU64 (mint + ABI.accDataLenOffset) = 82
  mintSpan      : (AccountView.dataPtr mint).toNat + 82 < 2 ^ 64
  mintInit      : s0.mem (AccountView.dataPtr mint + 45) = 1
  mintDec       : s0.mem (AccountView.dataPtr mint + 44) = decimals
  srcState      : s0.mem (AccountView.dataPtr src + 108) = 1
  dstState      : s0.mem (AccountView.dataPtr dst + 108) = 1
  srcNotNative  : s0.readU32 (AccountView.dataPtr src + 109) = 0
  dstNotNative  : s0.readU32 (AccountView.dataPtr dst + 109) = 0
  srcMint       : readPubkey s0 (AccountView.dataPtr src) = accKey s0 mint
  dstMint       : readPubkey s0 (AccountView.dataPtr dst) = accKey s0 mint
  srcSelfAuth   : readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 src
  srcNotDelAuth : s0.readU32 (AccountView.dataPtr src + 72) = 1 →
    readPubkey s0 (AccountView.dataPtr src + 76) ≠ accKey s0 src
  balLe         : amt.toNat ≤ (splBalance s0 src).toNat
  noOv          : (splBalance s0 dst).toNat + amt.toNat < 2 ^ 64
  disjBal       : apart (AccountView.dataPtr src + 64) 8 (AccountView.dataPtr dst + 64) 8

private theorem resolveDefaultCpiInfos_selfAuth_4 {u s0 : SvmState} {inv : CpiInvocation}
    {src mint dst : AccountView} {buf : Ptr}
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hMPtr : inv.metasPtr = buf + 40) (hMLen : inv.metasLen = 4)
    (hInfos : inv.infos = expectedCpiInfosList s0 (buf + 104) [src, mint, dst, src])
    (hMetas : decodeCpiMetas u.mem inv.metasPtr 4 =
      expectedCpiMetasList [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (src, 0, 1)])
    (hSrcOk : AccPtrOk src) (hMintOk : AccPtrOk mint) (hDstOk : AccPtrOk dst)
    (hNd3 : ([src, mint, dst].map (accKey s0)).Nodup)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    resolveDefaultCpiInfos u.mem inv =
      some [expectedCpiInfo s0 (buf + 104) src,
            expectedCpiInfo s0 (buf + 104 + 56) mint,
            expectedCpiInfo s0 (buf + 104 + 56 + 56) dst,
            expectedCpiInfo s0 (buf + 104) src] := by
  have hStackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hMNz : (inv.metasPtr == 0) = false := by
    rw [hMPtr]
    exact decide_eq_false (buf_add_ne_zero hBufPos (by omega))
  have hEq : ∀ a b, AccPtrOk a → AccPtrOk b →
      memEq32 u.mem (AccountView.keyPtr a) (AccountView.keyPtr b) =
        decide (accKey s0 a = accKey s0 b) := fun a b ha hb =>
    memEq32_of_above (accPtr_key_bounds ha).1 (accPtr_key_bounds ha).2
      (accPtr_key_bounds hb).1 (accPtr_key_bounds hb).2 hAbv
  obtain ⟨h01, h02, h12⟩ := nodup3_ne hNd3
  unfold resolveDefaultCpiInfos
  rw [hMLen, hMNz, show (4 : UInt64).toNat = 4 from rfl, hMetas, hInfos]
  simp only [show ((4 : UInt64) != 0) = true by decide,
    show decide ((4 : UInt64) > 255) = false by decide,
    Bool.true_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    expectedCpiMetasList, expectedCpiMeta, expectedCpiInfosList, expectedCpiInfo,
    resolveCpiMetaInfos, List.find?,
    hEq src src hSrcOk hSrcOk, hEq src mint hSrcOk hMintOk, hEq src dst hSrcOk hDstOk,
    hEq mint mint hMintOk hMintOk, hEq mint dst hMintOk hDstOk, hEq dst dst hDstOk hDstOk,
    decide_true, decide_eq_false h01, decide_eq_false h02, decide_eq_false h12]

theorem not_matching_delegate {u s0 : SvmState} {src : AccountView}
    (hSrcD : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr src).toNat ∧
      (AccountView.dataPtr src).toNat + 165 < 2 ^ 64)
    (hSrcK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr src).toNat ∧
      (AccountView.keyPtr src).toNat + 32 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (hNotDel : s0.readU32 (AccountView.dataPtr src + 72) = 1 →
      readPubkey s0 (AccountView.dataPtr src + 76) ≠ accKey s0 src) :
    (memReadU32 u.mem (AccountView.dataPtr src + 72) == 1 &&
      memEq32 u.mem (AccountView.dataPtr src + 76) (AccountView.keyPtr src)) = false := by
  have h72 : memReadU32 u.mem (AccountView.dataPtr src + 72) = s0.readU32 (AccountView.dataPtr src + 72) :=
    memReadU32_add_eq_of_above (k := 72) rfl hSrcD.1 (by omega) hAbv
  rw [h72]
  by_cases h1 : s0.readU32 (AccountView.dataPtr src + 72) = 1
  · have h76 := u64_add_k_toNat (p := AccountView.dataPtr src) (c := 76) (k := 76) rfl (by omega)
    rw [h1, beq_self_eq_true, Bool.true_and,
      memEq32_of_above (by omega) (by omega) hSrcK.1 hSrcK.2 hAbv]
    exact decide_eq_false (hNotDel h1)
  · rw [beq_false_of_ne h1, Bool.false_and]

/-- Classic SPL Token v1 self-authority (`auth = src`) callee obligation under `defaultCpiHandler`
    OR `token2022CpiHandler` (no `srcNoDel` required!). -/
theorem splV1_selfAuth_callee_admits {s0 : SvmState} {tokProg src mint dst : AccountView}
    {amt : UInt64} {decimals : UInt8}
    (hHand : s0.cpiHandler = defaultCpiHandler ∨ s0.cpiHandler = token2022CpiHandler)
    (geom : TransferViewsGeomSelfAuth s0 tokProg src mint dst)
    (pre : SplV1SelfAuthPre s0 tokProg src mint dst amt decimals) :
    TransferCalleeAdmits s0 tokProg src mint dst src amt decimals := by
  intro u buf signersPtr entries views sgCount L inv hBufHi hBufPos hAbv hCaller hPriv
    hProgPtr hMPtr hMLen hDPtr hDLen hInfos hMetas hOp hAmtU hDecU _ _ hAuth
  have hProgV1 : isSplTokenV1Inv u.mem inv :=
    isProgInv_of_above geom.tokOk hProgPtr pre.tokKey hAbv
  have hHandEq : s0.cpiHandler u.mem inv = defaultCpiHandler u.mem inv := by
    rcases hHand with hD | h22
    · rw [hD]
    · rw [h22]
      apply token2022CpiHandler_agree_default
      intro hT22
      exact (Token2022Cpi.distinctPrograms hT22).1 hProgV1
  have hSrcSpan : (AccountView.dataPtr src).toNat + 165 < 2 ^ 64 := by
    have hS := geom.srcSpan
    rw [pre.srcLen] at hS
    have : (165 : UInt64).toNat = 165 := rfl
    omega
  have hDstSpan : (AccountView.dataPtr dst).toNat + 165 < 2 ^ 64 := by
    have hD := geom.dstSpan
    rw [pre.dstLen] at hD
    have : (165 : UInt64).toNat = 165 := rfl
    omega
  have hSrcD := accPtr_data_bounds geom.srcOk hSrcSpan
  have hDstD := accPtr_data_bounds geom.dstOk hDstSpan
  have hMintD := accPtr_data_bounds geom.mintOk pre.mintSpan
  have hTokK := accPtr_key_bounds geom.tokOk
  have hSrcK := accPtr_key_bounds geom.srcOk
  have hDstK := accPtr_key_bounds geom.dstOk
  have hMintK := accPtr_key_bounds geom.mintOk
  have hSrcO := accPtr_owner_bounds geom.srcOk
  have hDstO := accPtr_owner_bounds geom.dstOk
  have hMintO := accPtr_owner_bounds geom.mintOk
  have hInvPriv : inv.callerSlotPrivileges = s0.callerSlotPrivileges := hPriv
  have hInvCaller : inv.callerProgramId = u.callerProgramId := rfl
  have hInvSeeds : inv.seedsPtr = signersPtr ∧ inv.seedsLen = sgCount := ⟨rfl, rfl⟩
  have hRes := resolveDefaultCpiInfos_selfAuth_4 hBufPos hBufHi hMPtr hMLen hInfos hMetas
    geom.srcOk geom.mintOk geom.dstOk geom.nodup3 hAbv
  have hW0 := cpiCalleeIsWritable_4 (ip := buf + 104) hBufPos hBufHi hMPtr hMLen hMetas hInvPriv
    geom.srcOk geom.srcWr hAbv (Or.inl ⟨rfl, rfl⟩)
  have hW2 := cpiCalleeIsWritable_4 (ip := buf + 104 + 56 + 56) hBufPos hBufHi hMPtr hMLen hMetas
    hInvPriv geom.dstOk geom.dstWr hAbv (Or.inr ⟨rfl, rfl⟩)
  have hS3 := cpiCalleeIsSigner_4_3 (ip := buf + 104) hBufPos hBufHi hMPtr hMLen
    hMetas hInvPriv geom.srcOk (by rwa [hInvCaller, hInvSeeds.1, hInvSeeds.2]) hAbv
  have hOp' : u.mem inv.dataPtr = 12 := hDPtr ▸ hOp
  have hAmt' : memReadU64 u.mem (inv.dataPtr + 1) = amt := by
    rw [hDPtr, u64_add_assoc, show (328 : UInt64) + 1 = 329 from rfl]
    exact hAmtU
  have hDec' : u.mem (inv.dataPtr + 9) = decimals := by
    rw [hDPtr, u64_add_assoc, show (328 : UInt64) + 9 = 337 from rfl]
    exact hDecU
  have hSrc64 := u64_add_k_toNat (p := AccountView.dataPtr src) (c := 64) (k := 64) rfl (by omega)
  have hDst64 := u64_add_k_toNat (p := AccountView.dataPtr dst) (c := 64) (k := 64) rfl (by omega)
  have hSrc32 := u64_add_k_toNat (p := AccountView.dataPtr src) (c := 32) (k := 32) rfl (by omega)
  have hSrcBalU : memReadU64 u.mem (AccountView.dataPtr src + 64) = splBalance s0 src :=
    memReadU64_add_eq_of_above (k := 64) rfl hSrcD.1 (by omega) hAbv
  have hDstBalU : memReadU64 u.mem (AccountView.dataPtr dst + 64) = splBalance s0 dst :=
    memReadU64_add_eq_of_above (k := 64) rfl hDstD.1 (by omega) hAbv
  have hSrcNeDst : accKey s0 src ≠ accKey s0 dst := (nodup3_ne geom.nodup3).2.1
  have hLen10 : inv.dataLen ≥ 10 := by
    rw [hDLen]
    decide
  have hSO : memEq32 u.mem (AccountView.ownerPtr src) inv.progKeyPtr = true := by
    rw [hProgPtr, memEq32_of_above hSrcO.1 hSrcO.2 hTokK.1 hTokK.2 hAbv]
    exact decide_eq_true (pre.srcOwn.trans pre.tokKey.symm)
  have hMO : memEq32 u.mem (AccountView.ownerPtr mint) inv.progKeyPtr = true := by
    rw [hProgPtr, memEq32_of_above hMintO.1 hMintO.2 hTokK.1 hTokK.2 hAbv]
    exact decide_eq_true (pre.mintOwn.trans pre.tokKey.symm)
  have hDO : memEq32 u.mem (AccountView.ownerPtr dst) inv.progKeyPtr = true := by
    rw [hProgPtr, memEq32_of_above hDstO.1 hDstO.2 hTokK.1 hTokK.2 hAbv]
    exact decide_eq_true (pre.dstOwn.trans pre.tokKey.symm)
  have hMI : u.mem (AccountView.dataPtr mint + 45) = 1 :=
    (mem_add_eq_of_above (k := 45) rfl hMintD.1 (by omega) hAbv).trans pre.mintInit
  have hMD : u.mem (AccountView.dataPtr mint + 44) = u.mem (inv.dataPtr + 9) := by
    rw [hDec']
    exact (mem_add_eq_of_above (k := 44) rfl hMintD.1 (by omega) hAbv).trans pre.mintDec
  have hSSt : u.mem (AccountView.dataPtr src + 108) = 1 :=
    (mem_add_eq_of_above (k := 108) rfl hSrcD.1 (by omega) hAbv).trans pre.srcState
  have hDSt : u.mem (AccountView.dataPtr dst + 108) = 1 :=
    (mem_add_eq_of_above (k := 108) rfl hDstD.1 (by omega) hAbv).trans pre.dstState
  have hSM : memEq32 u.mem (AccountView.dataPtr src) (AccountView.keyPtr mint) = true := by
    rw [memEq32_of_above hSrcD.1 (by omega) hMintK.1 hMintK.2 hAbv]
    exact decide_eq_true pre.srcMint
  have hSDM : memEq32 u.mem (AccountView.dataPtr src) (AccountView.dataPtr dst) = true := by
    rw [memEq32_of_above hSrcD.1 (by omega) hDstD.1 (by omega) hAbv]
    exact decide_eq_true (pre.srcMint.trans pre.dstMint.symm)
  have hSNN : memReadU32 u.mem (AccountView.dataPtr src + 109) = 0 :=
    (memReadU32_add_eq_of_above (k := 109) rfl hSrcD.1 (by omega) hAbv).trans pre.srcNotNative
  have hDNN : memReadU32 u.mem (AccountView.dataPtr dst + 109) = 0 :=
    (memReadU32_add_eq_of_above (k := 109) rfl hDstD.1 (by omega) hAbv).trans pre.dstNotNative
  have hAO : memEq32 u.mem (AccountView.dataPtr src + 32) (AccountView.keyPtr src) = true := by
    rw [memEq32_of_above (by omega) (by omega) hSrcK.1 hSrcK.2 hAbv]
    exact decide_eq_true pre.srcSelfAuth
  have hNoDel := not_matching_delegate hSrcD hSrcK hAbv pre.srcNotDelAuth
  have hNSelf : memEq32 u.mem (AccountView.keyPtr src) (AccountView.keyPtr dst) = false := by
    rw [memEq32_of_above hSrcK.1 hSrcK.2 hDstK.1 hDstK.2 hAbv]
    exact decide_eq_false hSrcNeDst
  have hDisj8 : spansDisjoint (AccountView.dataPtr src + 64) 8 (AccountView.dataPtr dst + 64) 8 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAp := pre.disjBal
    unfold apart at hAp
    unfold spansDisjoint
    omega
  have hSrc64NW : (AccountView.dataPtr src + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have hDst64NW : (AccountView.dataPtr dst + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have hBalU : (memReadU64 u.mem (inv.dataPtr + 1)).toNat ≤
      (memReadU64 u.mem (AccountView.dataPtr src + 64)).toNat := by
    rw [hAmt', hSrcBalU]
    exact pre.balLe
  have hNoOvU : (memReadU64 u.mem (AccountView.dataPtr dst + 64)).toNat +
      (memReadU64 u.mem (inv.dataPtr + 1)).toNat < 2 ^ 64 := by
    rw [hAmt', hDstBalU]
    exact pre.noOv
  have hSucc := defaultCpiHandler_splTransferChecked_succeeds u.mem inv
    (expectedCpiInfo s0 (buf + 104) src)
    (expectedCpiInfo s0 (buf + 104 + 56) mint)
    (expectedCpiInfo s0 (buf + 104 + 56 + 56) dst)
    (expectedCpiInfo s0 (buf + 104) src) []
    hProgV1 hLen10 hOp' hRes hW0 hW2 hS3 hSO hMO hDO pre.srcLen pre.dstLen pre.mintLen
    hMI hMD hSSt hDSt hSM hSDM hSNN hDNN hAO hNoDel hNSelf hDisj8
    hSrc64NW hDst64NW hBalU hNoOvU
  simp only [expectedCpiInfo, hAmt', hSrcBalU, hDstBalU] at hSucc
  refine ⟨_, hHandEq.trans hSucc.1, hSucc.2.1, hSucc.2.2, fun x hNS hND => ?_⟩
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [memWriteU64_outside _ (AccountView.dataPtr dst + 64) x _ (by omega)
      (fun h => hND (by
        unfold inSpan at h
        unfold inSpanNat
        omega)),
      memWriteU64_outside _ (AccountView.dataPtr src + 64) x _ (by omega)
      (fun h => hNS (by
        unfold inSpan at h
        unfold inSpanNat
        omega))]


end LeanSVM.Verify.DslSplSelfAuth
