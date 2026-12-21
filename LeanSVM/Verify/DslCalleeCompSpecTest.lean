import LeanSVM.Verify.DslCalleeCompIff
import LeanSVM.Verify.DslCalleeCompTest
import LeanSVM.Verify.DslCalleeCompRejectTest
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.DslCalleeCompInvTest

/-!
# LeanSVM.Verify.DslCalleeCompSpecTest

Concrete handler-level audit & `CalleeIffContract` proofs supporting
`LeanSVM.Verify.DslCalleeCompAuditTest`:
- `matcherEntry_ok_elim` / `matcherEntry_succeeds` (shared forward & backward execution specs),
- `matcherEntry_direct_preserves`, `matcherEntry_direct_post`, `matcherEntry_preserves_joint`,
- `matcherCalleeIff : CalleeIffContract (Fin 1)`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompSpecTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp LeanSVM.Verify.DslCalleeCompIff
open LeanSVM.Verify.DslCalleeCompTest LeanSVM.Verify.DslCalleeCompRejectTest
open LeanSVM.Verify.DslCalleeCompInvTest

/-! ### 3. `matcherEntry` Bidirectional Execution & Preservation Proofs -/

private theorem readPubkey_with_cpi (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    readPubkey (serializeTxWithCpi c ms sg ix pid hCpi) p =
      readPubkey (serializeTx c ms sg ix pid) p := rfl

private theorem readU64_with_cpi (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c ms sg ix pid hCpi).readU64 p =
      (serializeTx c ms sg ix pid).readU64 p := rfl

private theorem mem_with_cpi (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c ms sg ix pid hCpi).mem p =
      (serializeTx c ms sg ix pid).mem p := rfl

/-- Exact forward elimination for `matcherEntry` under `AgaveTxBounds`. -/
theorem matcherEntry_ok_elim
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : matcherEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix matcherProgId hCpi) =
      .ok () sPost) :
    ∃ (hLen : 0 < metas.length),
      let k0 := (metas[0]'hLen).key
      let a0 := c.acctOrEmpty k0
      let p0 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0
      let d0 := AccountView.dataPtr p0
      let fills := byteArrayReadU64 a0.data 0
      let vol := byteArrayReadU64 a0.data 8
      let amt := byteArrayReadU64 ix 1
      metaIsWritable metas k0 = true ∧
      a0.owner = matcherProgId ∧
      16 ≤ a0.data.size ∧
      ix.size = 9 ∧
      byteArrayRead ix 0 = 1 ∧
      0 < amt ∧
      fills.toNat + 1 < 2 ^ 64 ∧
      vol.toNat + amt.toNat < 2 ^ 64 ∧
      sPost = ((serializeTxWithCpi c metas signers ix matcherProgId hCpi).writeU64 (d0 + 0)
        (fills + 1)).writeU64 (d0 + 8) (vol + amt) := by
  let sPre := serializeTxWithCpi c metas signers ix matcherProgId hCpi
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix matcherProgId hCpi hB
  unfold matcherEntry at hRun
  obtain ⟨parsed, hParse, h1⟩ := SvmPeel.bind_pureM_ok hRun
  rcases parsed with ⟨acc, ixS, pid⟩
  obtain ⟨_, hLen1, rfl, rfl, rfl⟩ := hv.parse1_ok hParse
  have hLen : 0 < metas.length := by
    rw [← txAccSpecs_length c metas signers]
    exact hLen1
  have hnd0 := txAccSpecs_zero_isDup c metas signers hLen
  have hI0 := serializeTx_slot_info c metas signers ix matcherProgId hB hLen hnd0
  obtain ⟨_, hWrt, h2⟩ := SvmPeel.bind_pureM_ok h1
  have hWrt' : sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 +
      ABI.accIsWritableOffset) ≠ 0 := (DoStep.do_requireWritable_ok hWrt).1
  have hWrtMeta : metaIsWritable metas (metas[0]'hLen).key = true := by
    refine hI0.2.2.2.2.2.2.2.2.1.mp ?_
    rw [← mem_with_cpi c metas signers ix matcherProgId hCpi]
    exact hWrt'
  have h3 := SvmPeel.bind_pubkeyEq_ok h2
  obtain ⟨hOwnEq, h4⟩ := SvmPeel.bind_require_ok h3
  have hOwn : (c.acctOrEmpty (metas[0]'hLen).key).owner = matcherProgId := by
    have hD := decide_eq_true_eq.mp hOwnEq
    rw [readPubkey_with_cpi, readPubkey_with_cpi, hI0.2.2.2.2.1,
      serializeTx_progId_eq c metas signers ix matcherProgId hB] at hD
    exact hD
  have h5 := SvmPeel.bind_dataLen_ok h4
  obtain ⟨hSzU64, h6⟩ := SvmPeel.bind_require_ok h5
  have hA0Lt64 : (c.acctOrEmpty (metas[0]'hLen).key).data.size < 2 ^ 64 := by
    have := hB.2.1 (metas[0]'hLen) (List.getElem_mem hLen)
    omega
  have hDataLen : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 +
      ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[0]'hLen).key).data.size := by
    dsimp only [sPre]
    rw [readU64_with_cpi]
    exact hI0.2.2.2.2.2.2.1
  have hSz16 : 16 ≤ (c.acctOrEmpty (metas[0]'hLen).key).data.size := by
    rw [hDataLen, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hA0Lt64] at hSzU64
    exact hSzU64
  obtain ⟨hIxU64, h7⟩ := SvmPeel.bind_require_ok h6
  have hIxLt64 : ix.size < 2 ^ 64 := by
    have := hB.2.2
    omega
  have hIx9 : ix.size = 9 := by
    have hBeq := beq_iff_eq.mp hIxU64
    have hNat := congrArg UInt64.toNat hBeq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt64] at hNat
    exact hNat
  have h8 := SvmPeel.bind_loadU8_ok h7
  obtain ⟨hTagU8, h9⟩ := SvmPeel.bind_require_ok h8
  have hIxByte : ∀ i : Nat, i < ix.size →
      sPre.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat i) =
        byteArrayRead ix i := by
    intro i hi
    dsimp only [sPre]
    rw [mem_with_cpi]
    exact serializeTx_ix_byte c metas signers ix matcherProgId hB.2.2 hi
  have hTag : byteArrayRead ix 0 = 1 := by
    have hB0 : sPre.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) =
        byteArrayRead ix 0 := by
      simpa [SvmState.readU8, u64_add_0] using hIxByte 0 (by omega)
    rw [u64_add_0] at hTagU8
    rw [hB0] at hTagU8
    exact beq_iff_eq.mp hTagU8
  have h10 := SvmPeel.bind_loadU64_ok h9
  obtain ⟨hAmtPos, h11⟩ := SvmPeel.bind_require_ok h10
  have hIxNW : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 1 + 8 < 2 ^ 64 := by
    have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
      unfold afterAccsPtr
      exact hv.accPtr_toNat (Nat.le_refl _)
    have hno := hB.2.2
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hP1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [hAft, h8n]
        omega), hAft, h8n]
    omega
  have hAmt : sPre.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1) =
      byteArrayReadU64 ix 1 :=
    byteArrayReadU64_eq_of_readU64 (off := 1) (by omega) hIxNW hIxByte
  rw [hAmt] at hAmtPos h11
  have hAmt' : 0 < byteArrayReadU64 ix 1 := decide_eq_true_eq.mp hAmtPos
  have h12 := SvmPeel.bind_loadU64_ok h11
  have h13 := SvmPeel.bind_loadU64_ok h12
  have hD0NW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat + 16 <
      2 ^ 64 := by
    have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
      (by
        have := hI0.2.1
        omega)
    have := hI0.2.1
    omega
  have hA0Byte : ∀ i : Nat, i < (c.acctOrEmpty (metas[0]'hLen).key).data.size →
      sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) +
        UInt64.ofNat i) = byteArrayRead (c.acctOrEmpty (metas[0]'hLen).key).data i :=
    fun i hi => hI0.2.2.2.2.2.2.2.2.2 i hi
  have hFills : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) =
      byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 0 :=
    byteArrayReadU64_eq_of_readU64 (off := 0) (by omega) (by omega) hA0Byte
  have hVol : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 8) =
      byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 8 :=
    byteArrayReadU64_eq_of_readU64 (off := 8) (by omega) (by omega) hA0Byte
  rw [hFills, hVol] at h13
  obtain ⟨hFillsNoOv, h14⟩ := SvmPeel.bind_require_ok h13
  obtain ⟨hVolNoOv, h15⟩ := SvmPeel.bind_require_ok h14
  have hFillsLt : (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 0).toNat + 1 < 2 ^ 64 := by
    have hLt := decide_eq_true_eq.mp hFillsNoOv
    exact Classical.byContradiction fun hGe => by
      have hEq : (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 0).toNat + 1 = 2 ^ 64 := by
        have := UInt64.toNat_lt (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 0)
        omega
      have hAdd : (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 0 + 1).toNat = 0 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, hEq]
      rw [UInt64.lt_iff_toNat_lt, hAdd] at hLt
      exact absurd hLt (Nat.not_lt_zero _)
  have hVolLt : (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 8).toNat +
      (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
    have hLe := decide_eq_true_eq.mp hVolNoOv
    exact Classical.byContradiction fun hGe => by
      have h1 := UInt64.toNat_lt (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 8)
      have h2 := UInt64.toNat_lt (byteArrayReadU64 ix 1)
      have hSum : 2 ^ 64 ≤ (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 8).toNat +
          (byteArrayReadU64 ix 1).toNat := Nat.le_of_not_lt hGe
      have hWrap : (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 8 +
          byteArrayReadU64 ix 1).toNat =
          (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 8).toNat +
          (byteArrayReadU64 ix 1).toNat - 2 ^ 64 := by
        rw [UInt64.toNat_add, Nat.mod_eq_sub_mod hSum, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.le_iff_toNat_le, hWrap] at hLe
      have hPosNat : 0 < (byteArrayReadU64 ix 1).toNat := hAmt'
      omega
  have h16 := SvmPeel.bind_storeU64_ok h15
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hSt2 := (DoStep.do_storeU64_ok (by
    rw [u64_add_toNat_noWrap (by
      rw [h8n]
      omega), h8n]
    omega) h16).1
  exact ⟨hLen, hWrtMeta, hOwn, hSz16, hIx9, hTag, hAmt', hFillsLt, hVolLt, hSt2⟩

private theorem solana_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) :
    (SolanaM.pure a >>= f) = f a := rfl

/-- Exact backward execution for `matcherEntry` under `AgaveTxBounds`. -/
theorem matcherEntry_succeeds
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hCpi : VerifyCpiHandler)
    (hB : AgaveTxBounds c metas signers ix)
    (hLen : 0 < metas.length)
    (hWrt : metaIsWritable metas (metas[0]'hLen).key = true)
    (hOwn : (c.acctOrEmpty (metas[0]'hLen).key).owner = matcherProgId)
    (hSz : 16 ≤ (c.acctOrEmpty (metas[0]'hLen).key).data.size)
    (hIx9 : ix.size = 9)
    (hTag : byteArrayRead ix 0 = 1)
    (hAmt : 0 < byteArrayReadU64 ix 1)
    (hFillsLt : (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 0).toNat + 1 < 2 ^ 64)
    (hVolLt : (byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 8).toNat +
      (byteArrayReadU64 ix 1).toNat < 2 ^ 64) :
    let sPre := serializeTxWithCpi c metas signers ix matcherProgId hCpi
    let d0 := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let fills := byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 0
    let vol := byteArrayReadU64 (c.acctOrEmpty (metas[0]'hLen).key).data 8
    let amt := byteArrayReadU64 ix 1
    matcherEntry ACC_MEM_LO sPre =
      .ok () ((sPre.writeU64 (d0 + 0) (fills + 1)).writeU64 (d0 + 8) (vol + amt)) := by
  intro sPre d0 fills vol amt
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix matcherProgId hCpi hB
  have hnd0 := txAccSpecs_zero_isDup c metas signers hLen
  have hI0 := serializeTx_slot_info c metas signers ix matcherProgId hB hLen hnd0
  have hLen1 : 1 ≤ (txAccSpecs c metas signers).length := by
    rw [txAccSpecs_length]
    exact hLen
  have hParse := hv.parse1_valid hLen1
  have hWrtByte : sPre.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 +
      ABI.accIsWritableOffset) ≠ 0 := by
    dsimp only [sPre]
    rw [mem_with_cpi]
    exact hI0.2.2.2.2.2.2.2.2.1.mpr hWrt
  have hReqWrt : requireWritable (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
      Err.invalidAccountData sPre = .ok () sPre :=
    (requireWritable_ok_iff _ _ sPre sPre).mpr ⟨hWrtByte, rfl⟩
  have hOwnEq : readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) =
      readPubkey sPre (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 +
        UInt64.ofNat ix.size) := by
    dsimp only [sPre]
    rw [readPubkey_with_cpi, readPubkey_with_cpi, hI0.2.2.2.2.1,
      serializeTx_progId_eq c metas signers ix matcherProgId hB, hOwn]
  have hPkEq : pubkeyEq (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) sPre =
      .ok true sPre :=
    (pubkeyEq_ok_iff _ _ true sPre sPre).mpr ⟨by simp [hOwnEq], rfl⟩
  have hA0Lt64 : (c.acctOrEmpty (metas[0]'hLen).key).data.size < 2 ^ 64 := by
    have := hB.2.1 (metas[0]'hLen) (List.getElem_mem hLen)
    omega
  have hDataLen : AccountView.dataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre =
      .ok (UInt64.ofNat (c.acctOrEmpty (metas[0]'hLen).key).data.size) sPre := by
    dsimp only [AccountView.dataLen, rawLoadU64, sPre]
    rw [readU64_with_cpi, hI0.2.2.2.2.2.2.1]
  have hSz16 : decide ((16 : UInt64) ≤ UInt64.ofNat (c.acctOrEmpty (metas[0]'hLen).key).data.size) =
      true := by
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hA0Lt64]
    exact hSz
  have hIxBeq : (UInt64.ofNat ix.size == 9) = true := by
    rw [hIx9]
    rfl
  have hIxByte : ∀ i : Nat, i < ix.size →
      sPre.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat i) =
        byteArrayRead ix i := by
    intro i hi
    dsimp only [sPre]
    rw [mem_with_cpi]
    exact serializeTx_ix_byte c metas signers ix matcherProgId hB.2.2 hi
  have hLoadTag : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) 0 sPre =
      .ok 1 sPre := by
    dsimp only [loadU8, rawLoadU8]
    have h0 := hIxByte 0 (by omega)
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at h0
    rw [show sPre.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) =
      sPre.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) from by
      rw [u64_add_0]
      rfl]
    rw [h0, hTag]
  have hIxNW : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 1 + 8 < 2 ^ 64 := by
    have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
      unfold afterAccsPtr
      exact hv.accPtr_toNat (Nat.le_refl _)
    have hno := hB.2.2
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hP1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [hAft, h8n]
        omega), hAft, h8n]
    omega
  have hLoadAmt : loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) 1 sPre =
      .ok amt sPre := by
    dsimp only [loadU64, rawLoadU64]
    have hR := byteArrayReadU64_eq_of_readU64 (off := 1) (by omega) hIxNW hIxByte
    rw [show (UInt64.ofNat 1 : UInt64) = 1 from rfl] at hR
    rw [hR]
  have hD0NW : d0.toNat + 16 < 2 ^ 64 := by
    have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
      (by
        have := hI0.2.1
        omega)
    have hD0_eq : d0.toNat = (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat := rfl
    have := hI0.2.1
    omega
  have hA0Byte : ∀ i : Nat, i < (c.acctOrEmpty (metas[0]'hLen).key).data.size →
      sPre.mem (d0 + UInt64.ofNat i) = byteArrayRead (c.acctOrEmpty (metas[0]'hLen).key).data i :=
    fun i hi => hI0.2.2.2.2.2.2.2.2.2 i hi
  have hLoadFills : loadU64 d0 0 sPre = .ok fills sPre := by
    dsimp only [loadU64, rawLoadU64]
    have hR := byteArrayReadU64_eq_of_readU64 (off := 0) (by omega) (by omega) hA0Byte
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl] at hR
    exact congrArg (fun v => SvmStep.ok v sPre) hR
  have hLoadVol : loadU64 d0 8 sPre = .ok vol sPre := by
    dsimp only [loadU64, rawLoadU64]
    have hR := byteArrayReadU64_eq_of_readU64 (off := 8) (by omega) (by omega) hA0Byte
    rw [show (UInt64.ofNat 8 : UInt64) = 8 from rfl] at hR
    exact congrArg (fun v => SvmStep.ok v sPre) hR
  have hFillsInc : decide (fills < fills + 1) = true := by
    dsimp only [fills]
    rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hFillsLt]
    omega
  have hVolInc : decide (vol ≤ vol + amt) = true := by
    dsimp only [vol, amt]
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt hVolLt]
    omega
  unfold matcherEntry
  dsimp only [sPre] at hParse hReqWrt hPkEq hDataLen hLoadTag hLoadAmt hLoadFills hLoadVol ⊢
  rw [solana_bind_ok hParse, solana_bind_ok hReqWrt, solana_bind_ok hPkEq]
  simp only [SolanaM.require, ↓reduceIte, solana_pure_bind]
  rw [solana_bind_ok hDataLen]
  simp only [hSz16, hIxBeq, ↓reduceIte, solana_pure_bind]
  change (loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) 0 >>= _) _ = _
  rw [solana_bind_ok hLoadTag]
  simp only [BEq.rfl, ↓reduceIte, solana_pure_bind]
  rw [solana_bind_ok hLoadAmt]
  have hAmtTrue : decide (0 < amt) = true := decide_eq_true hAmt
  simp only [hAmtTrue, ↓reduceIte, solana_pure_bind]
  change (loadU64 d0 0 >>= _) _ = _
  rw [solana_bind_ok hLoadFills, solana_bind_ok hLoadVol]
  simp only [hFillsInc, hVolInc, ↓reduceIte, solana_pure_bind]
  rfl

/-! ### 4. `matcherEntry` Audit Preservation & Postcondition Proofs (P1-3) -/

theorem matcherEntry_ok_preserves_and_post
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : MatcherLedgerInv c)
    (hRun : matcherEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix matcherProgId hCpi) =
      .ok () sPost) :
    let c' := commitTx c metas signers sPost
    MatcherLedgerInv c' ∧ MatcherPostRel c c' ∧
    (RouterLedgerInv c → RouterLedgerInv c' ∧ (routerTotal c').toNat ≤ (routerTotal c).toNat) := by
  obtain ⟨hLen, hWrt, hOwn, hSz16, _, _, hAmtPos, hFillsLt, hVolLt, rfl⟩ :=
    matcherEntry_ok_elim hB hRun
  obtain ⟨aM, hMA, hMOwn, hMLam, hMSz, hMLe⟩ := hInv
  let k0 := (metas[0]'hLen).key
  let p0 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0
  let d0 := AccountView.dataPtr p0
  let sEnd := ((serializeTxWithCpi c metas signers ix matcherProgId hCpi).writeU64 (d0 + 0)
    (byteArrayReadU64 (c.acctOrEmpty k0).data 0 + 1)).writeU64 (d0 + 8)
    (byteArrayReadU64 (c.acctOrEmpty k0).data 8 + byteArrayReadU64 ix 1)
  have hP0_eq : p0.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat := rfl
  have hD0_eq : d0.toNat = (AccountView.dataPtr p0).toNat := rfl
  have hnd0 := txAccSpecs_zero_isDup c metas signers hLen
  have hI0 := serializeTx_slot_info c metas signers ix matcherProgId hB hLen hnd0
  have hD0NW : d0.toNat + 16 < 2 ^ 64 := by
    have hD0 := dataPtr_toNat_of_lt (a := p0) (by
      have := hI0.2.1
      rw [← hP0_eq] at this
      omega)
    have := hI0.2.1
    rw [← hP0_eq] at this
    omega
  have hMemOutside : ∀ x : UInt64, d0.toNat + 16 ≤ x.toNat ∨ x.toNat < d0.toNat →
      sEnd.mem x = (serializeTx c metas signers ix matcherProgId).mem x := by
    intro x hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hD8 : (d0 + 8).toNat = d0.toNat + 8 := u64_add_toNat_noWrap (by omega)
    rw [mem_writeU64_outside_span _ (d0 + 8) x _ (by omega) (by
      unfold inSpan
      rw [hD8]
      omega)]
    rw [mem_writeU64_outside_span _ (d0 + 0) x _ (by
      rw [u64_add_0]
      omega) (by
      unfold inSpan
      rw [u64_add_0]
      omega)]
    rfl
  have hMatcher : MatcherLedgerInv (commitTx c metas signers sEnd) ∧
      MatcherPostRel c (commitTx c metas signers sEnd) := by
    by_cases hk0M : k0 = matcherAcctKey
    · have hOrM : c.acctOrEmpty k0 = aM := by
        rw [hk0M]
        unfold Chain.acctOrEmpty
        rw [hMA]
      have hLamEq : sEnd.readU64 (p0 + ABI.accLamportsOffset) = aM.lamports := by
        have hP72 : (p0 + ABI.accLamportsOffset).toNat = p0.toNat + 72 :=
          u64_add_toNat_noWrap (by
            have := hI0.2.1
            rw [← hP0_eq] at this
            have : ABI.accLamportsOffset.toNat = 72 := rfl
            omega)
        have hD0 := dataPtr_toNat_of_lt (a := p0) (by
          have := hI0.2.1
          rw [← hP0_eq] at this
          omega)
        have hI0_lt := hI0.2.1
        rw [← hP0_eq] at hI0_lt
        have h8n : (8 : UInt64).toNat = 8 := rfl
        rw [readU64_eq_of_memEqRange (s1 := sEnd) (s2 := serializeTx c metas signers ix matcherProgId)
          (by
            rw [hP72]
            omega)
          (fun x ⟨hx1, hx2⟩ => by
            rw [hP72] at hx2
            exact hMemOutside x (Or.inr (by omega)))]
        rw [hI0.2.2.2.2.2.1, hOrM]
      have hLive : (commitTx c metas signers sEnd).accts matcherAcctKey =
          some (readChainAcctFromSlot sEnd matcherAcctKey p0 aM.executable) := by
        have hc := commitTx_slot_live c metas signers sEnd (hk0M ▸ hWrt) hLen hk0M hnd0 (hLamEq ▸ hMLam)
        simpa only [Chain.acctOrEmpty, hMA] using hc
      let aPost := readChainAcctFromSlot sEnd matcherAcctKey p0 aM.executable
      have hD0 := dataPtr_toNat_of_lt (a := p0) (by
        have := hI0.2.1
        rw [← hP0_eq] at this
        omega)
      have hI0_lt := hI0.2.1
      rw [← hP0_eq] at hI0_lt
      have hPostOwn : aPost.owner = matcherProgId := by
        rw [readChainAcctFromSlot_owner]
        have hP40 : (AccountView.ownerPtr p0).toNat = p0.toNat + 40 :=
          u64_add_toNat_noWrap (by
            have : ABI.accOwnerOffset.toNat = 40 := rfl
            omega)
        have hEq : readPubkey sEnd (AccountView.ownerPtr p0) =
            readPubkey (serializeTx c metas signers ix matcherProgId) (AccountView.ownerPtr p0) :=
          readPubkey_eq_of_bytes32 (s1 := sEnd) (s2 := serializeTx c metas signers ix matcherProgId)
            (by
              rw [hP40]
              omega) fun x hx1 hx2 => by
              rw [hP40] at hx2
              exact hMemOutside x (Or.inr (by omega))
        rw [hEq, hI0.2.2.2.2.1, hOrM]
        exact hMOwn
      have hPostLam : aPost.lamports = aM.lamports := by
        rw [readChainAcctFromSlot_lamports]
        exact hLamEq
      have hPostDataLen : sEnd.readU64 (p0 + ABI.accDataLenOffset) =
          UInt64.ofNat aM.data.size := by
        have hP80 : (p0 + ABI.accDataLenOffset).toNat = p0.toNat + 80 :=
          u64_add_toNat_noWrap (by
            have : ABI.accDataLenOffset.toNat = 80 := rfl
            omega)
        have h8n : (8 : UInt64).toNat = 8 := rfl
        rw [readU64_eq_of_memEqRange (s1 := sEnd) (s2 := serializeTx c metas signers ix matcherProgId)
          (by
            rw [hP80]
            omega)
          (fun x ⟨hx1, hx2⟩ => by
            rw [hP80] at hx2
            exact hMemOutside x (Or.inr (by omega)))]
        rw [hI0.2.2.2.2.2.2.1, hOrM]
      have hPostSz : aPost.data.size = aM.data.size := by
        change (readByteArray sEnd (AccountView.dataPtr p0)
          (sEnd.readU64 (p0 + ABI.accDataLenOffset)).toNat).size = aM.data.size
        rw [readByteArray_size, hPostDataLen, UInt64.toNat_ofNat']
        have hLt64 : aM.data.size < 2 ^ 64 := by
          have := hB.2.1 (metas[0]'hLen) (List.getElem_mem hLen)
          rw [hOrM] at this
          omega
        exact Nat.mod_eq_of_lt hLt64
      have hEndD_NW : d0.toNat + 8 + 8 ≤ 2 ^ 64 := by omega
      have hPostFills : byteArrayReadU64 aPost.data 0 = byteArrayReadU64 aM.data 0 + 1 := by
        refine readChainAcctFromSlot_readU64_eq_of_writeU64 (off := 0)
          (by
            rw [hPostDataLen, UInt64.toNat_ofNat']
            have hLt64 : aM.data.size < 2 ^ 64 := by
              have := hB.2.1 (metas[0]'hLen) (List.getElem_mem hLen)
              rw [hOrM] at this
              omega
            rw [Nat.mod_eq_of_lt hLt64]
            omega)
          (by
            rw [← hD0_eq]
            omega) ?_
        dsimp only [sEnd, d0]
        rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
        have h8n : (8 : UInt64).toNat = 8 := rfl
        have hD8 : (AccountView.dataPtr p0 + 8).toNat = (AccountView.dataPtr p0).toNat + 8 :=
          u64_add_toNat_noWrap (by
            rw [h8n, ← hD0_eq]
            omega)
        rw [MemBytes.readU64_writeU64_disj _ (AccountView.dataPtr p0 + 8) (AccountView.dataPtr p0) _
          (by
            rw [hD8, ← hD0_eq]
            omega) (by
              rw [← hD0_eq]
              omega) (Or.inl (by
                rw [← hD0_eq]
                omega))]
        rw [← u64_add_0 (AccountView.dataPtr p0), SvmState.readU64_writeU64_same, hOrM]
      have hPostVol : byteArrayReadU64 aPost.data 8 =
          byteArrayReadU64 aM.data 8 + byteArrayReadU64 ix 1 := by
        refine readChainAcctFromSlot_readU64_eq_of_writeU64 (off := 8)
          (by
            rw [hPostDataLen, UInt64.toNat_ofNat']
            have hLt64 : aM.data.size < 2 ^ 64 := by
              have := hB.2.1 (metas[0]'hLen) (List.getElem_mem hLen)
              rw [hOrM] at this
              omega
            rw [Nat.mod_eq_of_lt hLt64]
            omega)
          (by
            rw [← hD0_eq]
            omega) ?_
        dsimp only [sEnd, d0]
        rw [show (UInt64.ofNat 8 : UInt64) = 8 from rfl, SvmState.readU64_writeU64_same, hOrM]
      have hMF : matcherFills (commitTx c metas signers sEnd) = byteArrayReadU64 aM.data 0 + 1 := by
        unfold matcherFills readAcctU64 Chain.acctOrEmpty
        rw [hLive]
        exact hPostFills
      have hMV : matcherVolume (commitTx c metas signers sEnd) =
          byteArrayReadU64 aM.data 8 + byteArrayReadU64 ix 1 := by
        unfold matcherVolume readAcctU64 Chain.acctOrEmpty
        rw [hLive]
        exact hPostVol
      have hMF_c : matcherFills c = byteArrayReadU64 aM.data 0 := by
        unfold matcherFills readAcctU64 Chain.acctOrEmpty
        rw [hMA]
      have hMV_c : matcherVolume c = byteArrayReadU64 aM.data 8 := by
        unfold matcherVolume readAcctU64 Chain.acctOrEmpty
        rw [hMA]
      rw [hOrM] at hFillsLt hVolLt
      have hFillsToNat : (matcherFills (commitTx c metas signers sEnd)).toNat =
          (matcherFills c).toNat + 1 := by
        rw [hMF, hMF_c, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt hFillsLt]
      have hVolToNat : (matcherVolume (commitTx c metas signers sEnd)).toNat =
          (matcherVolume c).toNat + (byteArrayReadU64 ix 1).toNat := by
        rw [hMV, hMV_c, UInt64.toNat_add, Nat.mod_eq_of_lt hVolLt]
      have hAmtNat : 1 ≤ (byteArrayReadU64 ix 1).toNat := hAmtPos
      refine ⟨⟨aPost, hLive, hPostOwn, hPostLam ▸ hMLam, hPostSz ▸ hMSz, ?_⟩, ?_⟩
      · rw [hFillsToNat, hVolToNat]
        omega
      · exact ⟨by
          rw [hFillsToNat]
          omega, by
            rw [hVolToNat]
            omega⟩
    · have hUnch := commitTx_writeU64_slot0_other_unchanged hB hLen hSz16 (Ne.symm hk0M) hMA
        (fun _ => hMLam) hMemOutside
      have hMF : matcherFills (commitTx c metas signers sEnd) = matcherFills c := by
        unfold matcherFills readAcctU64 Chain.acctOrEmpty
        rw [hUnch, hMA]
      have hMV : matcherVolume (commitTx c metas signers sEnd) = matcherVolume c := by
        unfold matcherVolume readAcctU64 Chain.acctOrEmpty
        rw [hUnch, hMA]
      refine ⟨⟨aM, hUnch, hMOwn, hMLam, hMSz, by
        rw [hMF, hMV]
        exact hMLe⟩, ?_⟩
      unfold MatcherPostRel
      rw [hMF, hMV]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨hMatcher.1, hMatcher.2, fun hR => ?_⟩
  obtain ⟨aR, hRA, hROwn, hRLam, hRSz, hRLe⟩ := hR
  have hk0R : routerStateKey ≠ k0 := by
    intro hEq
    change (c.acctOrEmpty k0).owner = matcherProgId at hOwn
    rw [← hEq] at hOwn
    unfold Chain.acctOrEmpty at hOwn
    rw [hRA, hROwn] at hOwn
    exact absurd hOwn (by decide)
  have hRUnch := commitTx_writeU64_slot0_other_unchanged hB hLen hSz16 hk0R hRA
    (fun _ => hRLam) hMemOutside
  have hRC : routerCount (commitTx c metas signers sEnd) = routerCount c := by
    unfold routerCount readAcctU64 Chain.acctOrEmpty
    rw [hRUnch, hRA]
  have hRT : routerTotal (commitTx c metas signers sEnd) = routerTotal c := by
    unfold routerTotal readAcctU64 Chain.acctOrEmpty
    rw [hRUnch, hRA]
  exact ⟨⟨aR, hRUnch, hROwn, hRLam, hRSz, by
    rw [hRC, hRT]
    exact hRLe⟩,
    by
      rw [hRT]
      exact Nat.le_refl _⟩

end LeanSVM.Verify.DslCalleeCompSpecTest
