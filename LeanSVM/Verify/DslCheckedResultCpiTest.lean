import LeanSVM.Verify.DslCheckedResultTest
import LeanSVM.Verify.TypedCpiExt

/-!
# LeanSVM.Verify.DslCheckedResultCpiTest

Real `Chain`-consistent 7-account SPL Token CPI execution, discharged `cpi_checked_result`,
`commitTx` balance readback, and rejection suite for `DslCheckedResultTest.cpiDepositEntry`
(`lean-svm#132`):
1. Constructs a `Chain`-consistent 7-account fixture (`WitnessKit.mkChain`, `Chain.keysConsistent`
   proved, real 165B SPL token accounts, real 82B initialized mint with byte `44 = 6, 45 = 1`,
   real `defaultCpiHandler`).
2. Proves `cpiDepositEntry_validates_concrete` via `cpi_compose_spl` + `tokenTransferChecked_succeeds`
   + `CpiWriteback.of_splTokenTransferV1`, completely discharging the CPI contract premise.
3. Instantiates `cpiDepositEntry_cpi_checked_result_concrete` with zero unproven `Validates` premise.
4. Proves end-to-end `serializeTx` -> `cpiDepositEntry` -> `commitTx` updating both local accounts
   (vault `100 -> 125`, pool `200 -> 225`) AND real SPL Token balances (`src: 1000 -> 975`,
   `dst: 100 -> 125`), plus a real zero-amount rejection witness on `serializeTx`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslCheckedResultCpiTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CheckedProgramAuto LeanSVM.Svm.WitnessKit
open LeanSVM.Verify.DslCheckedResultTest

private def cpiChain : Chain :=
  mkChain
    [(testVaultKey, testVaultAcct 100), (testPoolKey, testPoolAcct 200),
     (splTokenProgId, testTokProgAcct), (testSrcKey, testSrcAcct 1000),
     (testMintKey, testMintAcct), (testDstKey, testDstAcct 100),
     (testAuthKey, testAuthAcct)] 99

private def cpiMetas : List TxAccMeta :=
  [⟨testVaultKey, true⟩, ⟨testPoolKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨testSrcKey, true⟩, ⟨testMintKey, false⟩, ⟨testDstKey, true⟩, ⟨testAuthKey, false⟩]

private def cpiSigners : List Pubkey := [testAuthKey]

private abbrev cpiIn (amt : UInt64) :=
  Query.inputs cpiChain cpiMetas cpiSigners (u64Ix amt) testPid (prefixIndex 7 (by decide))

/-- Explicit `Chain.keysConsistent` proof for `cpiChain` (every declared key equals `acct.key`). -/
theorem cpiChain_keysConsistent :
    ∀ k, (cpiChain.acctOrEmpty k).key = k :=
  chain_acctOrEmpty_key cpiChain

private theorem cpiSetup (amt : UInt64) :
    LocalTxSetup cpiChain cpiMetas cpiSigners (u64Ix amt) testPid := by
  have hMax : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
  refine ⟨fun m hm => ?_, by decide, by
    show (u64Ix amt).size ≤ 1232
    simp only [u64Ix, ByteArray.size, List.size_toArray, length_u64ToLeBytes]
    decide, by decide⟩
  simp only [cpiMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (cpiChain.acctOrEmpty testVaultKey).data.size = 24 from size_patchFieldList 24 _, hMax]
    omega
  · rw [show (cpiChain.acctOrEmpty testPoolKey).data.size = 24 from size_patchFieldList 24 _, hMax]
    omega
  · exact Nat.zero_le _
  · rw [show (cpiChain.acctOrEmpty testSrcKey).data.size = 165 from size_patchFieldList 165 _, hMax]
    omega
  · rw [show (cpiChain.acctOrEmpty testMintKey).data.size = 82 from size_patchFieldList 82 _, hMax]
    omega
  · rw [show (cpiChain.acctOrEmpty testDstKey).data.size = 165 from size_patchFieldList 165 _, hMax]
    omega
  · exact Nat.zero_le _

private theorem cpi_eval_25 :
    cpiDepositHandler.toCpiUpdate2.eval (cpiIn 25) 99 =
      .ok ((100, 200, 25), (125, 225), [(8, 125), (16, 99)], [(8, 225), (16, 99)]) := rfl

private theorem cpi_eval_0 :
    cpiDepositHandler.toCpiUpdate2.eval (cpiIn 0) 99 = .error ERR_ZERO := rfl

private theorem cpiSrc_props :
    (testSrcAcct 1000).splAmount = 1000 ∧ (testSrcAcct 1000).isInitSplTokenV1 ∧
    (testSrcAcct 1000).splMint = testMintKey ∧ (testSrcAcct 1000).splOwner = testAuthKey ∧
    (testSrcAcct 1000).splIsNative = 0 ∧ (testSrcAcct 1000).splDelegateOpt = 0 ∧
    (testSrcAcct 1000).splDelegate = Pubkey.zero := by
  refine ⟨?_, ⟨rfl, size_patchFieldList 165 _, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [testSrcAcct, ChainAcct.splAmount, ChainAcct.splState, ChainAcct.splMint,
    ChainAcct.splOwner, ChainAcct.splIsNative, ChainAcct.splDelegateOpt, ChainAcct.splDelegate,
    byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
  all_goals decide

private theorem cpiDst_props :
    (testDstAcct 100).splAmount = 100 ∧ (testDstAcct 100).isInitSplTokenV1 ∧
    (testDstAcct 100).splMint = testMintKey ∧ (testDstAcct 100).splOwner = testVaultKey ∧
    (testDstAcct 100).splIsNative = 0 ∧ (testDstAcct 100).splDelegateOpt = 0 ∧
    (testDstAcct 100).splDelegate = Pubkey.zero := by
  refine ⟨?_, ⟨rfl, size_patchFieldList 165 _, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [testDstAcct, ChainAcct.splAmount, ChainAcct.splState, ChainAcct.splMint,
    ChainAcct.splOwner, ChainAcct.splIsNative, ChainAcct.splDelegateOpt, ChainAcct.splDelegate,
    byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
  all_goals decide

private theorem cpiSplFacts :
    SplTransferFacts (testSrcAcct 1000) testMintAcct (testDstAcct 100)
      testMintKey testAuthKey 25 6 := by
  obtain ⟨hSA, hSI, hSM, hSO, hSN, hSDO, _⟩ := cpiSrc_props
  obtain ⟨hDA, hDI, hDM, _, hDN, _, _⟩ := cpiDst_props
  refine ⟨rfl, rfl, rfl, size_patchFieldList 165 _, size_patchFieldList 82 _,
    size_patchFieldList 165 _, ?_, ?_, hSI.2.2, hDI.2.2,
    hSM, hDM, hSN, hDN, hSO, Or.inl (by rw [hSDO]
                                        decide), ?_, ?_, rfl, rfl⟩
  · simp only [testMintAcct, byteArrayRead_patchFieldList]
    decide
  · simp only [testMintAcct, byteArrayRead_patchFieldList]
    decide
  · rw [hSA]
    decide
  · rw [hDA]
    decide

private theorem localModel_apply_other {k : Pubkey} (h0 : k ≠ testVaultKey) (h1 : k ≠ testPoolKey) :
    (cpiDepositHandler.localModel (cpiIn 25) 99).apply cpiChain.acctOrEmpty k =
      cpiChain.acctOrEmpty k := by
  simp only [VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel, cpi_eval_25,
    Query.CpiUpdate2.localContract, Contract.words, Contract.apply]
  rw [show (cpiIn 25).key cpiDepositHandler.toCpiUpdate2.first = testVaultKey from rfl,
      show (cpiIn 25).key cpiDepositHandler.toCpiUpdate2.second = testPoolKey from rfl]
  simp only [h0, h1, ite_false]

private theorem localModel_apply_src :
    (cpiDepositHandler.localModel (cpiIn 25) 99).apply cpiChain.acctOrEmpty testSrcKey = testSrcAcct 1000 :=
  (localModel_apply_other (by decide) (by decide)).trans rfl

private theorem localModel_apply_dst :
    (cpiDepositHandler.localModel (cpiIn 25) 99).apply cpiChain.acctOrEmpty testDstKey = testDstAcct 100 :=
  (localModel_apply_other (by decide) (by decide)).trans rfl

private theorem localModel_apply_vault :
    (cpiDepositHandler.localModel (cpiIn 25) 99).apply cpiChain.acctOrEmpty testVaultKey =
      { testVaultAcct 100 with
        data := patch (patch (testVaultAcct 100).data 8 (u64ToLeBytes 125)) 16 (u64ToLeBytes 99) } := by
  simp only [VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel, cpi_eval_25,
    Query.CpiUpdate2.localContract, Contract.words, Contract.apply]
  rw [show (cpiIn 25).key cpiDepositHandler.toCpiUpdate2.first = testVaultKey from rfl,
      show (cpiIn 25).key cpiDepositHandler.toCpiUpdate2.second = testPoolKey from rfl]
  simp only [show testVaultKey ≠ testPoolKey from by decide, ite_false, ite_true]
  rfl

private theorem localModel_apply_pool :
    (cpiDepositHandler.localModel (cpiIn 25) 99).apply cpiChain.acctOrEmpty testPoolKey =
      { testPoolAcct 200 with
        data := patch (patch (testPoolAcct 200).data 8 (u64ToLeBytes 225)) 16 (u64ToLeBytes 99) } := by
  simp only [VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel, cpi_eval_25,
    Query.CpiUpdate2.localContract, Contract.words, Contract.apply]
  rw [show (cpiIn 25).key cpiDepositHandler.toCpiUpdate2.first = testVaultKey from rfl,
      show (cpiIn 25).key cpiDepositHandler.toCpiUpdate2.second = testPoolKey from rfl]
  simp only [show testPoolKey ≠ testVaultKey from by decide, ite_false, ite_true]
  rfl

private theorem writeWords_eq_mem_update (base : Ptr) (s : SvmState) (ws : Contract.Words) :
    ∃ m, Contract.writeWords base s ws = { s with mem := m } := by
  induction ws generalizing s with
  | nil => exact ⟨s.mem, rfl⟩
  | cons p rest ih =>
    obtain ⟨m, hm⟩ := ih (s.writeU64 (base + p.1) p.2)
    exact ⟨m, hm⟩

private theorem writeWords_mem_unchanged (base : Ptr) (s : SvmState) (ws : Contract.Words)
    (hNoWrap : base.toNat + 24 ≤ 2 ^ 64)
    (hFits : ∀ p ∈ ws, p.1.toNat + 8 ≤ 24)
    {x : Ptr} (hOut : ¬ inSpanNat base 24 x) :
    (Contract.writeWords base s ws).mem x = s.mem x := by
  induction ws generalizing s with
  | nil => rfl
  | cons p rest ih =>
    have hp := hFits p (List.mem_cons_self ..)
    have hStep := ih (s.writeU64 (base + p.1) p.2) (fun q hq => hFits q (List.mem_cons_of_mem _ hq))
    rw [Contract.writeWords, hStep]
    exact SplTokenSpecs.writeU64_mem_outside_buf s base p.1 p.2 x 24 hNoWrap hp hOut

private theorem writeWords_slot_frame {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (dirty : List (Fin ms.length)) (i : Fin ms.length) (hi : i ∈ dirty)
    (hSz : (S.slots.acct i).data.size = 24)
    (s : SvmState) (ws : Contract.Words) (hFitsW : ∀ p ∈ ws, p.1.toNat + 8 ≤ 24) :
    MemStackOr s (Contract.writeWords (S.slots.dataPtr i) s ws) (dirtyData S.slots dirty) := by
  intro x hNot
  have hNotI : ¬ inSpanNat (S.slots.dataPtr i) 24 x := fun hIn => by
    apply hNot
    right
    refine ⟨i, List.mem_map.mpr ⟨i, hi, rfl⟩, S.nonDup i, ?_⟩
    rw [hSz]
    exact ⟨hIn.1, Nat.lt_of_lt_of_le hIn.2 (Nat.add_le_add_left (Nat.le_add_right 24 _) _)⟩
  have hFits := (S.facts i.val i.isLt).fits
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDp : (S.slots.dataPtr i).toNat = (S.slots.slotPtr i).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  exact writeWords_mem_unchanged _ s ws (by omega) hFitsW hNotI

private theorem transfer_slot_mem_outside {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {mid post : SvmState} {i j : Fin ms.length}
    (hDisj : spansDisjoint (S.slots.slotPtr i) 253 (S.slots.slotPtr j) 253)
    (hMem : MemStackOr mid post (fun x =>
      inSpan (AccountView.dataPtr (S.slots.slotPtr i) + 64) 8 x ∨
      inSpan (AccountView.dataPtr (S.slots.slotPtr j) + 64) 8 x)) :
    ∀ x, inSpanNat (S.slots.slotPtr i) 253 x →
      ¬ inSpan (AccountView.dataPtr (S.slots.slotPtr i) + 64) 8 x → post.mem x = mid.mem x := by
  intro x hxi hNoti
  have hNotStack : ¬ x.toNat < STACK_MEM_HI.toNat :=
    Nat.not_lt.mpr (Nat.le_trans (S.facts i.val i.isLt).above hxi.1)
  have hNotj : ¬ inSpan (AccountView.dataPtr (S.slots.slotPtr j) + 64) 8 x := fun hxj => by
    have hFitsj := (S.facts j.val j.isLt).fits
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h253 : (253 : UInt64).toNat = 253 := rfl
    have hDpj : (AccountView.dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 :=
      u64_add_toNat_noWrap (by omega)
    have hBj : (AccountView.dataPtr (S.slots.slotPtr j) + 64).toNat =
        (S.slots.slotPtr j).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by omega), hDpj, h64]
    rcases hDisj with hL | hR
    · have := hxi.1
      have := hxi.2
      have := hxj.1
      exact absurd hxj.2 (by omega)
    · have := hxi.1
      have := hxi.2
      have := hxj.2
      exact absurd hxj.1 (by omega)
  exact hMem x (fun h => h.elim hNotStack (fun h2 => h2.elim hNoti hNotj))

private theorem readChainAcctFromSlot_transfer_balance {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {mid post : SvmState} {i : Fin ms.length} {newAmt : UInt64} {orig : ChainAcct}
    (hMid : readChainAcctFromSlot mid (S.slots.key i) (S.slots.slotPtr i)
      (c.acctOrEmpty (S.slots.key i)).executable = orig)
    (hSz : orig.data.size = 165)
    (hBal : splBalance post (S.slots.slotPtr i) = newAmt)
    (hMem : ∀ x, inSpanNat (S.slots.slotPtr i) 253 x →
      ¬ inSpan (AccountView.dataPtr (S.slots.slotPtr i) + 64) 8 x → post.mem x = mid.mem x) :
    readChainAcctFromSlot post (S.slots.key i) (S.slots.slotPtr i)
      (c.acctOrEmpty (S.slots.key i)).executable =
      { orig with data := patch orig.data 64 (u64ToLeBytes newAmt) } := by
  have hFits := (S.facts i.val i.isLt).fits
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDp : (AccountView.dataPtr (S.slots.slotPtr i)).toNat = (S.slots.slotPtr i).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hBase : (AccountView.dataPtr (S.slots.slotPtr i) + 64).toNat =
      (S.slots.slotPtr i).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hDp, h64]
  have hHdr : ∀ (off : UInt64) (w : Nat), off.toNat + w ≤ 88 →
      (S.slots.slotPtr i + off).toNat + w ≤ 2 ^ 64 ∧
      ∀ x, inSpanNat (S.slots.slotPtr i + off) w x → post.mem x = mid.mem x := by
    intro off w hw
    have hAdd : (S.slots.slotPtr i + off).toNat = (S.slots.slotPtr i).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine ⟨by omega, fun x hx => hMem x ⟨by have := hx.1
                                             omega, by have := hx.2
                                                       omega⟩
      (fun hIn => by have := hIn.1
                     have := hx.2
                     omega)⟩
  have hOwner : readPubkey post (AccountView.ownerPtr (S.slots.slotPtr i)) =
      readPubkey mid (AccountView.ownerPtr (S.slots.slotPtr i)) :=
    let h := hHdr ABI.accOwnerOffset 32 (by decide)
    readPubkey_eq_of_mem_agree h.1 h.2
  have hLam : post.readU64 (S.slots.slotPtr i + ABI.accLamportsOffset) =
      mid.readU64 (S.slots.slotPtr i + ABI.accLamportsOffset) :=
    let h := hHdr ABI.accLamportsOffset 8 (by decide)
    readU64_eq_of_mem_agree h.1 h.2
  have hLen : post.readU64 (S.slots.slotPtr i + ABI.accDataLenOffset) =
      mid.readU64 (S.slots.slotPtr i + ABI.accDataLenOffset) :=
    let h := hHdr ABI.accDataLenOffset 8 (by decide)
    readU64_eq_of_mem_agree h.1 h.2
  have hMidData : readByteArray mid (AccountView.dataPtr (S.slots.slotPtr i))
      (mid.readU64 (S.slots.slotPtr i + ABI.accDataLenOffset)).toNat = orig.data :=
    congrArg ChainAcct.data hMid
  have hMidDataLen : (mid.readU64 (S.slots.slotPtr i + ABI.accDataLenOffset)).toNat = 165 := by
    have hD := congrArg ByteArray.size hMidData
    rw [readByteArray_size, hSz] at hD
    exact hD
  rw [← hMid]
  simp only [readChainAcctFromSlot, hOwner, hLam, hLen]
  congr 1
  rw [hMidData, hMidDataLen, ← hSz]
  refine LeanSVM.Verify.HandlerCpiWriteback.readByteArray_patch_one (off := 64) (by omega) hBal ?_
  intro j hj hOut
  have hJ : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hCur : (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat j).toNat =
      (S.slots.slotPtr i).toNat + 88 + j := by
    rw [u64_add_toNat_noWrap (by omega), hDp, hJ]
  have hEqMem : post.mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat j) =
      mid.mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat j) :=
    hMem _ ⟨by omega, by omega⟩ (fun hIn => by
      have h1 := hIn.1
      have h2 := hIn.2
      omega)
  rw [hEqMem, ← hMidData]
  exact (byteArrayRead_readByteArray mid (AccountView.dataPtr (S.slots.slotPtr i)) _ j
    (by omega)).symm

private theorem splBalance_of_midEnc {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {mid : SvmState} {i : Fin ms.length} {orig : ChainAcct}
    (hMid : readChainAcctFromSlot mid (S.slots.key i) (S.slots.slotPtr i)
      (c.acctOrEmpty (S.slots.key i)).executable = orig)
    (hSz : orig.data.size = 165) :
    splBalance mid (S.slots.slotPtr i) = orig.splAmount := by
  have hD : readByteArray mid (AccountView.dataPtr (S.slots.slotPtr i))
      (mid.readU64 (S.slots.slotPtr i + ABI.accDataLenOffset)).toNat = orig.data :=
    congrArg ChainAcct.data hMid
  have hLen : (mid.readU64 (S.slots.slotPtr i + ABI.accDataLenOffset)).toNat = 165 := by
    have hS := congrArg ByteArray.size hD
    rw [readByteArray_size, hSz] at hS
    exact hS
  have hFits := (S.facts i.val i.isLt).fits
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDp : (AccountView.dataPtr (S.slots.slotPtr i)).toNat = (S.slots.slotPtr i).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hRd := byteArrayReadU64_readByteArray mid (AccountView.dataPtr (S.slots.slotPtr i))
    (mid.readU64 (S.slots.slotPtr i + ABI.accDataLenOffset)).toNat 64 (by omega) (by omega)
  rw [hD] at hRd
  exact hRd.symm

/-- Concrete `VerifiedCpiHandler2.cpi_compose_spl` proof discharging `splModel.Validates` on
    `cpiChain` with REAL `defaultCpiHandler` SPL Token `TransferChecked` execution! -/
theorem cpiDepositEntry_validates_concrete :
    (cpiDepositHandler.splModel splDepositCall (cpiIn 25) 99 cpiChain.acctOrEmpty).Validates
      (fun _ _ => False) ⟨testPid, cpiMetas, cpiSigners⟩ cpiChain
      (cpiDepositEntry ACC_MEM_LO
        (serializeTx cpiChain cpiMetas cpiSigners (u64Ix 25) testPid)) := by
  rw [cpiDepositEntry_eq]
  let S0 := cpiSetup 25
  let S := StrictInput.Prefix.ofLocal 7 S0
  obtain ⟨w, _, hTime, hSpW, _, hwEq⟩ := clock_on_sPre (b := S.slots)
  refine cpiDepositHandler.cpi_compose_spl splDepositCall rfl
    cpiDepositHandler_safe cpiDepositHandler_bounded S
    (defaultCpiHandler_satisfies_cpiPolicyAgave testPid) rfl Err.invalidAccountData 99
    (by decide) hTime (hwEq ▸ rfl) (hwEq ▸ rfl) (hwEq ▸ rfl)
    (hSpW ▸ (by decide : splDepositCall.auth.minStack ≤ (STACK_MEM_HI - 40).toNat))
    (hSpW ▸ (by decide : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat))
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ _ h => h) ?_
  intro v res fs₁ fs₂ hEv _ _
  change cpiDepositHandler.toCpiUpdate2.eval (cpiIn 25) 99 = _ at hEv
  rw [cpi_eval_25] at hEv
  cases hEv
  let idx7 : Fin 7 → Fin cpiMetas.length := prefixIndex 7 (by decide)
  let mid := cpiDepositHandler.toCpiUpdate2.midState S.slots idx7 w
    [(8, 125), (16, 99)] [(8, 225), (16, 99)]
  have hMidEnc : Contract.Encodes cpiChain ⟨testPid, cpiMetas, cpiSigners⟩
      ((cpiDepositHandler.localModel (cpiIn 25) 99).apply cpiChain.acctOrEmpty) mid :=
    (cpiDepositHandler.toCpiUpdate2.run_to_mid_state cpiDepositHandler_safe
      cpiDepositHandler_bounded S.slots idx7 (fun j => S.full _ j.isLt)
      rfl 99 hTime cpi_eval_25).2
  have hMidUnfold : mid = Contract.writeWords (S.slots.dataPtr (idx7 1))
      (Contract.writeWords (S.slots.dataPtr (idx7 0)) w [(8, 125), (16, 99)])
      [(8, 225), (16, 99)] := rfl
  obtain ⟨m1, hm1⟩ := writeWords_eq_mem_update (S.slots.dataPtr (idx7 0)) w [(8, 125), (16, 99)]
  obtain ⟨m2, hm2⟩ := writeWords_eq_mem_update (S.slots.dataPtr (idx7 1))
    (Contract.writeWords (S.slots.dataPtr (idx7 0)) w [(8, 125), (16, 99)]) [(8, 225), (16, 99)]
  have hMidPlain : mid = { S0.slots.sPre with mem := m2, stackSp := STACK_MEM_HI - 40 } := by
    rw [hMidUnfold, hm2, hm1, hwEq]
    rfl
  have hMidFrame : MemStackOr S0.slots.sPre mid (dirtyData S0.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    (hTime.mem.weaken fun _ h => False.elim h).trans_same
      ((writeWords_slot_frame S0 [⟨0, by decide⟩, ⟨1, by decide⟩] ⟨0, by decide⟩
          (List.mem_cons_self ..) (size_patchFieldList 24 _) w [(8, 125), (16, 99)]
          (fits_put24 125 99)).trans_same
        (writeWords_slot_frame S0 [⟨0, by decide⟩, ⟨1, by decide⟩] ⟨1, by decide⟩
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (size_patchFieldList 24 _)
          (Contract.writeWords (S.slots.dataPtr (idx7 0)) w [(8, 125), (16, 99)])
          [(8, 225), (16, 99)] (fits_put24 225 99)))
  have hTi0 := S0.transferInputs (tok := ⟨2, by decide⟩) (src := ⟨3, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨5, by decide⟩) (auth := ⟨6, by decide⟩)
    (srcA := testSrcAcct 1000) (mintA := testMintAcct) (dstA := testDstAcct 100)
    (mintKey := testMintKey) (authKey := testAuthKey)
    (by decide) rfl rfl rfl rfl rfl cpiSplFacts
  have hTiGen := SplExitAuto.transferInputs_after S0
    (tok := ⟨2, by decide⟩) (src := ⟨3, by decide⟩) (mint := ⟨4, by decide⟩)
    (dst := ⟨5, by decide⟩) (auth := ⟨6, by decide⟩)
    (hTi0.toGeneral
      (S0.slotSpanDisjoint (i := ⟨3, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
        (by change 253 ≤ 88 + (S0.slots.acct ⟨3, by decide⟩).data.size + 10240
            omega)
        (by change 170 ≤ 88 + (S0.slots.acct ⟨4, by decide⟩).data.size + 10240
            omega))
      (S0.slotSpanDisjoint (i := ⟨5, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
        (by change 253 ≤ 88 + (S0.slots.acct ⟨5, by decide⟩).data.size + 10240
            omega)
        (by change 170 ≤ 88 + (S0.slots.acct ⟨4, by decide⟩).data.size + 10240
            omega)))
    rfl rfl hMidPlain hMidFrame (by decide)
  have hTiMid : TransferInputs mid (S0.slots.slotPtr 2) (S0.slots.slotPtr 3)
      (S0.slots.slotPtr 4) (S0.slots.slotPtr 5) (S0.slots.slotPtr 6) 25 6 :=
    { handler := hTiGen.handler, budget := hTiGen.budget, tokenSpan := hTiGen.tokenSpan,
      sourceSpan := hTiGen.sourceSpan, mintSpan := hTiGen.mintSpan, destSpan := hTiGen.destSpan,
      authoritySpan := hTiGen.authoritySpan, tokenKey := hTiGen.tokenKey, sourceOwner := hTiGen.sourceOwner,
      mintOwner := hTiGen.mintOwner, destOwner := hTiGen.destOwner, sourceSize := hTiGen.sourceSize,
      mintSize := hTiGen.mintSize, destSize := hTiGen.destSize, sourceWritable := hTiGen.sourceWritable,
      destWritable := hTiGen.destWritable, mintInitialized := hTiGen.mintInitialized,
      mintDecimals := hTiGen.mintDecimals, sourceInitialized := hTiGen.sourceInitialized,
      destInitialized := hTiGen.destInitialized, sourceMint := hTiGen.sourceMint, destMint := hTiGen.destMint,
      sourceNonNative := hTiGen.sourceNonNative, destNonNative := hTiGen.destNonNative,
      sourceAuthority := hTiGen.sourceAuthority, noMatchingDelegate := hTiGen.noMatchingDelegate,
      distinct := hTiGen.distinct, balanceDisjoint := hTiGen.balanceDisjoint,
      srcDstDisjoint := hTiGen.srcDstDisjoint, debit := hTiGen.debit, credit := hTiGen.credit,
      baseline := hTiGen.baseline, directMode := hTiGen.directMode, callerSlots := hTiGen.callerSlots,
      sourceSlotOk := hTiGen.sourceSlotOk, mintSlotOk := hTiGen.mintSlotOk,
      destSlotOk := hTiGen.destSlotOk, authSlotOk := hTiGen.authSlotOk,
      canonical := fun a ha b hb hEq => by
        have hk3 : accKey mid (S0.slots.slotPtr 3) = testSrcKey :=
          SplExitAuto.key_after S0 hMidFrame (i := ⟨3, by decide⟩) (by decide)
        have hk4 : accKey mid (S0.slots.slotPtr 4) = testMintKey :=
          SplExitAuto.key_after S0 hMidFrame (i := ⟨4, by decide⟩) (by decide)
        have hk5 : accKey mid (S0.slots.slotPtr 5) = testDstKey :=
          SplExitAuto.key_after S0 hMidFrame (i := ⟨5, by decide⟩) (by decide)
        have hk6 : accKey mid (S0.slots.slotPtr 6) = testAuthKey :=
          SplExitAuto.key_after S0 hMidFrame (i := ⟨6, by decide⟩) (by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl | rfl | rfl
        all_goals rcases hb with rfl | rfl | rfl | rfl
        all_goals first
          | (simp only [hk3, hk4, hk5, hk6] at hEq
             exact absurd hEq (by decide))
          | rfl }
  have hRoomMid : MathSpecs.StackRoom mid 377 := by
    rw [hMidPlain]
    exact ⟨by change 377 ≤ (STACK_MEM_HI - 40).toNat
              decide,
           by change (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat
              decide⟩
  have hSignerMid : SplTokenSpecs.accCallerSigner mid (S0.slots.slotPtr 6) = true := by
    have hPrivMid : mid.callerSlotPrivileges = S0.slots.sPre.callerSlotPrivileges := by
      rw [hMidPlain]
    have hNd6 := S0.slots.hNonDup ⟨6, by decide⟩ (S0.nonDup ⟨6, by decide⟩)
    exact (SplTokenSpecs.accCallerSigner_iff_mem_signers cpiChain cpiMetas cpiSigners (u64Ix 25)
      testPid S0.slots.hB hPrivMid (by decide) hNd6).mpr (by decide)
  obtain ⟨⟨⟩, post, hExec, hDeb, hCred⟩ := tokenTransferChecked_succeeds hTiMid hRoomMid hSignerMid
  have sent : splDepositCall.send (100, 200, 25) (125, 225) (Query.slotCursor S0.slots idx7) mid = .ok () post :=
    hExec.run
  refine ⟨post, (splDepositCall.run_token (p := Query.slotCursor S0.slots idx7) hTiMid.tokenKey).trans sent, ?_⟩
  have hNd3 := S0.slots.hNonDup ⟨3, by decide⟩ (S0.nonDup ⟨3, by decide⟩)
  have hNd5 := S0.slots.hNonDup ⟨5, by decide⟩ (S0.nonDup ⟨5, by decide⟩)
  have hMid3 : readChainAcctFromSlot mid (S0.slots.key ⟨3, by decide⟩) (S0.slots.slotPtr 3)
      (cpiChain.acctOrEmpty (S0.slots.key ⟨3, by decide⟩)).executable = testSrcAcct 1000 :=
    (hMidEnc 3 (by decide) (by decide) hNd3).trans localModel_apply_src
  have hMid5 : readChainAcctFromSlot mid (S0.slots.key ⟨5, by decide⟩) (S0.slots.slotPtr 5)
      (cpiChain.acctOrEmpty (S0.slots.key ⟨5, by decide⟩)).executable = testDstAcct 100 :=
    (hMidEnc 5 (by decide) (by decide) hNd5).trans localModel_apply_dst
  obtain ⟨hSA, hSI, hSM, hSO, _, hSDO, hSD⟩ := cpiSrc_props
  obtain ⟨hDA, hDI, hDM, hDO, _, hDDO, hDD⟩ := cpiDst_props
  have hSrcBalMid : splBalance mid (S0.slots.slotPtr 3) = 1000 :=
    (splBalance_of_midEnc S0 (i := ⟨3, by decide⟩) hMid3 (size_patchFieldList 165 _)).trans hSA
  have hDstBalMid : splBalance mid (S0.slots.slotPtr 5) = 100 :=
    (splBalance_of_midEnc S0 (i := ⟨5, by decide⟩) hMid5 (size_patchFieldList 165 _)).trans hDA
  have hV1Ok : CPI.splTokenTransferV1
      (Contract.toSplTokenAccountV1 ((cpiDepositHandler.localModel (cpiIn 25) 99).apply
        cpiChain.acctOrEmpty testSrcKey))
      (Contract.toSplTokenAccountV1 ((cpiDepositHandler.localModel (cpiIn 25) 99).apply
        cpiChain.acctOrEmpty testDstKey))
      (Contract.toPubkeyWords testAuthKey) true 25 =
      .ok ({ Contract.toSplTokenAccountV1 (testSrcAcct 1000) with amount := 975 },
           { Contract.toSplTokenAccountV1 (testDstAcct 100) with amount := 125 }) := by
    rw [localModel_apply_src, localModel_apply_dst]
    have hOwnS : (testSrcAcct 1000).owner = splTokenProgId := rfl
    have hOwnD : (testDstAcct 100).owner = splTokenProgId := rfl
    have hKeyS : (testSrcAcct 1000).key = testSrcKey := rfl
    have hKeyD : (testDstAcct 100).key = testDstKey := rfl
    have hTokW : Contract.toPubkeyWords splTokenProgId = CPI.TOKEN_PROGRAM_ID_WORDS := rfl
    simp only [Contract.toSplTokenAccountV1, CPI.splTokenTransferV1, hOwnS, hOwnD, hKeyS, hKeyD,
      hTokW, hSI.2.1, hDI.2.1, hSM, hDM, hSO, hDO, hSA, hDA, hSI.2.2, hDI.2.2, hSDO, hDDO, hSD, hDD,
      ne_eq, not_true_eq_false, or_self, ite_false, false_and, decide_true,
      show (1 : UInt8) ≠ 0 from by decide, show (1 : UInt8) ≠ 2 from by decide,
      show ¬((1000 : UInt64) < 25) from by decide,
      show ¬(UInt64.toNat 100 + UInt64.toNat 25 ≥ 2 ^ 64) from by decide,
      show Contract.toPubkeyWords testSrcKey ≠ Contract.toPubkeyWords testDstKey from by decide,
      show (1000 : UInt64) - 25 = 975 from rfl, show (100 : UInt64) + 25 = 125 from rfl,
      Bool.not_true, Bool.false_eq_true]
  refine splDepositCall.contract_writeback ?_
  change Query.CpiUpdate2.CpiWriteback cpiChain ⟨testPid, cpiMetas, cpiSigners⟩ _ _
    (Contract.splTransfer _ testSrcKey testDstKey 25) mid post
  refine Query.CpiUpdate2.CpiWriteback.of_splTokenTransferV1 hMidEnc
    (by rw [localModel_apply_src]
        rfl)
    (by rw [localModel_apply_dst]
        rfl)
    (by decide)
    (by rw [localModel_apply_src]
        exact hSI)
    (by rw [localModel_apply_dst]
        exact hDI)
    (by rw [localModel_apply_src, localModel_apply_dst, hSM, hDM])
    (by rw [localModel_apply_src, hSO])
    hV1Ok ?_
  dsimp only
  intro q hq wr nd
  have hDisjSlot : ∀ j : Fin 7, j.val < 2 →
      metaIsWritable cpiMetas (S0.slots.key j) = true →
      (cpiChain.acctOrEmpty (S0.slots.key j)).data.size = 24 →
      readChainAcctFromSlot post (S0.slots.key j) (S0.slots.slotPtr j)
        (cpiChain.acctOrEmpty (S0.slots.key j)).executable =
      readChainAcctFromSlot mid (S0.slots.key j) (S0.slots.slotPtr j)
        (cpiChain.acctOrEmpty (S0.slots.key j)).executable := by
    intro j hj2 hWrJ hSzOrig
    have hDirty := hExec.mem.weaken (S0.transferWrites_dirty
      (src := ⟨3, by decide⟩) (dst := ⟨5, by decide⟩)
      (dirty := [⟨3, by decide⟩, ⟨5, by decide⟩]) (by decide) (by decide)
      (by change 72 ≤ (patchFieldList 165 _).size
          rw [size_patchFieldList 165 _]
          omega)
      (by change 72 ≤ (patchFieldList 165 _).size
          rw [size_patchFieldList 165 _]
          omega))
    have hClean : j ∉ [⟨3, by decide⟩, ⟨5, by decide⟩] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
      omega
    have hUnch : AccMemUnchanged post mid (S0.slots.slotPtr j) 112 :=
      (AgaveAuto.cleanSlot_unchanged hDirty
        (FrameAuto.slot_base_span (by
          change 112 ≤ 88 + (S0.slots.acct j).data.size + 10240
          omega))
        (S0.nonDup j) hClean).symm
    have hMidLen24 : (mid.readU64 (S0.slots.slotPtr j + ABI.accDataLenOffset)).toNat = 24 := by
      have hMidJ := hMidEnc j.val j.isLt hWrJ (S0.slots.hNonDup j (S0.nonDup j))
      have hD := congrArg (fun a => a.data.size) hMidJ
      simp only [readChainAcctFromSlot, readByteArray_size] at hD
      have hMeta := ((cpiDepositHandler.localModel (cpiIn 25) 99).metadata
        cpiChain.acctOrEmpty (S0.slots.key j)).2.2.2
      have hPtrEq : accPtr ACC_MEM_LO (txAccSpecs cpiChain cpiMetas cpiSigners) j.val =
          S0.slots.slotPtr j := rfl
      rw [hPtrEq] at hD
      exact hD.trans (hMeta.trans hSzOrig)
    have hFitsj := (S0.facts j.val j.isLt).fits
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h112 : (112 : UInt64).toNat = 112 := rfl
    exact LeanSVM.Verify.HandlerCpiWriteback.readChainAcctFromSlot_eq_of_mem (by omega)
      fun x hx1 hx2 => hUnch x ⟨hx1, by omega⟩
  match q, hq with
  | 0, _ => exact Or.inr (Or.inr ⟨(by decide : testVaultKey ≠ testSrcKey),
      (by decide : testVaultKey ≠ testDstKey), hDisjSlot ⟨0, by decide⟩ (by decide) rfl (size_patchFieldList 24 _)⟩)
  | 1, _ => exact Or.inr (Or.inr ⟨(by decide : testPoolKey ≠ testSrcKey),
      (by decide : testPoolKey ≠ testDstKey), hDisjSlot ⟨1, by decide⟩ (by decide) rfl (size_patchFieldList 24 _)⟩)
  | 2, _ => exact absurd wr (by decide : metaIsWritable cpiMetas splTokenProgId ≠ true)
  | 3, _ =>
    left
    refine ⟨rfl, readChainAcctFromSlot_transfer_balance S0 (i := ⟨3, by decide⟩) hMid3
      (size_patchFieldList 165 _) (by rw [hDeb, hSrcBalMid]
                                      rfl)
      (transfer_slot_mem_outside S0 (i := ⟨3, by decide⟩) (j := ⟨5, by decide⟩)
        hTiMid.srcDstDisjoint hExec.mem)⟩
  | 4, _ => exact absurd wr (by decide : metaIsWritable cpiMetas testMintKey ≠ true)
  | 5, _ =>
    right
    left
    refine ⟨rfl, readChainAcctFromSlot_transfer_balance S0 (i := ⟨5, by decide⟩) hMid5
      (size_patchFieldList 165 _) (by rw [hCred, hDstBalMid]
                                      rfl)
      (transfer_slot_mem_outside S0 (i := ⟨5, by decide⟩) (j := ⟨3, by decide⟩)
        hTiMid.srcDstDisjoint.symm (hExec.mem.weaken fun _ h => h.symm))⟩
  | 6, _ => exact absurd wr (by decide : metaIsWritable cpiMetas testAuthKey ≠ true)
  | n + 7, hq => exact absurd hq (by omega : ¬(n + 7 < 7))

/-- Concrete `VerifiedCpiHandler2.cpi_checked_result` instance with the CPI `splModel.Validates`
    premise completely discharged via `cpiDepositEntry_validates_concrete`. -/
theorem cpiDepositEntry_cpi_checked_result_concrete {sz hex}
    (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input}
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art cpiDepositEntry lowerPriv xIn
        (serializeTx cpiChain cpiMetas cpiSigners (u64Ix 25) testPid) ∨
      DirectRuntimeObligations art cpiDepositEntry lowerPriv xIn
        (serializeTx cpiChain cpiMetas cpiSigners (u64Ix 25) testPid)) :
    Contract.CheckedResult art xIn
      (cpiDepositHandler.splModel splDepositCall (cpiIn 25) 99 cpiChain.acctOrEmpty)
      (fun _ _ => False) ⟨testPid, cpiMetas, cpiSigners⟩ cpiChain :=
  cpiDepositEntry_cpi_checked_result art (StrictInput.Prefix.ofLocal 7 (cpiSetup 25)) 99
    (by decide) cpiDepositEntry_validates_concrete ptr obs

/-- End-to-end `serializeTx` -> `cpiDepositEntry` (with real `defaultCpiHandler`) -> `commitTx`
    witness proving BOTH local updates (vault `100 -> 125`, pool `200 -> 225`, slot `99`) AND
    real SPL Token debit/credit balance changes (`src: 1000 -> 975`, `dst: 100 -> 125`). -/
theorem cpiDepositEntry_exec_commit :
    ∃ post : SvmState,
      cpiDepositEntry ACC_MEM_LO
        (serializeTx cpiChain cpiMetas cpiSigners (u64Ix 25) testPid) = .ok () post ∧
      let cPost := commitTx cpiChain cpiMetas cpiSigners post
      byteArrayReadU64 (cPost.acctOrEmpty testVaultKey).data 8 = 125 ∧
      byteArrayReadU64 (cPost.acctOrEmpty testPoolKey).data 8 = 225 ∧
      (cPost.acctOrEmpty testSrcKey).splAmount = 975 ∧
      (cPost.acctOrEmpty testDstKey).splAmount = 125 := by
  have hVal := cpiDepositEntry_validates_concrete
  obtain ⟨hSA, _, _, _, _, _, _⟩ := cpiSrc_props
  obtain ⟨hDA, _, _, _, _, _, _⟩ := cpiDst_props
  have hEv' : cpiDepositHandler.eval (cpiIn 25) 99 =
      .ok ((100, 200, 25), (125, 225), [(8, 125), (16, 99)], [(8, 225), (16, 99)]) := cpi_eval_25
  have hEn : (cpiDepositHandler.splModel splDepositCall (cpiIn 25) 99 cpiChain.acctOrEmpty).Enabled
      (fun _ _ => False) ⟨testPid, cpiMetas, cpiSigners⟩ cpiChain.acctOrEmpty := by
    simp only [VerifiedCpiHandler2.splModel, VerifiedCpiHandler2.cpiModel,
      VerifiedCpiHandler2.splBody, VerifiedCpiHandler.ofExcept, Contract.Enabled]
    refine ⟨?_, ?_, ?_⟩
    · simp only [VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel, cpi_eval_25,
        Query.CpiUpdate2.localContract, Contract.Enabled]
      refine ⟨Contract.words_enabled (by decide) rfl (by
          change Contract.Fits (mkVaultData VAULT_MAGIC 100 0).size _
          rw [mkVaultData, size_patchFieldList 24 _]
          exact fits_put24 125 99),
        Contract.words_enabled (by decide) (by
          simp only [Contract.words, Contract.apply, cpiChain, mkChain, testPoolAcct]
          rfl) (by
          simp only [Contract.words, Contract.apply, cpiChain, mkChain, testPoolAcct, mkVaultData]
          exact fits_put24 225 99)⟩
    · refine ⟨fun k hk => by
          have hk' : testSrcKey = k ∨ testDstKey = k := by
            simp only [SplTransferCall.childScope, splDepositCall, Query.inputs, prefixIndex,
              cpiMetas, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
              Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, and_false,
              or_false, false_or, and_true] at hk
            exact hk
          rcases hk' with rfl | rfl
          all_goals decide,
        fun k hk => by
          simp only [SplTransferCall.childScope, splDepositCall, Query.inputs, prefixIndex,
            cpiMetas, List.mem_cons, List.not_mem_nil, or_false] at hk
          subst hk
          exact Or.inl (by decide)⟩
    · rw [hEv']
      dsimp only
      rw [splDepositCall.contract_enabled_token rfl]
      change (Contract.splTransfer _ testSrcKey testDstKey 25).Enabled _ _ _
      rw [Contract.splTransfer_enabled, localModel_apply_src, localModel_apply_dst, hSA, hDA]
      refine ⟨by decide, by decide, by decide, by decide, rfl, ?_, by decide, rfl, ?_⟩
      · rw [show (testSrcAcct 1000).data.size = 165 from size_patchFieldList 165 _]
        omega
      · rw [show (testDstAcct 100).data.size = 165 from size_patchFieldList 165 _]
        omega
  cases hRun : cpiDepositEntry ACC_MEM_LO
      (serializeTx cpiChain cpiMetas cpiSigners (u64Ix 25) testPid) with
  | err e post =>
    rw [hRun] at hVal
    cases hVal with
    | err hNotEn => exact absurd hEn hNotEn
  | ok u post =>
    cases u
    rw [hRun] at hVal
    cases hVal with
    | ok _ hEnc =>
      let midA := (cpiDepositHandler.localModel (cpiIn 25) 99).apply cpiChain.acctOrEmpty
      let postA := (Contract.splTransfer midA testSrcKey testDstKey 25).apply midA
      have hCommitAt : ∀ k, metaIsWritable cpiMetas k = true → ((postA k).lamports == 0) = false →
          (commitTx cpiChain cpiMetas cpiSigners post).acctOrEmpty k = postA k := by
        intro k hWr hNZ
        have hCom := congrFun (Contract.commit_eq hEnc) k
        dsimp only [Chain.acctOrEmpty]
        rw [hCom]
        unfold Contract.commit
        have hApp : (cpiDepositHandler.splModel splDepositCall (cpiIn 25) 99
            cpiChain.acctOrEmpty).apply cpiChain.acctOrEmpty k = postA k := by
          simp only [postA, midA, VerifiedCpiHandler2.splModel, VerifiedCpiHandler2.cpiModel,
            VerifiedCpiHandler2.splBody, VerifiedCpiHandler.ofExcept, SplTransferCall.contract,
            guardContract, Contract.apply, hEv']
          rfl
        rw [hApp]
        simp only [hWr, hNZ, Bool.false_eq_true, ite_true, ite_false]
      have hLamNe : ∀ {k a}, postA k = a → (a.lamports == 0) = false →
          ((postA k).lamports == 0) = false := fun h h0 => h ▸ h0
      have hV : postA testVaultKey = _ :=
        (Contract.splTransfer_apply_other (by decide) (by decide)).trans localModel_apply_vault
      have hP : postA testPoolKey = _ :=
        (Contract.splTransfer_apply_other (by decide) (by decide)).trans localModel_apply_pool
      have hS : postA testSrcKey =
          { testSrcAcct 1000 with data := patch (testSrcAcct 1000).data 64 (u64ToLeBytes 975) } := by
        simp only [postA, midA, Contract.splTransfer, Contract.apply, localModel_apply_src, hSA,
          show testSrcKey ≠ testDstKey from by decide, ite_true, ite_false]
        rfl
      have hD : postA testDstKey =
          { testDstAcct 100 with data := patch (testDstAcct 100).data 64 (u64ToLeBytes 125) } := by
        simp only [postA, midA, Contract.splTransfer, Contract.apply, localModel_apply_dst, hDA,
          show testDstKey ≠ testSrcKey from by decide, ite_true, ite_false]
        rfl
      refine ⟨post, rfl, ?_, ?_, ?_, ?_⟩
      · rw [hCommitAt testVaultKey (by decide) (hLamNe hV rfl), hV]
        rfl
      · rw [hCommitAt testPoolKey (by decide) (hLamNe hP rfl), hP]
        rfl
      · rw [hCommitAt testSrcKey (by decide) (hLamNe hS rfl), hS]
        exact Contract.byteArrayReadU64_patch_u64 (by
          rw [show (testSrcAcct 1000).data.size = 165 from size_patchFieldList 165 _]
          omega)
      · rw [hCommitAt testDstKey (by decide) (hLamNe hD rfl), hD]
        exact Contract.byteArrayReadU64_patch_u64 (by
          rw [show (testDstAcct 100).data.size = 165 from size_patchFieldList 165 _]
          omega)

/-- Real rejection witness: `cpiDepositEntry` rejects a zero deposit (`amt = 0`) on `serializeTx`
    before invoking SPL Token CPI. -/
theorem cpiDepositEntry_rejects_zero :
    ∃ e post,
      cpiDepositEntry ACC_MEM_LO
        (serializeTx cpiChain cpiMetas cpiSigners (u64Ix 0) testPid) = .err e post := by
  let S0 := cpiSetup 0
  let S := StrictInput.Prefix.ofLocal 7 S0
  obtain ⟨w, _, hTime, hSpW, _, hwEq⟩ := clock_on_sPre (b := S.slots)
  have hVal := cpiDepositHandler.cpi_compose_spl splDepositCall rfl
    cpiDepositHandler_safe cpiDepositHandler_bounded S
    (defaultCpiHandler_satisfies_cpiPolicyAgave testPid) rfl Err.invalidAccountData 99
    (by decide) hTime (hwEq ▸ rfl) (hwEq ▸ rfl) (hwEq ▸ rfl)
    (hSpW ▸ (by decide : splDepositCall.auth.minStack ≤ (STACK_MEM_HI - 40).toNat))
    (hSpW ▸ (by decide : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat))
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ _ h => h)
    (fun _ _ _ _ hEv => by
      change cpiDepositHandler.toCpiUpdate2.eval (cpiIn 0) 99 = _ at hEv
      rw [cpi_eval_0] at hEv
      cases hEv)
  have hSer : S.slots.sPre = serializeTx cpiChain cpiMetas cpiSigners (u64Ix 0) testPid := rfl
  rw [← cpiDepositEntry_eq, hSer] at hVal
  cases hRun : cpiDepositEntry ACC_MEM_LO
      (serializeTx cpiChain cpiMetas cpiSigners (u64Ix 0) testPid) with
  | ok u post =>
    cases u
    rw [hRun] at hVal
    cases hVal with
    | ok hEn _ =>
      exfalso
      simp only [VerifiedCpiHandler2.splModel, VerifiedCpiHandler2.cpiModel,
        VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel, Contract.Enabled] at hEn
      have hLoc := hEn.1
      rw [cpi_eval_0] at hLoc
      exact Bool.noConfusion hLoc
  | err e post => exact ⟨e, post, rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCheckedResultCpiTest."

end LeanSVM.Verify.DslCheckedResultCpiTest
