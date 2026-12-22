import LeanSVM.Verify.DslCloseExt
import LeanSVM.Svm.WitnessKit
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslCloseExtTest

End-to-end verification and live strict 0-heap sBPF v3 certification for `lean-svm#141`:
1. Dup-resolved silent close-with-tombstone (`dest == owner` via `DupRole.dupOf 0`):
   verifies `owner.lamports' = owner.lamports + target.lamports`, `target` reaped to `none`
   with `MAGIC_CLOSED` tombstone written last, `post.logs = []`, frame on `kOther`, and
   rejection when `target` aliases `owner`/`dest`.
2. Composable conditional close-as-a-step (`VerifiedCloseStage` composing a vault-update
   `prefixStage` with conditional receipt close-on-zero):
   verifies both the close branch (`newRecSh == 0`) and the in-place update branch
   (`newRecSh > 0`) with exact state, frame on `kOther`, and `post.logs = []`.
3. Strict 0-heap sBPF v3 certification (`compileEntrypointCertifiedStrict`) for both
   `closeToOwnerEntry` and `vaultWithdrawCloseEntry`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCloseExtTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslCloseSilent LeanSVM.Verify.DslPostStage
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.DslCloseExt LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward TxCommitFrame LeanSVM.Svm.WitnessKit

deriving instance DecidableEq for ChainAcct

private def kPid : Pubkey := ⟨0x1410, 0, 0, 1⟩
private def kOwner : Pubkey := ⟨0x2410, 0, 0, 2⟩
private def kTarget : Pubkey := ⟨0x3410, 0, 0, 3⟩
private def kOther : Pubkey := ⟨0x4410, 0, 0, 4⟩
private def kVault : Pubkey := ⟨0x5410, 0, 0, 5⟩
private def kReceipt : Pubkey := ⟨0x6410, 0, 0, 6⟩

private def MAGIC_OPEN : UInt64 := 0x4F50454E00000001
private def MAGIC_CLOSED : UInt64 := 0x434C4F5345440001

private def mkWords2 (w0 w1 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes w0 ++ u64ToLeBytes w1).toArray

private def mkWords3 (w0 w1 w2 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes w0 ++ u64ToLeBytes w1 ++ u64ToLeBytes w2).toArray

private def mkWords4 (w0 w1 w2 w3 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes w0 ++ u64ToLeBytes w1 ++ u64ToLeBytes w2 ++ u64ToLeBytes w3).toArray

/-! ### 1. Dup-Resolved Close-to-Owner (`dest == owner` via `DupRole.dupOf 0`) -/

@[inline] def closeDupRoles (i : Fin 4) : DupRole :=
  if i.val = 2 then .dupOf 0 else .distinct

theorem closeDupRoles_wf : DupRole.WellFormed closeDupRoles := by
  intro i
  match i with
  | ⟨0, _⟩ => trivial
  | ⟨1, _⟩ => trivial
  | ⟨2, _⟩ => exact ⟨Nat.zero_lt_two, rfl⟩
  | ⟨3, _⟩ => trivial

private def ownerSpec4 : AccountSpec (Fin 4) := { signer := true, writable := true }
private def targetSpec4 : AccountSpec (Fin 4) := { writable := true, owner := .program, minSize := 32 }
private def destSpec4 : AccountSpec (Fin 4) := { writable := true }

def closeToOwnerHandler : VerifiedCloseTombstone (Fin 4) 8 UInt64 Unit where
  target := 1
  dest := 2
  specs := [(0, ownerSpec4), (1, targetSpec4), (2, destSpec4)]
  distinct := [(1, 2)]
  tombstoneOff := 0
  tombstone := MAGIC_CLOSED
  tombstone_ne := by decide
  read := do
    let m ← Query.word 1 0
    Query.check (m == MAGIC_OPEN) (Err.custom 1)
    return m
  compute := fun _ _ => Query.Scalar.pure ()
  clearFields := fun _ _ _ => zeroFillWrites 8 2 LeanSVM.Writes.nil

theorem closeToOwner_bounded : closeToOwnerHandler.toSilent.Bounded :=
  closeToOwnerHandler.toSilent.bounded (fun p hp => by
    simp only [VerifiedCloseTombstone.toSilent, closeToOwnerHandler,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals decide) (fun x _ hSat _ => by
    have h1 := UInt64.le_iff_toNat_le.mp
      ((hSat (1, targetSpec4) (by simp [VerifiedCloseTombstone.toSilent, closeToOwnerHandler])).minSize
        (by decide))
    change 32 ≤ (UInt64.ofNat (x.acct 1).data.size).toNat at h1
    simp only [VerifiedCloseTombstone.toSilent, closeToOwnerHandler, Query.word, Query.check,
      Query.Fits, Bind.bind, Query.bind, Pure.pure, Query.pure]
    exact ⟨by change 0 + 8 ≤ _
              omega, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

theorem closeToOwner_safe : closeToOwnerHandler.toSilent.Safe :=
  closeToOwnerHandler.toSilent.safe (specT := targetSpec4) (specD := destSpec4)
    (Or.inl (by simp [VerifiedCloseTombstone.toSilent, closeToOwnerHandler]))
    (by simp [VerifiedCloseTombstone.toSilent, closeToOwnerHandler]) rfl rfl
    (by simp [VerifiedCloseTombstone.toSilent, closeToOwnerHandler]) rfl
    (fun _ _ _ _ _ _ _ _ _ => by
      change Contract.Fits 32 (writesSnoc (zeroFillWrites 8 2 LeanSVM.Writes.nil) 0 MAGIC_CLOSED).words
      have hZ : Contract.Fits 32 (zeroFillWrites 8 2 LeanSVM.Writes.nil).words :=
        zeroFillWrites_fits (by decide) (by decide) (fun _ hf => nomatch hf)
      intro w hw
      simp only [writesSnoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hwZ | rfl
      · exact hZ w hwZ
      · decide)

private def mkOwnerAcct : ChainAcct :=
  { key := kOwner, owner := Pubkey.zero, lamports := 1_000_000, data := ByteArray.empty }

private def mkTargetAcct : ChainAcct :=
  { key := kTarget, owner := kPid, lamports := 500_000,
    data := mkWords4 MAGIC_OPEN 111 222 0xBEEF }

private def mkOtherAcct : ChainAcct :=
  { key := kOther, owner := kPid, lamports := 777_000,
    data := mkWords2 0xCAFE 0 }

private def dupCloseChain : Chain :=
  mkChain [(kOwner, mkOwnerAcct), (kTarget, mkTargetAcct), (kOther, mkOtherAcct)] 10

/-- Real Solana tx where slot 2 (`dest`) is a duplicate of slot 0 (`owner`)! -/
private def dupCloseMetas : List TxAccMeta :=
  [⟨kOwner, true⟩, ⟨kTarget, true⟩, ⟨kOwner, true⟩, ⟨kOther, false⟩]

private def dupCloseIx : ByteArray := ByteArray.mk (u64ToLeBytes 0).toArray

private theorem dupCloseBounds : AgaveTxBounds dupCloseChain dupCloseMetas [kOwner] dupCloseIx := by
  refine ⟨by decide, fun m hm => ?_, by decide⟩
  simp only [dupCloseMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  all_goals decide

private def dupCloseResIdx : Fin 4 → Fin dupCloseMetas.length
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩

private theorem dupCloseResIdx_ok :
    ResolvedIndexOk (canonical dupCloseBounds kPid) (by decide) closeDupRoles dupCloseResIdx := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  · match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => exact Or.inr ⟨rfl, rfl, rfl⟩
    | ⟨3, _⟩ => rfl

/-- End-to-end witness for `#141` part 1 (`dest == owner` dup stub):
    closes `kTarget` into signing `kOwner` (slot 2 aliased to slot 0), transfers exact lamports
    (`1_000_000 + 500_000 = 1_500_000`), reaps `kTarget` to `none`, writes `MAGIC_CLOSED`
    tombstone last, leaves `kOther` completely untouched, and emits 0 logs! -/
theorem witness_close_dest_aliases_owner :
    let st := serializeTx dupCloseChain dupCloseMetas [kOwner] dupCloseIx kPid
    let r := closeToOwnerHandler.entryWithDupNoClock closeDupRoles Err.invalidAccountData ACC_MEM_LO st
    let cPost := commitStep dupCloseChain ⟨kPid, dupCloseMetas, [kOwner]⟩ r
    (∃ post, r = .ok () post ∧ post.logs = []) ∧
    cPost.accts kTarget = none ∧
    (cPost.acctOrEmpty kOwner).lamports = 1_500_000 ∧
    cPost.accts kOther = dupCloseChain.accts kOther ∧
    (∀ (j : Nat) (hj : j < 8),
      byteArrayRead ((closeToOwnerHandler.model
        (Query.inputs dupCloseChain dupCloseMetas [kOwner] dupCloseIx kPid dupCloseResIdx) 0).apply
          dupCloseChain.acctOrEmpty kTarget).data j = (u64ToLeBytes MAGIC_CLOSED)[j]'hj) := by
  let b := canonical dupCloseBounds kPid
  let st := serializeTx dupCloseChain dupCloseMetas [kOwner] dupCloseIx kPid
  have hEqR : ∀ s, closeToOwnerHandler.entryWithDupNoClock closeDupRoles Err.invalidAccountData ACC_MEM_LO s =
      closeToOwnerHandler.toSilent.entryWithDup closeDupRoles noClock Err.invalidAccountData ACC_MEM_LO s :=
    fun _ => rfl
  dsimp only
  rw [hEqR st]
  have hTime : TxExecState (fun _ => False) noClock { b.sPre with stackSp := st.stackSp } 0 st :=
    ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  have hVal := verify_close_silent_withDup closeToOwnerHandler.toSilent closeToOwner_safe
    closeToOwner_bounded b (by decide) (by decide) closeDupRoles_wf dupCloseResIdx_ok
    st.stackSp 0 Err.invalidAccountData hTime
  have hStEq : ({ b.sPre with stackSp := st.stackSp } : SvmState) = st := rfl
  rw [hStEq] at hVal
  let x := Query.inputs dupCloseChain dupCloseMetas [kOwner] dupCloseIx kPid dupCloseResIdx
  have hEv : closeToOwnerHandler.eval x 0 =
      .ok (writesSnoc (zeroFillWrites 8 2 LeanSVM.Writes.nil) 0 MAGIC_CLOSED).words := by
    refine (closeToOwnerHandler.toSilent.toCloseModel.eval_ok x 0 _).mpr
      ⟨by decide, by decide, MAGIC_OPEN, ?_, (), rfl, rfl⟩
    refine (guardedRead_eval_ok_iff ..).mpr ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [VerifiedCloseTombstone.toSilent, closeToOwnerHandler,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact AccountSpec.Sat.mk (fun _ => rfl) (fun _ => rfl) trivial
          (fun h => absurd h (by decide)) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      · exact AccountSpec.Sat.mk (fun _ => rfl) (fun h => Bool.noConfusion h) rfl
          (fun _ => by decide) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      · exact AccountSpec.Sat.mk (fun _ => rfl) (fun h => Bool.noConfusion h) trivial
          (fun h => absurd h (by decide)) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    · intro p hp
      simp only [VerifiedCloseTombstone.toSilent, closeToOwnerHandler,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      decide
    · have hM : byteArrayReadU64 mkTargetAcct.data 0 = MAGIC_OPEN := by decide
      simp only [VerifiedCloseTombstone.toSilent, closeToOwnerHandler, Query.word, Query.check,
        Bind.bind, Query.bind, Except.bind, Pure.pure, Query.pure,
        show x.acct 1 = mkTargetAcct from rfl, show (0 : UInt64).toNat = 0 from rfl,
        hM, beq_self_eq_true, ↓reduceIte]
  have hEx := closeToOwnerHandler.toSilent.exact (c := dupCloseChain) (ms := dupCloseMetas)
    (sg := [kOwner]) (ix := dupCloseIx) (pid := kPid) closeToOwner_safe dupCloseResIdx 0
  have hOut := outcome_of_validates hVal
  have hIff := Exact.outcome_iff hEx hOut
  have hOkB : (closeToOwnerHandler.toSilent.eval x 0).isOk = true := by
    rw [show closeToOwnerHandler.toSilent.eval x 0 = closeToOwnerHandler.eval x 0 from rfl, hEv]
    rfl
  have hCom := hIff.2.2.2 hOkB
  have hRoute : closeToOwnerHandler.toSilent.entryWithDup closeDupRoles noClock Err.invalidAccountData
      ACC_MEM_LO st = closeToOwnerHandler.toSilent.run noClock (Query.slotCursor b dupCloseResIdx) st :=
    withPrefixWithDup_valid_slotBundle (st := st) b (by decide) (by decide)
      closeDupRoles_wf dupCloseResIdx_ok rfl Err.invalidAccountData _
  have hPerf := closeToOwnerHandler.toSilent.performs_silent (clock := noClock) (slot := 0)
    closeToOwner_bounded b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b dupCloseResIdx dupCloseResIdx_ok.nonDupRes
      (MemStackOr.refl _ _) hIx)
    rfl
    (by have info := b.slot_info (dupCloseResIdx_ok.nonDupRes 1)
        exact (fwd_lamports ..).run.trans (congrArg (fun v => SvmStep.ok v st) info.2.2.2.2.2.1))
    (by have info := b.slot_info (dupCloseResIdx_ok.nonDupRes 2)
        exact (fwd_lamports ..).run.trans (congrArg (fun v => SvmStep.ok v st) info.2.2.2.2.2.1))
  have hPostLogs : ∃ post,
      closeToOwnerHandler.toSilent.entryWithDup closeDupRoles noClock Err.invalidAccountData ACC_MEM_LO st =
        .ok () post ∧ post.logs = [] := by
    rw [show closeToOwnerHandler.toSilent.eval x 0 = closeToOwnerHandler.eval x 0 from rfl, hEv] at hPerf
    dsimp only [VerifiedCloseHandlerSilent.PerformsSilent] at hPerf
    rw [VerifiedCloseHandlerSilent.wordStores_tailSilent_eq] at hPerf
    refine ⟨_, hRoute.trans hPerf, ?_⟩
    exact (closePostState_logs (b.slotPtr (dupCloseResIdx 1)) (b.slotPtr (dupCloseResIdx 2))
      (writesSnoc (zeroFillWrites 8 2 LeanSVM.Writes.nil) 0 MAGIC_CLOSED).words
      (x.acct 1).lamports (x.acct 2).lamports st).trans rfl
  refine ⟨hPostLogs, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [hCom]
    exact closeToOwnerHandler.toSilent.toCloseModel.reaped closeToOwner_safe dupCloseResIdx 0 ⟨_, hEv⟩
  · unfold Chain.acctOrEmpty
    change (match (commitStep dupCloseChain ⟨kPid, dupCloseMetas, [kOwner]⟩
        (closeToOwnerHandler.toSilent.entryWithDup closeDupRoles noClock Err.invalidAccountData
          ACC_MEM_LO st)).accts kOwner with
      | some a => a
      | none => { key := kOwner, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty }).lamports = 1_500_000
    rw [hCom]
    have hMod : closeToOwnerHandler.toSilent.model x 0 =
        Query.Close.contract kTarget kOwner 500_000
          (.ok (writesSnoc (zeroFillWrites 8 2 LeanSVM.Writes.nil) 0 MAGIC_CLOSED).words) := by
      unfold VerifiedCloseHandlerSilent.model Query.Close.model
      change Query.Close.contract kTarget kOwner 500_000 (closeToOwnerHandler.eval x 0) = _
      rw [hEv]
    rw [hMod]
    have hNeOT : kOwner ≠ kTarget := by decide
    have hWrO : metaIsWritable dupCloseMetas kOwner = true := by decide
    simp only [Contract.commit, Query.Close.contract, Contract.apply, hWrO, hNeOT, ↓reduceIte,
      Contract.words_lamports,
      show (dupCloseChain.acctOrEmpty kOwner).lamports = 1_000_000 from rfl]
    decide
  · exact closeToOwnerHandler.toSilent.nonTarget_unchanged x 0 hOut (by decide) (by decide)
      (fun r hr => by
        have hO : dupCloseChain.accts kOther = some mkOtherAcct := by decide
        rw [hO] at hr
        cases hr
        decide)
  · have hT := (closeToOwnerHandler.tombstone_final_data (c := dupCloseChain) hEv hj (by decide)).1
    change byteArrayRead ((closeToOwnerHandler.model x 0).apply dupCloseChain.acctOrEmpty (x.key 1)).data
        (0 + j) = (u64ToLeBytes MAGIC_CLOSED)[j]'hj at hT
    rw [Nat.zero_add] at hT
    exact hT

/-- Negative test: if `target` (slot 1, `.distinct`) is aliased with `owner` (slot 0),
    `entryWithDupNoClock` rejects (cannot return `.ok`)! -/
theorem witness_aliased_target_dest_rejected :
    let badMetas : List TxAccMeta := [⟨kOwner, true⟩, ⟨kOwner, true⟩, ⟨kOwner, true⟩, ⟨kOther, false⟩]
    let st := serializeTx dupCloseChain badMetas [kOwner] dupCloseIx kPid
    ∀ post, closeToOwnerHandler.entryWithDupNoClock closeDupRoles Err.invalidAccountData ACC_MEM_LO st ≠
      .ok () post := by
  intro badMetas st post hOk
  have hB : AgaveTxBounds dupCloseChain badMetas [kOwner] dupCloseIx := by
    refine ⟨by decide, fun m hm => ?_, by decide⟩
    simp only [badMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals decide
  have hDup1 : (txAccSpecs dupCloseChain badMetas [kOwner])[1].isDup = true := by decide
  unfold VerifiedCloseTombstone.entryWithDupNoClock
    VerifiedCloseHandlerSilent.entryWithDupNoClock VerifiedCloseHandlerSilent.entryWithDup at hOk
  obtain ⟨_, _, hRes, _, _⟩ :=
    withPrefixWithDup_ok (k := 4) (by decide) closeDupRoles_wf (hB.valid_input kPid) hOk
  have h1 := hRes ⟨1, by decide⟩
  simp only [ResolvedSlotOk, closeDupRoles, hDup1] at h1
  exact Bool.noConfusion h1.2

/-! ### 2. Composable Close-as-a-Step (`VerifiedCloseStage`: Vault Withdraw + Conditional Close) -/

private def vaultSpec4 : AccountSpec (Fin 4) := { writable := true, owner := .program, minSize := 16 }
private def receiptSpec4 : AccountSpec (Fin 4) := { writable := true, owner := .program, minSize := 24 }
private def ownerDestSpec4 : AccountSpec (Fin 4) := { signer := true, writable := true }

/-- Prefix stage: validates `ix.len >= 8` and decrements vault total shares at `slot 0` by `burnAmt`. -/
@[inline] def vaultBurnPrefix (p : Query.Cursor (Fin 4)) : SolanaM UInt64 := do
  SolanaM.require (p.ix.len >= 8) Err.invalidInstructionData
  requireWritable (p.slot 0)
  let ownOk ← pubkeyEq (AccountView.ownerPtr (p.slot 0)) p.pid
  SolanaM.require ownOk Err.illegalOwner
  let dLen ← AccountView.dataLen (p.slot 0)
  SolanaM.require (dLen >= 16) Err.invalidAccountData
  let burnAmt ← loadU64 p.ix.ptr 0
  let totalSh ← loadU64 (AccountView.dataPtr (p.slot 0)) 0
  SolanaM.require (totalSh >= burnAmt) Err.insufficientFunds
  storeU64 (AccountView.dataPtr (p.slot 0)) 0 (totalSh - burnAmt)
  return burnAmt

/-- Composable Vault withdraw handler: runs `vaultBurnPrefix` on vault (`slot 0`), then checks
    receipt (`slot 1`) and closes receipt into `owner` (`slot 2`) with `MAGIC_CLOSED` iff
    remaining receipt shares reach `0`, otherwise updates receipt shares in place! -/
def vaultWithdrawCloseStage : VerifiedCloseStage (Fin 4) 8 UInt64 UInt64 UInt64 where
  prefixStage := vaultBurnPrefix
  target := 1
  dest := 2
  specs := fun _ => [(0, vaultSpec4), (1, receiptSpec4), (2, ownerDestSpec4)]
  distinct := fun _ => [(0, 1), (1, 2)]
  read := fun _ => Query.word 1 0
  compute := fun burnAmt recSh _ => Query.Scalar.sub recSh burnAmt
  shouldClose := fun _ _ _ newRecSh => newRecSh == 0
  closeFields := fun _ _ _ _ =>
    writesSnoc (zeroFillWrites 8 2 LeanSVM.Writes.nil) 0 MAGIC_CLOSED
  updateFields := fun _ _ _ newRecSh => LeanSVM.Writes.put 0 newRecSh LeanSVM.Writes.nil

private def mkVaultAcct : ChainAcct :=
  { key := kVault, owner := kPid, lamports := 2_000_000, data := mkWords2 500 1 }

private def mkReceiptAcct : ChainAcct :=
  { key := kReceipt, owner := kPid, lamports := 250_000, data := mkWords3 100 42 99 }

private def vaultChain : Chain :=
  mkChain [(kVault, mkVaultAcct), (kReceipt, mkReceiptAcct), (kOwner, mkOwnerAcct), (kOther, mkOtherAcct)] 10

private def vaultMetas : List TxAccMeta :=
  [⟨kVault, true⟩, ⟨kReceipt, true⟩, ⟨kOwner, true⟩, ⟨kOther, false⟩]

private def isOkZeroLogs : SvmStep Unit → Bool
  | .ok () post => post.logs.isEmpty
  | .err _ _ => false

/-- Concrete witness for `#141` part 2 (BOTH branches of `VerifiedCloseStage`!):
    - Full withdraw (`burnAmt = 100`): vault `500 -> 400`, receipt reaped to `none`,
      owner `1_000_000 -> 1_250_000`, `other` unchanged, 0 logs!
    - Partial withdraw (`burnAmt = 40`): vault `500 -> 460`, receipt stays live with
      `lamports = 250_000` and shares `60`, owner `1_000_000` unchanged, `other` unchanged, 0 logs! -/
theorem witness_vault_conditional_close_both_branches :
    let ixFull := ByteArray.mk (u64ToLeBytes 100).toArray
    let ixPart := ByteArray.mk (u64ToLeBytes 40).toArray
    let stFull := serializeTx vaultChain vaultMetas [kOwner] ixFull kPid
    let stPart := serializeTx vaultChain vaultMetas [kOwner] ixPart kPid
    let rFull := vaultWithdrawCloseStage.entry noClock Err.invalidAccountData ACC_MEM_LO stFull
    let rPart := vaultWithdrawCloseStage.entry noClock Err.invalidAccountData ACC_MEM_LO stPart
    let cFull := commitStep vaultChain ⟨kPid, vaultMetas, [kOwner]⟩ rFull
    let cPart := commitStep vaultChain ⟨kPid, vaultMetas, [kOwner]⟩ rPart
    isOkZeroLogs rFull = true ∧
    byteArrayReadU64 (cFull.acctOrEmpty kVault).data 0 = 400 ∧
    cFull.accts kReceipt = none ∧
    (cFull.acctOrEmpty kOwner).lamports = 1_250_000 ∧
    cFull.accts kOther = vaultChain.accts kOther ∧
    isOkZeroLogs rPart = true ∧
    byteArrayReadU64 (cPart.acctOrEmpty kVault).data 0 = 460 ∧
    byteArrayReadU64 (cPart.acctOrEmpty kReceipt).data 0 = 60 ∧
    (cPart.acctOrEmpty kReceipt).lamports = 250_000 ∧
    (cPart.acctOrEmpty kOwner).lamports = 1_000_000 ∧
    cPart.accts kOther = vaultChain.accts kOther := by
  decide +kernel

/-! ### 3. Live Strict 0-Heap sBPF v3 Certification (`compileEntrypointCertifiedStrict`) -/

def closeToOwnerEntry (input : Ptr) : SolanaM Unit :=
  unroll_close_stage [closeToOwnerHandler, closeDupRoles, ownerSpec4, targetSpec4, destSpec4,
      MAGIC_OPEN, MAGIC_CLOSED]
    (closeToOwnerHandler.entryWithDupNoClock closeDupRoles Err.invalidAccountData input)

def vaultWithdrawCloseEntry (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, a3, ix, pid) ← Input.parseStrict4 input Err.invalidAccountData
  unroll_close_stage [vaultWithdrawCloseStage, vaultBurnPrefix, vaultSpec4, receiptSpec4,
      ownerDestSpec4, MAGIC_CLOSED]
    (vaultWithdrawCloseStage.runNoClock ⟨slot4 a0 a1 a2 a3, ix, pid⟩)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``closeToOwnerEntry, ``vaultWithdrawCloseEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      IO.println s!"[STRICT-CERT OK] {nm}: insns={res.insnCount} heap={res.heapBytes}B lowerValid={res.lowerValid}"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

end LeanSVM.Verify.DslCloseExtTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCloseExtTest."
