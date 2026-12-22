import LeanSVM.Verify.DslCloseSilent
import LeanSVM.Svm.WitnessKit

/-!
# LeanSVM.Verify.DslCloseSilentTest

Concrete tests for `lean-svm#128` `#35` (Silent Close `VerifiedCloseHandlerSilent`, emitting
ZERO log events!) and `#36` (`zeroFillWrites`, `condQuery`, `whenQuery`):
1. Concrete `VerifiedCloseHandlerSilent` closing a program-owned account with `zeroFillWrites`
   clearing bytes `0..24` (`3` words), draining lamports to `dest`, and preserving `logs = []`!
2. Concrete verification of `verify_close_silent` (`Contract.Validates`), `backward_ok`,
   `apply_zeroFillWrites_word`, `apply_zeroFillWrites_other_byte`, `condQuery_eval`, and
   `whenQuery_eval`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCloseSilentTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCloseSilent LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward TxCommitFrame LeanSVM.Svm.WitnessKit

private def kPid : Pubkey := ⟨0x1010, 0, 0, 1⟩
private def kTarget : Pubkey := ⟨0x2020, 0, 0, 2⟩
private def kDest : Pubkey := ⟨0x3030, 0, 0, 3⟩
private def MAGIC : UInt64 := 0x434C4F5345000001

private def targetSpec : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := 32 }
private def destSpec : AccountSpec (Fin 2) :=
  { writable := true }

/-- Silent close handler (`#35`) using `zeroFillWrites` (`#36`) and `whenQuery` (`#36`). -/
def closeAccountSilent : VerifiedCloseHandlerSilent (Fin 2) 8 UInt64 Unit where
  target := 0
  dest := 1
  specs := [(0, targetSpec), (1, destSpec)]
  distinct := [(0, 1)]
  read := do
    let m ← Query.word 0 0
    let flag ← Query.arg 0
    whenQuery (flag != 0) (Query.check (m == MAGIC) (Err.custom 1))
    return m
  compute := fun _ _ => Query.Scalar.pure ()
  fields := fun _ _ _ => zeroFillWrites 0 3 LeanSVM.Writes.nil

theorem closeAccountSilent_bounded : closeAccountSilent.Bounded :=
  closeAccountSilent.bounded (fun p hp => by
    simp only [closeAccountSilent, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · decide
    · decide) (fun x hLen hSat _ => by
    have h0 := UInt64.le_iff_toNat_le.mp
      ((hSat (0, targetSpec) (by simp [closeAccountSilent])).minSize (by decide))
    change 32 ≤ (UInt64.ofNat (x.acct 0).data.size).toNat at h0
    simp only [closeAccountSilent, Query.word, Query.arg, Query.check, Query.Fits,
      Bind.bind, Query.bind, Pure.pure, Query.pure]
    have hFit0 : (0 : UInt64).toNat + 8 ≤ (UInt64.ofNat (x.acct 0).data.size).toNat := by
      change 0 + 8 ≤ _
      omega
    exact ⟨hFit0, fun _ _ => ⟨trivial, fun flag _ =>
      ⟨whenQuery_bounded (flag != 0) _ x (fun _ => trivial), fun _ _ => trivial⟩⟩⟩)

theorem closeAccountSilent_safe : closeAccountSilent.Safe :=
  closeAccountSilent.safe (specT := targetSpec) (specD := destSpec) (Or.inl (by simp [closeAccountSilent]))
    (by simp [closeAccountSilent]) rfl rfl (by simp [closeAccountSilent]) rfl
    (fun _ _ _ _ _ _ _ _ _ =>
      zeroFillWrites_fits (by decide) (by simp [targetSpec]) (fun _ hf => nomatch hf))

private def mkTargetAcct : ChainAcct :=
  { key := kTarget, owner := kPid, lamports := 500_000,
    data := patchFieldList 32 [(0, u64ToLeBytes MAGIC), (8, u64ToLeBytes 99),
      (16, u64ToLeBytes 77), (24, u64ToLeBytes 0xABCD)] }

private def mkDestAcct : ChainAcct :=
  { key := kDest, owner := Pubkey.zero, lamports := 1_000_000, data := ByteArray.empty }

private def closeChain : Chain := mkChain [(kTarget, mkTargetAcct), (kDest, mkDestAcct)] 10
private def closeMetas : List TxAccMeta := [⟨kTarget, true⟩, ⟨kDest, true⟩]
private def closeIx : ByteArray := ByteArray.mk (u64ToLeBytes 1).toArray

private theorem closeSetup : LocalTxSetup closeChain closeMetas [] closeIx kPid := by
  have hLen : closeMetas.length ≤ MAX_TX_ACCOUNTS := by decide
  have hIx : closeIx.size ≤ PACKET_DATA_SIZE := by decide
  refine ⟨fun m hm => ?_, hLen, hIx, by decide⟩
  simp only [closeMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · change mkTargetAcct.data.size ≤ MAX_PERMITTED_DATA_LENGTH
    rw [mkTargetAcct, size_patchFieldList 32 _]
    decide
  · exact Nat.zero_le _

/-- Concrete witness: `closeAccountSilent` runs on a real `serializeTx` state, drains lamports
    (`500_000 -> 0`, `1_000_000 -> 1_500_000`), zeroes bytes `0..24` while preserving word `@24`,
    AND emits ZERO log events (`post.logs = []`)! -/
theorem closeAccountSilent_exec_zero_logs :
    let st := serializeTx closeChain closeMetas [] closeIx kPid
    let r := closeAccountSilent.entryNoClock Err.invalidAccountData ACC_MEM_LO st
    let cPost := commitStep closeChain ⟨kPid, closeMetas, []⟩ r
    (∃ post, r = .ok () post ∧ post.logs = []) ∧
    cPost.accts kTarget = none ∧
    (cPost.acctOrEmpty kDest).lamports = 1_500_000 := by
  let S := closeSetup
  let st := serializeTx closeChain closeMetas [] closeIx kPid
  have hNd : ∀ j : Fin 2, S.slots.nonDup (prefixIndex 2 (by decide) j) = true := fun j =>
    S.nonDup (prefixIndex 2 (by decide) j)
  have hRoute : closeAccountSilent.entryNoClock Err.invalidAccountData ACC_MEM_LO st =
      closeAccountSilent.run noClock (Query.slotCursor S.slots (prefixIndex 2 (by decide))) st := by
    unfold VerifiedCloseHandlerSilent.entryNoClock VerifiedCloseHandlerSilent.entry
    have hParse := parsePrefixStrict_valid_mem 2 Err.invalidAccountData S.slots (by decide) hNd (s := st) rfl
    change SolanaM.bind (parsePrefixStrict 2 ACC_MEM_LO Err.invalidAccountData)
      (fun cur => closeAccountSilent.run noClock cur) st = _
    rw [SolanaM.bind, hParse]
  have hTime : TxExecState (fun _ => False) noClock st 0 st :=
    ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  have hVal := closeAccountSilent.verify_close_silent closeAccountSilent_safe
    closeAccountSilent_bounded S.slots (prefixIndex 2 (by decide)) hNd st.stackSp 0 hTime hRoute
  have hStEq : ({ S.slots.sPre with stackSp := st.stackSp } : SvmState) = st := rfl
  rw [hStEq] at hVal
  have hEv : closeAccountSilent.eval (Query.inputs closeChain closeMetas [] closeIx kPid
      (prefixIndex 2 (by decide))) 0 = .ok (zeroFillWrites 0 3 LeanSVM.Writes.nil).words := by
    refine (closeAccountSilent.toCloseModel.eval_ok _ 0 _).mpr ⟨by decide, by decide, MAGIC, ?_, (), rfl, rfl⟩
    refine (guardedRead_eval_ok_iff ..).mpr ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [closeAccountSilent, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact AccountSpec.Sat.mk (fun _ => rfl) (fun h => Bool.noConfusion h) rfl (fun _ => by
          change (32 : UInt64) ≤ UInt64.ofNat mkTargetAcct.data.size
          rw [mkTargetAcct, size_patchFieldList 32 _]
          decide) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ => by decide)
      · exact AccountSpec.Sat.mk (fun _ => rfl) (fun h => Bool.noConfusion h) trivial
          (fun h => absurd h (by decide)) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun h => nomatch h)
    · intro p hp
      simp only [closeAccountSilent, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      decide
    · have hM : byteArrayReadU64 mkTargetAcct.data 0 = MAGIC := by
        simp only [mkTargetAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
        decide
      have hF : byteArrayReadU64 closeIx 0 = 1 := by
        simp only [closeIx, byteArrayReadU64, byteArrayReadU32, byteArrayRead]
        decide
      simp only [closeAccountSilent, Query.word, Query.arg, whenQuery, condQuery,
        Query.check, Bind.bind, Query.bind, Except.bind, Pure.pure, Query.pure,
        show (Query.inputs closeChain closeMetas [] closeIx kPid (prefixIndex 2 (by decide))).acct 0 =
          mkTargetAcct from rfl,
        show (Query.inputs closeChain closeMetas [] closeIx kPid (prefixIndex 2 (by decide))).ix =
          closeIx from rfl,
        show (0 : UInt64).toNat = 0 from rfl, hM, hF, beq_self_eq_true, ↓reduceIte]
      rfl
  have hEx := closeAccountSilent.exact (c := closeChain) (ms := closeMetas) (sg := []) (ix := closeIx)
    (pid := kPid) closeAccountSilent_safe (prefixIndex 2 (by decide)) 0
  have hIff := Exact.outcome_iff hEx (outcome_of_validates hVal)
  have hOkB : (closeAccountSilent.eval (Query.inputs closeChain closeMetas [] closeIx kPid
      (prefixIndex 2 (by decide))) 0).isOk = true := by
    rw [hEv]
    rfl
  have hSucc := hIff.1.mpr hOkB
  have hPostLogs : ∃ post, closeAccountSilent.entryNoClock Err.invalidAccountData ACC_MEM_LO st =
      .ok () post ∧ post.logs = [] := by
    cases hR : closeAccountSilent.entryNoClock Err.invalidAccountData ACC_MEM_LO st with
    | err _ _ =>
      rw [hR] at hSucc
      exact Bool.noConfusion hSucc
    | ok u post =>
      cases u
      have hBack := closeAccountSilent.backward_ok closeAccountSilent_bounded S.slots.ixSlice_len_toNat
        (fun hIx => Query.decodeSlots S.slots (prefixIndex 2 (by decide)) hNd (MemStackOr.refl _ _) hIx)
        hTime.run (by
          have info := S.slots.slot_info (hNd 0)
          exact (fwd_lamports ..).run.trans (congrArg (fun v => SvmStep.ok v st) info.2.2.2.2.2.1))
        (by
          have info := S.slots.slot_info (hNd 1)
          exact (fwd_lamports ..).run.trans (congrArg (fun v => SvmStep.ok v st) info.2.2.2.2.2.1))
        (hRoute.symm.trans hR)
      obtain ⟨_, _, _, _, hBody⟩ := hBack
      have hReadEq : closeAccountSilent.read.eval (Query.inputs closeChain closeMetas [] closeIx kPid
          (prefixIndex 2 (by decide))) = .ok MAGIC := by
        have hM : byteArrayReadU64 mkTargetAcct.data 0 = MAGIC := by
          simp only [mkTargetAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide
        have hF : byteArrayReadU64 closeIx 0 = 1 := by
          simp only [closeIx, byteArrayReadU64, byteArrayReadU32, byteArrayRead]
          decide
        simp only [closeAccountSilent, Query.word, Query.arg, whenQuery, condQuery,
          Query.check, Bind.bind, Query.bind, Except.bind, Pure.pure, Query.pure,
          show (Query.inputs closeChain closeMetas [] closeIx kPid (prefixIndex 2 (by decide))).acct 0 =
            mkTargetAcct from rfl,
          show (Query.inputs closeChain closeMetas [] closeIx kPid (prefixIndex 2 (by decide))).ix =
            closeIx from rfl,
          show (0 : UInt64).toNat = 0 from rfl, hM, hF, beq_self_eq_true, ↓reduceIte]
        rfl
      change (match closeAccountSilent.read.eval (Query.inputs closeChain closeMetas [] closeIx kPid
          (prefixIndex 2 (by decide))) with | .error _ => False | .ok _ => _) at hBody
      rw [hReadEq] at hBody
      dsimp only [closeAccountSilent, Query.Scalar.eval] at hBody
      refine ⟨post, rfl, ?_⟩
      rw [hBody]
      simp only [SvmState.writeU64]
      rfl
  have hCom := hIff.2.2.2 hOkB
  refine ⟨hPostLogs, ?_, ?_⟩
  · rw [hCom]
    exact closeAccountSilent.toCloseModel.reaped closeAccountSilent_safe (prefixIndex 2 (by decide)) 0 ⟨_, hEv⟩
  · unfold Chain.acctOrEmpty
    change (match (commitStep closeChain ⟨kPid, closeMetas, []⟩
        (closeAccountSilent.entryNoClock Err.invalidAccountData ACC_MEM_LO st)).accts kDest with
      | some a => a
      | none => { key := kDest, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty }).lamports = 1_500_000
    rw [hCom]
    have hMod : closeAccountSilent.model (Query.inputs closeChain closeMetas [] closeIx kPid
        (prefixIndex 2 (by decide))) 0 =
        Query.Close.contract kTarget kDest 500_000 (.ok (zeroFillWrites 0 3 LeanSVM.Writes.nil).words) := by
      unfold VerifiedCloseHandlerSilent.model Query.Close.model
      change Query.Close.contract kTarget kDest 500_000
        (closeAccountSilent.eval (Query.inputs closeChain closeMetas [] closeIx kPid
          (prefixIndex 2 (by decide))) 0) = _
      rw [hEv]
    rw [hMod]
    simp only [Contract.commit, Query.Close.contract, Contract.apply,
      closeChain, closeMetas, mkChain, mkTargetAcct, mkDestAcct]
    decide

/-- Concrete `#36` `zeroFillWrites` exact-zeroing + frame witness. -/
theorem zeroFillWrites_concrete_witness :
    let db : AccountDb := closeChain.acctOrEmpty
    let db' := (Contract.words kTarget (zeroFillWrites 0 3 LeanSVM.Writes.nil).words).apply db
    byteArrayReadU64 (db' kTarget).data 0 = 0 ∧
    byteArrayReadU64 (db' kTarget).data 8 = 0 ∧
    byteArrayReadU64 (db' kTarget).data 16 = 0 ∧
    byteArrayRead (db' kTarget).data 24 = 0xCD := by
  have hSz : (closeChain.acctOrEmpty kTarget).data.size = 32 := by
    change mkTargetAcct.data.size = 32
    exact size_patchFieldList 32 _
  have hFit : (0 : UInt64).toNat + 3 * 8 ≤ (closeChain.acctOrEmpty kTarget).data.size := by
    rw [hSz]
    decide
  refine ⟨apply_zeroFillWrites_word closeChain.acctOrEmpty kTarget 0 3 (by decide) hFit (idx := 0) (by decide),
    apply_zeroFillWrites_word closeChain.acctOrEmpty kTarget 0 3 (by decide) hFit (idx := 1) (by decide),
    apply_zeroFillWrites_word closeChain.acctOrEmpty kTarget 0 3 (by decide) hFit (idx := 2) (by decide), ?_⟩
  have hJ24 : 24 < (closeChain.acctOrEmpty kTarget).data.size := by
    rw [hSz]
    decide
  rw [apply_zeroFillWrites_other_byte closeChain.acctOrEmpty kTarget 0 3 (by decide)
    (j := 24) hJ24 (Or.inr (by decide))]
  simp only [Chain.acctOrEmpty, closeChain, mkChain, mkTargetAcct]
  decide

end LeanSVM.Verify.DslCloseSilentTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCloseSilentTest."
