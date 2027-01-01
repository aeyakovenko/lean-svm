/-
  LeanSVM.Compiler.DataLenBoundsCpiTest
  Post-CPI `after`-stage tests with REAL non-zero CPI arguments `(ixPtr, infosPtr, 1, 0, 0)`:
  - Universal rejection of stale pre-CPI guards (`cpiAfterBad_rejected_for_all_certs`),
  - Concrete length-changing CPI handler (`resizeCpiHandler`: shrinks slot 0 `165 -> 100`),
  - Non-vacuous `CpiHostBounded` proof (`cpi_resize_host_bounded`),
  - Concrete kernel proof that `sol_invoke_signed_c` succeeds and resizes `165 -> 100`
    (`cpi_resize_executes_and_shrinks`), and
  - Concrete end-to-end `IRReachWithCalls` reachability through `sol_invoke_signed_c` to the
    post-CPI load (`cpiAfterGood_reaches_post_load`) discharging `StmtAccessInBounds` against the
    live resized `100`-byte account region via `checkDataLenBounds_sound`!
-/
import LeanSVM.Compiler.DataLenBoundsVCTest
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds.CpiTests

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds
open LeanSVM.Compiler.DataLenBounds.Tests

/-! ### 1. Post-CPI Stale-Guard Universal Rejection (Real Non-Zero CPI Args) -/

/-- Post-CPI handler with REAL non-zero stack pointers `(ixPtr, infosPtr, 1, 0, 0)` that FAILS
    to re-check `data_len` after `sol_invoke_signed_c`. -/
def cpiAfterBadProg : Program where
  entry := {
    name := "cpi_after_unguarded"
    params := #[0]
    blocks := #[
      { id := 0
        stmts := #[
          .binImm .add64 1 0 8,
          .load .b8 2 1 80
        ]
        term := .brCmpImm .ult 2 165 1 #[] 2 #[] },
      { id := 1
        stmts := #[.constImm 3 1]
        term := .ret 3 },
      { id := 2
        stmts := #[
          .stackAddr 10 (-128),
          .stackAddr 11 (-256),
          .constImm 12 1,
          .constImm 13 0,
          .constImm 14 0,
          .syscall (some 4) "sol_invoke_signed_c" #[10, 11, 12, 13, 14],
          .binImm .add64 5 1 88,
          .load .b8 6 5 64
        ]
        term := .ret 6 }
    ]
  }
  rodata := ByteArray.empty

theorem cpiAfterBad_synth_none : synthDataLenBoundsCert cpiAfterBadProg = none := by
  decide

private theorem assocGet_scrub_reg_eq {regs : List (VReg × PtrKind)} {r : VReg}
    (h : (assocGet regs r).getD .unknown = .slotBase 0 ∨
         (assocGet regs r).getD .unknown = .unknown) :
    (assocGet (regs.map fun kv => if kv.2.dependsOnDataLen then (kv.1, .unknown) else kv) r).getD
      .unknown = (assocGet regs r).getD .unknown := by
  induction regs with
  | nil => rfl
  | cons kv tl ih =>
    simp only [List.map_cons, assocGet] at h ⊢
    by_cases hEq : (kv.1 == r) = true
    · simp only [hEq, ↓reduceIte] at h ⊢
      cases hdep : kv.2.dependsOnDataLen
      · simp only [Bool.false_eq_true, ↓reduceIte, hEq]
      · rcases h with hS | hU
        · simp only [Option.getD_some] at hS
          rw [hS] at hdep
          cases hdep
        · simp only [Option.getD_some] at hU
          rw [hU] at hdep
          cases hdep
    · simp only [hEq] at h ⊢
      have hKeyNe : ((if kv.2.dependsOnDataLen = true then (kv.1, PtrKind.unknown) else kv).1 == r)
          = false := by
        cases kv.2.dependsOnDataLen
        all_goals simpa [Bool.eq_false_iff] using hEq
      simp only [hKeyNe, Bool.false_eq_true, ↓reduceIte]
      exact ih h

/-- Universal rejection: NO certificate `cert` can satisfy `checkDataLenBounds cert cpiAfterBadProg`
    (after `sol_invoke_signed_c`, `scrubDataLen` zeroes `minLen`, rejecting `[64..72)`!). -/
theorem cpiAfterBad_rejected_for_all_certs (cert : DataLenBoundsCert) :
    checkDataLenBounds cert cpiAfterBadProg = false := by
  cases h : checkDataLenBounds cert cpiAfterBadProg
  · rfl
  · exfalso
    obtain ⟨env0, hGet0, hMin0, hReg0, hNum0, hWalk0, hAll⟩ :=
      entry1_block0_bounds (b0 := cpiAfterBadProg.entry.blocks[0]!) rfl (by decide) h
    let b0 : Block := {
      id := 0
      stmts := #[.binImm .add64 1 0 8, .load .b8 2 1 80]
      term := .brCmpImm .ult 2 165 1 #[] 2 #[] }
    let b2 : Block := {
      id := 2
      stmts := #[.stackAddr 10 (-128), .stackAddr 11 (-256), .constImm 12 1, .constImm 13 0,
        .constImm 14 0, .syscall (some 4) "sol_invoke_signed_c" #[10, 11, 12, 13, 14],
        .binImm .add64 5 1 88, .load .b8 6 5 64]
      term := .ret 6 }
    have hBlk0 := hAll b0 (by simp [cpiAfterBadProg, b0])
    have hBlk2 := hAll b2 (by simp [cpiAfterBadProg, b2])
    unfold checkBlock at hBlk0 hBlk2
    dsimp only [cpiAfterBadProg, b0, b2] at hBlk0 hBlk2
    rw [hGet0] at hBlk0
    simp only [Bool.and_eq_true] at hBlk0
    have hSt0 := hBlk0.2
    rw [stmts_eq_core _ _ _ _ _ _ hWalk0 (by decide)] at hSt0
    dsimp only [coreStmts, checkAndStepStmtCore] at hSt0
    simp only [walkReadOk_nil, walk_setReg, hWalk0, walkKill_nil, Bool.or_false] at hSt0
    have hEnd0 : ∀ k imm, endKindImm env0.numAccs .add64 k imm = none := fun k imm => by
      rw [hNum0]
      cases k
      all_goals rfl
    simp only [hEnd0, Option.getD_none] at hSt0
    rcases hReg0 with hIn | hUnk
    · rw [hIn] at hSt0
      cases hlt : decide (0 < cert.minSlots) with
      | false =>
        simp only [transferBinImm, hlt, Bool.and_false, getReg_setReg_same,
          checkMemAccess, checkSlotBaseAccess, Bool.not_false] at hSt0
        cases hSt0
      | true =>
        have hT1 : transferBinImm cert.minSlots env0.preCpi .add64 .inputPtr 8 = .slotBase 0 := by
          simp [transferBinImm, hlt]
        rw [hT1, getReg_setReg_same] at hSt0
        have hMa80 : checkMemAccess (env0.setReg 1 (.slotBase 0)) false (.slotBase 0)
            (80 : Int16).toInt (rodataStride .b8) = true := by
          simp [checkMemAccess, checkSlotBaseAccess, rodataStride, show (80 : Int16).toInt = 80 by decide]
        have hB8 : (MemSize.b8 == MemSize.b8) = true := rfl
        simp only [hMa80, foldedBase_slot0, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hB8] at hSt0
        let envEnd0 := (env0.setReg 1 (.slotBase 0)).setReg 2 (.slotDataLen 0)
        change (let (tEnv, eEnv) := refineTerm (.brCmpImm .ult 2 165 1 #[] 2 #[]) envEnd0
          checkEdge cpiAfterBadProg.entry.blocks.toList cert.entry.blocks tEnv 1 #[] &&
          checkEdge cpiAfterBadProg.entry.blocks.toList cert.entry.blocks eEnv 2 #[]) = true at hSt0
        have hEnd0Reg2 : envEnd0.getReg 2 = .slotDataLen 0 := getReg_setReg_same _ _ _
        simp only [refineTerm, hEnd0Reg2, Bool.and_eq_true] at hSt0
        have hEdge2 := hSt0.2
        unfold checkEdge at hEdge2
        have hFind2 : findBlockById? cpiAfterBadProg.entry.blocks.toList 2 = some b2 := by decide
        rw [hFind2] at hEdge2
        cases hGet2 : assocGet cert.entry.blocks 2 with
        | none => simp [hGet2] at hEdge2
        | some env2 =>
          rw [hGet2] at hEdge2 hBlk2
          simp only [Bool.and_eq_true] at hEdge2 hBlk2
          have hLe2 : (refineCmpTrue (CmpOp.ult.invert) 0 (signExt32 165) envEnd0).le env2 =
              true := by
            simpa [DataLenEnv.bindParams, b2, refineKind, walkRefine] using hEdge2.2
          have hMinEnd0 : envEnd0.getMinLen 0 = 0 := by simp only [envEnd0, getMinLen_setReg, hMin0]
          have h165Nat : (signExt32 165).toNat = 165 := by decide
          have hE1 : (refineCmpTrue (CmpOp.ult.invert) 0 (signExt32 165) envEnd0).getReg 1 =
              .slotBase 0 := by
            simp only [refineCmpTrue, CmpOp.invert, DataLenEnv.raiseMinLen, hMinEnd0, h165Nat,
              Nat.max_eq_right (Nat.zero_le _), show (165 == 0) = false by decide,
              Bool.false_eq_true, ↓reduceIte, DataLenEnv.getReg, envEnd0]
            change ((env0.setReg 1 (.slotBase 0)).setReg 2 (.slotDataLen 0)).getReg 1 = .slotBase 0
            rw [getReg_setReg_ne _ 2 1 _ (by decide), getReg_setReg_same]
          have hReg1Env2 : env2.getReg 1 = .slotBase 0 ∨ env2.getReg 1 = .unknown := by
            simp only [DataLenEnv.le, Bool.and_eq_true, List.all_eq_true] at hLe2
            unfold DataLenEnv.getReg
            cases hr1 : assocGet env2.regs 1 with
            | none => exact Or.inr rfl
            | some k =>
              have hKl := hLe2.1.1.1.1.2 (1, k) (assocGet_some_mem hr1)
              rw [hE1] at hKl
              cases k with
              | unknown => exact Or.inr rfl
              | slotBase s =>
                simp only [PtrKind.le, decide_eq_true_eq] at hKl
                cases hKl
                exact Or.inl rfl
              | _ => simp [PtrKind.le] at hKl
          have hNum2 : env2.numAccs = none := by
            have h := hLe2
            simp only [DataLenEnv.le, Bool.and_eq_true, Bool.or_eq_true] at h
            have hA : (refineCmpTrue (CmpOp.ult.invert) 0 (signExt32 165) envEnd0).numAccs =
                none := by
              simp only [refineCmpTrue, CmpOp.invert, DataLenEnv.raiseMinLen, hMinEnd0, h165Nat,
                Nat.max_eq_right (Nat.zero_le _), show (165 == 0) = false by decide,
                Bool.false_eq_true, ↓reduceIte, envEnd0, numAccs_setReg, hNum0]
            rcases h.1.1.2.2 with hn | hn
            · exact eq_of_beq hn
            · rw [hA] at hn
              exact (eq_of_beq hn).symm
          have hEnd2 : ∀ k imm, endKindImm env2.numAccs .add64 k imm = none := fun k imm => by
            rw [hNum2]
            cases k
            all_goals rfl
          have hWalk2 : env2.walk = [] :=
            List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
              have h := hLe2
              simp only [DataLenEnv.le, Bool.and_eq_true, List.all_eq_true] at h
              have h' := h.1.2 p hp
              rw [walk_refineCmpTrue] at h'
              simp [envEnd0, walk_setReg, hWalk0, walkKill_nil] at h'
          have hSt2 := hBlk2.2
          rw [stmts_eq_core _ _ _ _ _ _ hWalk2 (by decide)] at hSt2
          dsimp only [coreStmts, checkAndStepStmtCore] at hSt2
          have hNoPure : isPureSyscall "sol_invoke_signed_c" = false := rfl
          have hNoMemR : isMemReadSyscall "sol_invoke_signed_c" = false := rfl
          have hNoStk : isStackOutSyscall "sol_invoke_signed_c" = false := rfl
          have hIsCpi : isCpiSyscall "sol_invoke_signed_c" = true := rfl
          simp only [hNoPure, hNoMemR, hNoStk, hIsCpi, Bool.false_eq_true, ↓reduceIte] at hSt2
          let envPre := ((((env2.setReg 10 .stackPtr).setReg 11 .stackPtr).setReg 12
            (.constVal 1)).setReg 13 (.constVal 0)).setReg 14 (.constVal 0)
          let envPost := envPre.scrubDataLen.setReg 4 .unknown
          have hReg1Pre : envPre.getReg 1 = env2.getReg 1 := by
            simp only [envPre]
            rw [getReg_setReg_ne _ 14 1 _ (by decide), getReg_setReg_ne _ 13 1 _ (by decide),
              getReg_setReg_ne _ 12 1 _ (by decide), getReg_setReg_ne _ 11 1 _ (by decide),
              getReg_setReg_ne _ 10 1 _ (by decide)]
          have hReg1Post : envPost.getReg 1 = env2.getReg 1 := by
            have hPreCases : (assocGet envPre.regs 1).getD .unknown = .slotBase 0 ∨
                (assocGet envPre.regs 1).getD .unknown = .unknown := by
              change envPre.getReg 1 = .slotBase 0 ∨ envPre.getReg 1 = .unknown
              rw [hReg1Pre]
              exact hReg1Env2
            have hSc := assocGet_scrub_reg_eq hPreCases
            change (envPre.scrubDataLen.setReg 4 .unknown).getReg 1 = env2.getReg 1
            rw [getReg_setReg_ne _ 4 1 _ (by decide)]
            change (assocGet (envPre.regs.map fun kv =>
              if kv.2.dependsOnDataLen then (kv.1, .unknown) else kv) 1).getD .unknown =
              env2.getReg 1
            rw [hSc]
            exact hReg1Pre
          have hMinPost : envPost.getMinLen 0 = 0 := by
            change (envPre.scrubDataLen.setReg 4 .unknown).getMinLen 0 = 0
            rw [getMinLen_setReg]
            rfl
          change (match (coreStmts cert.minSlots cert.entry.rank [] cert.helpers
              [.binImm .add64 5 1 88, .load .b8 6 5 64] envPost) with
            | none => false
            | some env1 => PtrKind.le (env1.getReg 6) cert.entry.retKind &&
                usedLe env1.used cert.entry.retUsed) = true at hSt2
          dsimp only [coreStmts, checkAndStepStmtCore] at hSt2
          have hWPost : envPost.walk = [] := walk_setOpt (some 4) _ rfl
          simp only [walkReadOk_nil, walk_setReg, hWPost, walkKill_nil, Bool.or_false] at hSt2
          have hNumPost : envPost.numAccs = env2.numAccs := by
            simp only [envPost, envPre, numAccs_setReg, DataLenEnv.scrubDataLen]
          simp only [hNumPost, hEnd2, Option.getD_none] at hSt2
          rw [hReg1Post] at hSt2
          rcases hReg1Env2 with hSb | hUk
          · rw [hSb] at hSt2
            have hT5 : transferBinImm cert.minSlots envPost.preCpi .add64 (.slotBase 0) 88 =
                .slotData 0 0 := rfl
            rw [hT5, getReg_setReg_same] at hSt2
            have hFail : checkMemAccess (envPost.setReg 5 (.slotData 0 0)) false (.slotData 0 0)
                (64 : Int16).toInt (rodataStride .b8) = false := by
              simp only [checkMemAccess, getMinLen_setReg, hMinPost, rodataStride,
                show (64 : Int16).toInt = 64 by decide]
              decide
            rw [hFail, Bool.false_and] at hSt2
            cases hSt2
          · rw [hUk] at hSt2
            simp only [transferBinImm, getReg_setReg_same, checkMemAccess, Bool.false_and, Bool.not_false] at hSt2
            cases hSt2
    · rw [hUnk] at hSt0
      simp only [transferBinImm, getReg_setReg_same, checkMemAccess, Bool.false_and, Bool.not_false] at hSt0
      cases hSt0

/-! ### 2. Concrete Length-Changing CPI (`165 -> 100`) & End-to-End Post-CPI Reachability -/

/-- Post-CPI handler with REAL non-zero CPI pointers `(ixPtr, infosPtr, 1, 0, 0)` that RE-READS
    `[slotBase + 80]` and RE-GUARDS `dataLen >= 72` after `sol_invoke_signed_c`. -/
def cpiAfterGoodProg : Program where
  entry := {
    name := "cpi_after_reguarded"
    params := #[0]
    blocks := #[
      { id := 0
        stmts := #[
          .binImm .add64 1 0 8,
          .load .b8 2 1 80
        ]
        term := .brCmpImm .ult 2 165 1 #[] 2 #[] },
      { id := 1
        stmts := #[.constImm 3 1]
        term := .ret 3 },
      { id := 2
        stmts := #[
          .stackAddr 10 (-128),
          .stackAddr 11 (-256),
          .constImm 12 1,
          .constImm 13 0,
          .constImm 14 0,
          .syscall (some 4) "sol_invoke_signed_c" #[10, 11, 12, 13, 14],
          .load .b8 5 1 80
        ]
        term := .brCmpImm .uge 5 72 3 #[] 1 #[] },
      { id := 3
        stmts := #[
          .binImm .add64 6 1 88,
          .load .b8 7 6 64,
          .constImm 8 0
        ]
        term := .ret 8 }
    ]
  }
  rodata := ByteArray.empty

def cpiAfterGoodCert : DataLenBoundsCert :=
  (synthDataLenBoundsCert cpiAfterGoodProg).getD default

theorem cpiAfterGood_synth_some : (synthDataLenBoundsCert cpiAfterGoodProg).isSome = true := by
  decide

theorem cpiAfterGood_cert_checks :
    checkDataLenBounds cpiAfterGoodCert cpiAfterGoodProg = true := by
  decide

/-- Concrete length-changing CPI callee handler: validates the single pinned writable slot-0
    `SolAccountInfo` on the stack and shrinks slot 0's `data_len` from `165` to `100`! -/
def resizeCpiHandler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
  fun mem inv =>
    match inv.infos with
    | [info] =>
      if cpiAccountInfoPinned info &&
         info.lamportsPtr == sampleSlot0.basePtr + 72 &&
         decide (info.infoPtr.toNat + 24 ≤ ACC_MEM_LO.toNat) then
        let m1 := storeBytes mem (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 100
        let m2 := storeBytes m1 (info.infoPtr + 16) .b8 100
        (0, m2)
      else (1, mem)
    | _ => (1, mem)

def cpiResizeMeta : SvmMeta := { cpiHandler := resizeCpiHandler }

private theorem cpiWindow_contains_slot0Len {origMem propMem : UInt64 → UInt8}
    {inv : CpiInvocation} {info : CpiAccountInfo} {mode : CpiWritebackMode} {w : CpiWriteWindow}
    (hLamp : info.lamportsPtr = sampleSlot0.basePtr + 72)
    (hOwnPtr : info.ownerPtr = info.lamportsPtr - 32) (hDataPtr : info.dataPtr = info.lamportsPtr + 16)
    (hW : cpiWriteWindowOf origMem propMem inv info mode = some w)
    (k : UInt64) (hk : k.toNat < 8) :
    w.contains (sampleSlot0.basePtr + ABI.accDataLenOffset + k) = (w.isOwned && w.lenChanged) := by
  unfold cpiWriteWindowOf at hW
  split at hW
  · cases hW
  · simp only [Option.some.injEq] at hW
    subst hW
    have hBase : sampleSlot0.basePtr.toNat = 0x400000008 := rfl
    have hOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hLampNat : info.lamportsPtr.toNat = 0x400000008 + 72 := by
      rw [hLamp]
      decide
    have hANat : (sampleSlot0.basePtr + ABI.accDataLenOffset + k).toNat =
        0x400000008 + 80 + k.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add, hBase, hOff,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hSubLamp : (sampleSlot0.basePtr + ABI.accDataLenOffset + k - info.lamportsPtr).toNat =
        8 + k.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hANat, hLampNat]
      omega
    have hL8 : (info.lamportsPtr + 8).toNat = 0x400000008 + 80 := by
      rw [hLamp]
      decide
    have hSubLen : (sampleSlot0.basePtr + ABI.accDataLenOffset + k - (info.lamportsPtr + 8)).toNat =
        k.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hANat, hL8]
      omega
    have hNotLamp : decide (sampleSlot0.basePtr + ABI.accDataLenOffset + k - info.lamportsPtr < 8) =
        false := by
      simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
      show ¬ (_ < 8)
      omega
    have hYesLen : decide (sampleSlot0.basePtr + ABI.accDataLenOffset + k -
        (info.lamportsPtr + 8) < 8) = true := by
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
      show _ < 8
      omega
    have hNotOwner : decide (sampleSlot0.basePtr + ABI.accDataLenOffset + k - info.ownerPtr < 32) = false := by
      have hP : info.ownerPtr.toNat = 0x400000008 + 40 := by
        rw [hOwnPtr, hLamp]
        decide
      simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hANat, hP]
      show ¬ (_ < 32)
      omega
    have hNotData : ∀ maxLen : UInt64, maxLen ≤ MAX_ACCOUNT_DATA_LEN →
        decide (sampleSlot0.basePtr + ABI.accDataLenOffset + k - info.dataPtr < maxLen) = false := by
      intro maxLen hMax
      have hP : info.dataPtr.toNat = 0x400000008 + 88 := by
        rw [hDataPtr, hLamp]
        decide
      have hM : maxLen.toNat ≤ 10485760 := UInt64.le_iff_toNat_le.mp hMax
      simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
      rw [UInt64.toNat_sub, hANat, hP]
      omega
    have hClamp : ∀ a b : UInt64, cpiWritebackDataLen a b ≤ MAX_ACCOUNT_DATA_LEN := fun a b => by
      unfold cpiWritebackDataLen
      split
      · assumption
      · exact UInt64.le_refl _
    have hZero : (0 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN := by decide
    have hMaxLen : (if mode == .committed || memEq32 origMem info.ownerPtr inv.progKeyPtr then
        cpiWritebackDataLen info.dataLen (memReadU64 propMem (info.infoPtr + 16)) else 0) ≤
          MAX_ACCOUNT_DATA_LEN := by
      split
      · exact hClamp _ _
      · exact hZero
    simp only [CpiWriteWindow.contains, hNotLamp, Bool.false_or, hNotOwner, hYesLen, hNotData _ hMaxLen,
      Bool.or_true, Bool.or_false, Bool.and_true]

private theorem sysInvokeSignedC_resize_bounded
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hHnd : s.cpiHandler = resizeCpiHandler)
    (hLive : sampleLayout1.LiveBoundsIntact s.mem)
    (hS : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    sampleLayout1.LiveBoundsIntact s'.mem := by
  unfold sysInvokeSignedC at hS
  by_cases h1 : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255 ||
      !cpiInfosBelowInput infosPtr infosLen || !cpiInfoLensValid s.callerSlots (decodeCpiInfos s.mem infosPtr infosLen.toNat)) = true
  · simp [h1] at hS
  · simp only [h1] at hS
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlots
    by_cases h2 : (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid s.mem inv) = true
    · simp only [inv, h2, ↓reduceIte] at hS
      cases hS
    · simp only [inv, h2] at hS
      by_cases h3 : (s.cpiBaselineMem.isSome &&
          !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
            s.cpiBaselineSlots) = true
      · simp only [h3, ↓reduceIte] at hS
        cases hS
      · simp only [h3] at hS
        rcases hH : s.cpiHandler s.mem inv with ⟨rc0, propMem⟩
        simp only [inv, hH] at hS
        by_cases h4 : (rc0 != 0) = true
        · simp only [h4, ↓reduceIte] at hS
          cases hS
        · simp only [h4] at hS
          have hRcZero : rc0 = 0 := by
            cases hEq : (rc0 == 0)
            · simp [bne, hEq] at h4
            · exact eq_of_beq hEq
          subst hRcZero
          rw [hHnd] at hH
          cases hInfos : inv.infos with
          | nil =>
            simp only [resizeCpiHandler, hInfos, Prod.mk.injEq] at hH
            cases hH.1
          | cons info rest =>
            cases rest with
            | cons _ _ =>
              simp only [resizeCpiHandler, hInfos, Prod.mk.injEq] at hH
              cases hH.1
            | nil =>
              by_cases hCond : (cpiAccountInfoPinned info &&
                  info.lamportsPtr == sampleSlot0.basePtr + 72 &&
                  decide (info.infoPtr.toNat + 24 ≤ ACC_MEM_LO.toNat)) = true
              · simp only [resizeCpiHandler, hInfos, hCond, ↓reduceIte, Prod.mk.injEq] at hH
                rcases hH with ⟨_, hPropEq⟩
                by_cases h5 : (!cpiLamportsBalanced s.mem propMem inv) = true
                · simp only [inv, h5, ↓reduceIte] at hS
                  cases hS
                · simp only [inv, h5] at hS
                  let active := cpiActiveInfos s.mem inv
                  let growth := cpiTotalDataIncrease s.mem propMem inv active
                  let newTxAlloc := s.txDataAllocated + growth
                  by_cases h6 : (!cpiDataLensValid s.mem propMem inv active) = true
                  · simp only [inv, active, h6, ↓reduceIte] at hS
                    cases hS
                  · simp only [inv, active, h6] at hS
                    by_cases h7 : (newTxAlloc < s.txDataAllocated ||
                        newTxAlloc > MAX_TX_DATA_ALLOC) = true
                    · simp only [inv, active, growth, newTxAlloc, h7, ↓reduceIte] at hS
                      cases hS
                    · simp only [inv, active, growth, newTxAlloc, h7] at hS
                      cases hS
                      intro sl hslMem
                      simp only [sampleLayout1, List.mem_singleton] at hslMem
                      subst hslMem
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                      rcases hCond with ⟨⟨hPin, hLamp⟩, hInfoLo⟩
                      unfold cpiAccountInfoPinned at hPin
                      simp only [Bool.and_eq_true, beq_iff_eq] at hPin
                      let windows := active.filterMap
                        (cpiWriteWindowOf s.mem propMem inv · (cpiModeOf s inv))
                      have hWinConst : ∀ (k : UInt64), k.toNat < 8 →
                          windows.any (·.contains (sampleSlot0.basePtr + ABI.accDataLenOffset + k)) =
                            windows.any (fun w => w.isOwned && w.lenChanged) := by
                        intro k hk
                        have hEach : ∀ w ∈ windows,
                            w.contains (sampleSlot0.basePtr + ABI.accDataLenOffset + k) =
                              (w.isOwned && w.lenChanged) := by
                          intro w hw
                          simp only [windows, List.mem_filterMap] at hw
                          rcases hw with ⟨i', hi'Act, hi'W⟩
                          have hi'Mem : i' ∈ inv.infos := cpiActiveInfos_mem hi'Act
                          rw [hInfos, List.mem_singleton] at hi'Mem
                          subst hi'Mem
                          exact cpiWindow_contains_slot0Len hLamp hPin.1.2 hPin.2 hi'W k hk
                        cases hL : windows.any (·.contains (sampleSlot0.basePtr + ABI.accDataLenOffset + k))
                        · symm
                          cases hR : windows.any (fun w => w.isOwned && w.lenChanged)
                          · rfl
                          · obtain ⟨w, hw, hOw⟩ := List.any_eq_true.mp hR
                            have hT : windows.any
                                (·.contains (sampleSlot0.basePtr + ABI.accDataLenOffset + k)) =
                                true :=
                              List.any_eq_true.mpr ⟨w, hw, by rw [hEach w hw, hOw]⟩
                            rw [hL] at hT
                            cases hT
                        · symm
                          obtain ⟨w, hw, hC⟩ := List.any_eq_true.mp hL
                          exact List.any_eq_true.mpr ⟨w, hw, by rw [← hEach w hw, hC]⟩
                      have hPropByte : ∀ (k : UInt64), k.toNat < 8 →
                          propMem (sampleSlot0.basePtr + ABI.accDataLenOffset + k) =
                            (storeBytes s.mem (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 100)
                              (sampleSlot0.basePtr + ABI.accDataLenOffset + k) := by
                        intro k hk
                        rw [← hPropEq]
                        have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
                        have hBase : sampleSlot0.basePtr.toNat = 0x400000008 := rfl
                        have hOff : ABI.accDataLenOffset.toNat = 80 := rfl
                        have hANat : (sampleSlot0.basePtr + ABI.accDataLenOffset + k).toNat =
                            0x400000008 + 80 + k.toNat := by
                          rw [UInt64.toNat_add, UInt64.toNat_add, hBase, hOff,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        have hNe : ∀ (j : UInt64), j.toNat < 8 →
                            ((sampleSlot0.basePtr + ABI.accDataLenOffset + k) ==
                              (info.infoPtr + 16 + j)) = false := by
                          intro j hj
                          refine beq_eq_false_iff_ne.mpr fun heq => ?_
                          have hEqN := congrArg UInt64.toNat heq
                          have hR : (info.infoPtr + 16 + j).toNat = info.infoPtr.toNat + 16 + j.toNat := by
                            rw [UInt64.toNat_add, UInt64.toNat_add, show (16 : UInt64).toNat = 16 from rfl,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                          omega
                        have hNe0 : ((sampleSlot0.basePtr + ABI.accDataLenOffset + k) ==
                            (info.infoPtr + 16)) = false := by
                          simpa using hNe 0 (by decide)
                        simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), hNe 2 (by decide),
                          hNe 3 (by decide), hNe 4 (by decide), hNe 5 (by decide),
                          hNe 6 (by decide), hNe 7 (by decide), Bool.false_eq_true, ↓reduceIte]
                      let newMem : UInt64 → UInt8 := fun a =>
                        if windows.any (·.contains a) = true then propMem a else s.mem a
                      have hLoadEq : ∀ (m : UInt64 → UInt8),
                          (∀ (k : UInt64), k.toNat < 8 →
                            newMem (sampleSlot0.basePtr + ABI.accDataLenOffset + k) =
                              m (sampleSlot0.basePtr + ABI.accDataLenOffset + k)) →
                          loadBytes newMem (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 =
                            loadBytes m (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 := by
                        intro m hm
                        have h0b := hm 0 (by decide)
                        simp only [UInt64.add_zero] at h0b
                        simp only [loadBytes, h0b, hm 1 (by decide), hm 2 (by decide),
                          hm 3 (by decide), hm 4 (by decide), hm 5 (by decide),
                          hm 6 (by decide), hm 7 (by decide)]
                      cases hOwned : windows.any (fun w => w.isOwned && w.lenChanged) with
                      | false =>
                        have hLd := hLoadEq s.mem fun k hk => by
                          simp only [newMem, hWinConst k hk, hOwned]
                          rfl
                        unfold SlotLayout.curDataLen
                        rw [hLd]
                        exact hLive sampleSlot0 (by simp [sampleLayout1])
                      | true =>
                        have hLd := hLoadEq
                          (storeBytes s.mem (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 100)
                          fun k hk => by
                            simp only [newMem, hWinConst k hk, hOwned, ↓reduceIte]
                            exact hPropByte k hk
                        have hStore100 : loadBytes
                            (storeBytes s.mem (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 100)
                            (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 = 100 := by
                          simp [loadBytes, storeBytes, writeByte, sampleSlot0, ACC_MEM_LO,
                            ABI.accDataLenOffset]
                        unfold SlotLayout.curDataLen
                        rw [hLd, hStore100]
                        decide
              · simp only [resizeCpiHandler, hInfos, hCond, Bool.false_eq_true, ↓reduceIte,
                  Prod.mk.injEq] at hH
                cases hH.1

/-- Non-vacuous proof that `cpiResizeMeta` (`165 -> 100`) satisfies `CpiHostBounded sampleLayout1`! -/
theorem cpi_resize_host_bounded : CpiHostBounded sampleLayout1 cpiResizeMeta := by
  intro args mem md rv mem' md' hHnd hCall hLive
  change (match sysInvokeSignedC args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
      (SvmState.ofMemMeta mem md) with
    | .ok rc s' => some (rc, s'.mem, s'.toMeta) | .err _ _ => none) = some (rv, mem', md') at hCall
  cases hS : sysInvokeSignedC args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
      (SvmState.ofMemMeta mem md) with
  | err _ _ =>
    rw [hS] at hCall
    cases hCall
  | ok rc s' =>
    rw [hS] at hCall
    simp only [Option.some.injEq, Prod.mk.injEq] at hCall
    rcases hCall with ⟨_, rfl, _⟩
    exact sysInvokeSignedC_resize_bounded _ _ _ _ _ (SvmState.ofMemMeta mem md) s' rc
      hHnd hLive hS

/-- Flat 23-byte initial memory for `cpiAfterGoodProg`: serialized 1-slot input (`dataLen = 165`)
    at `ACC_MEM_LO = 0x400000000` plus valid `SolInstruction` (`0x200000f80`), `SolAccountMeta`
    (`0x200000f60`), and pinned writable `SolAccountInfo` (`0x200000f00`) on stack `0x200001000`. -/
def cpiInitMem (a : UInt64) : UInt8 :=
  match a.toNat with
  | 0x400000000 | 0x40000000a | 0x200000f90 | 0x200000f68 | 0x200000f31 => 0x01
  | 0x400000008 => 0xff
  | 0x400000058 | 0x200000f10 => 0xa5
  | 0x200000f80 | 0x200000f20 => 0x30
  | 0x200000f84 | 0x200000f64 | 0x200000f04 | 0x200000f0c | 0x200000f1c | 0x200000f24 => 0x04
  | 0x200000f88 | 0x200000f18 => 0x60
  | 0x200000f89 => 0x0f
  | 0x200000f8c => 0x02
  | 0x200000f60 | 0x200000f00 => 0x10
  | 0x200000f08 => 0x50
  | _ => 0

def cpiTestInput : Input where
  ptr := ACC_MEM_LO
  initMem := cpiInitMem
  initStackSp := 0x200001000
  rodataBase := 0x100000000
  hostState := cpiResizeMeta

theorem cpiInitMem_headers_intact : sampleLayout1.InitHeadersIntact cpiInitMem := by
  intro s hs
  simp only [sampleLayout1, List.mem_singleton] at hs
  subst hs
  decide

theorem cpiInitMem_ixHeaders_intact : sampleLayout1.IxHeadersIntact cpiInitMem := by
  refine ⟨?_, ?_⟩
  · decide
  · decide

/-- Concrete kernel proof that `sol_invoke_signed_c` SUCCEEDS on `cpiInitMem` under
    `cpiResizeMeta` AND genuinely shrinks slot 0's live `curDataLen` from `165` to `100`! -/
theorem cpi_resize_executes_and_shrinks :
    ∃ memPost mdPost,
      solanaSyscallSem.call "sol_invoke_signed_c"
        (0x200001000 - 128, 0x200001000 - 256, 1, 0, 0) cpiInitMem cpiResizeMeta =
        some (0, memPost, mdPost) ∧
      sampleSlot0.curDataLen memPost = 100 := by
  cases h : solanaSyscallSem.call "sol_invoke_signed_c"
      (0x200001000 - 128, 0x200001000 - 256, 1, 0, 0) cpiInitMem cpiResizeMeta with
  | none =>
    exfalso
    have hIsSome : (solanaSyscallSem.call "sol_invoke_signed_c"
        (0x200001000 - 128, 0x200001000 - 256, 1, 0, 0) cpiInitMem cpiResizeMeta).isSome = true := by
      decide
    rw [h] at hIsSome
    cases hIsSome
  | some res =>
    rcases res with ⟨rv, memPost, mdPost⟩
    have hRv : rv = 0 := by
      have hEq : (match solanaSyscallSem.call "sol_invoke_signed_c"
          (0x200001000 - 128, 0x200001000 - 256, 1, 0, 0) cpiInitMem cpiResizeMeta with
        | some (r, _, _) => r | none => 99) = 0 := by decide
      rw [h] at hEq
      exact hEq
    have hLen : sampleSlot0.curDataLen memPost = 100 := by
      have hEq : (match solanaSyscallSem.call "sol_invoke_signed_c"
          (0x200001000 - 128, 0x200001000 - 256, 1, 0, 0) cpiInitMem cpiResizeMeta with
        | some (_, m, _) => sampleSlot0.curDataLen m | none => 0) = 100 := by decide
      rw [h] at hEq
      exact hEq
    subst hRv
    exact ⟨memPost, mdPost, rfl, hLen⟩

/-- End-to-end concrete reachability through a real length-changing CPI (`165 -> 100`):
    `cpiAfterGoodProg` executes `sol_invoke_signed_c`, re-reads `100`, passes `100 >= 72`,
    reaches `.load .b8 7 6 64` at `cPost` with `curDataLen = 100`, and `checkDataLenBounds_sound`
    discharges `StmtAccessInBounds (sampleLayout1.liveRegions cPost.st.mem) cPost.st (.load .b8 7 6 64)`! -/
theorem cpiAfterGood_reaches_post_load :
    ∃ cPost : IRCursor,
      cPost.stmts = [.load .b8 7 6 64, .constImm 8 0] ∧
      sampleSlot0.curDataLen cPost.st.mem = 100 ∧
      IRReachWithCalls cpiAfterGoodProg
        (initCursor cpiAfterGoodProg cpiTestInput cpiAfterGoodProg.entry.blocks[0]!) cPost ∧
      StmtAccessInBounds (sampleLayout1.liveRegions cPost.st.mem) cPost.st (.load .b8 7 6 64) := by
  obtain ⟨memPost, mdPost, hCpiCall, hPostLen⟩ := cpi_resize_executes_and_shrinks
  let c0 := initCursor cpiAfterGoodProg cpiTestInput cpiAfterGoodProg.entry.blocks[0]!
  let c1 : IRCursor := { c0 with
    stmts := [.load .b8 2 1 80]
    st := c0.st.setVReg 1 (c0.st.vregs 0 + signExt32 8) }
  have hS1 : IRStep cpiAfterGoodProg c0 c1 := .plain rfl rfl rfl
  let c2 : IRCursor := { c1 with stmts := [], st := c1.st.setVReg 2 165 }
  have hS2 : IRStep cpiAfterGoodProg c1 c2 := by
    have hV1 : c1.st.vregs 1 + signExt16 80 = sampleSlot0.basePtr + ABI.accDataLenOffset := by
      change ACC_MEM_LO + signExt32 8 + signExt16 80 = sampleSlot0.basePtr + ABI.accDataLenOffset
      decide
    have hMem1 : c1.st.mem = cpiInitMem := rfl
    have hLd165 : loadBytes cpiInitMem (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 = 165 := by
      decide
    exact .plain rfl rfl (by simp only [evalIRStmt, hV1, hMem1, hLd165])
  let c3 : IRCursor := { c2 with
    bid := 2, stmts := cpiAfterGoodProg.entry.blocks[2]!.stmts.toList,
    st := bindBlockParams #[] #[] c2.st }
  have hJ1 : IRStep cpiAfterGoodProg c2 c3 := by
    have hTerm : evalIRTerm cpiAfterGoodProg.entry.blocks[0]!.term c2.st = .jump 2 #[] := by
      simp [cpiAfterGoodProg, evalIRTerm, c2, IRState.setVReg, CmpOp.evalU64]
      decide
    exact .jump rfl (by rfl) hTerm (by rfl) rfl
  let st3a := c3.st.setVReg 10 (c3.st.stackPtr + signExt16 (-128))
  let st3b := st3a.setVReg 11 (st3a.stackPtr + signExt16 (-256))
  let st3c := st3b.setVReg 12 (signExt32 1)
  let st3d := st3c.setVReg 13 (signExt32 0)
  let st3e := st3d.setVReg 14 (signExt32 0)
  let cPreCpi : IRCursor := { c3 with
    stmts := [.syscall (some 4) "sol_invoke_signed_c" #[10, 11, 12, 13, 14], .load .b8 5 1 80],
    st := st3e }
  have hPrep : IRSegs cpiAfterGoodProg c3 cPreCpi :=
    .step (.plain rfl rfl rfl) (.step (.plain rfl rfl rfl) (.step (.plain rfl rfl rfl)
      (.step (.plain rfl rfl rfl) (.single (.plain rfl rfl rfl)))))
  let cAfterCpi : IRCursor := { cPreCpi with
    stmts := [.load .b8 5 1 80], st := hostResult cPreCpi.st (some 4) 0 memPost, env := mdPost }
  have hCpiStep : IRStep cpiAfterGoodProg cPreCpi cAfterCpi := by
    refine .syscall rfl ?_
    have hArgsEq : evalCallArgs cPreCpi.st #[10, 11, 12, 13, 14] =
        (0x200001000 - 128, 0x200001000 - 256, 1, 0, 0) := by decide
    have hMemEq : cPreCpi.st.mem = cpiInitMem := rfl
    have hEnvEq : cPreCpi.env = cpiResizeMeta := rfl
    rw [hArgsEq, hMemEq, hEnvEq]
    exact hCpiCall
  let cAfterReload : IRCursor := { cAfterCpi with stmts := [], st := cAfterCpi.st.setVReg 5 100 }
  have hReload : IRStep cpiAfterGoodProg cAfterCpi cAfterReload := by
    have hV1 : cAfterCpi.st.vregs 1 + signExt16 80 =
        sampleSlot0.basePtr + ABI.accDataLenOffset := by
      change ACC_MEM_LO + signExt32 8 + signExt16 80 = sampleSlot0.basePtr + ABI.accDataLenOffset
      decide
    have hMemPost : loadBytes cAfterCpi.st.mem (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 =
        100 := by
      apply UInt64.toNat_inj.mp
      simpa [cAfterCpi, hostResult, IRState.setVReg, SlotLayout.curDataLen] using hPostLen
    exact .plain rfl rfl (by simp only [evalIRStmt, hV1, hMemPost])
  let cB3 : IRCursor := { cAfterReload with
    bid := 3, stmts := cpiAfterGoodProg.entry.blocks[3]!.stmts.toList,
    st := bindBlockParams #[] #[] cAfterReload.st }
  have hJ2 : IRStep cpiAfterGoodProg cAfterReload cB3 := by
    have hTerm : evalIRTerm cpiAfterGoodProg.entry.blocks[2]!.term cAfterReload.st =
        .jump 3 #[] := by
      simp [cpiAfterGoodProg, evalIRTerm, cAfterReload, IRState.setVReg, CmpOp.evalU64]
      decide
    exact .jump rfl (by rfl) hTerm (by rfl) rfl
  let cPost : IRCursor := { cB3 with
    stmts := [.load .b8 7 6 64, .constImm 8 0], st := cB3.st.setVReg 6 (cB3.st.vregs 1 + signExt32 88) }
  have hAdd88 : IRStep cpiAfterGoodProg cB3 cPost := .plain rfl rfl rfl
  have hSeg : IRSegs cpiAfterGoodProg c0 cPost :=
    .step hS1 (.step hS2 (.step hJ1 (IRSegs.trans hPrep
      (.step hCpiStep (.step hReload (.step hJ2 (.single hAdd88)))))))
  have hReach : IRReachWithCalls cpiAfterGoodProg c0 cPost := irReachWithCalls_of_irSegs hSeg
  have hValid : ValidDataLenEntryState cpiAfterGoodCert sampleLayout1 cpiAfterGoodProg cpiTestInput :=
    { hMinSlots := by decide
      hHeaders := cpiInitMem_headers_intact
      hIxHeaders := cpiInitMem_ixHeaders_intact
      hInputPtr := rfl
      hRodata := rfl
      hStackLo := by decide
      hStackHi := by decide }
  have hSafe := (checkDataLenBounds_sound cpiAfterGood_cert_checks hValid cpi_resize_host_bounded
    (by rfl) hReach).2 (.load .b8 7 6 64) [.constImm 8 0] rfl
  exact ⟨cPost, rfl, hPostLen, hReach, hSafe⟩

end LeanSVM.Compiler.DataLenBounds.CpiTests

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.DataLenBounds.CpiTests"
