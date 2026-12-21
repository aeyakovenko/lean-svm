/-
  LeanSVM.Compiler.DataLenBoundsVCTest
  Kernel-verified positive, negative (distinguishing), multi-slot, clock-sysvar, and post-CPI
  regression tests for `DataLenBoundsVC` / `DataLenBoundsSound` (`aeyakovenko/lean-svm#136`).

  Every test compiles purely in the Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`).
-/
import LeanSVM.Compiler.DataLenBoundsSound
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds.Tests

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds

/-! ### 1. Positive Test: Guarded Read + Write (`dataLen < 165 -> err`, access `[64..72)`) -/

def guardedProg : Program where
  entry := {
    name := "guarded_handler"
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
          .binImm .add64 4 1 88,
          .load .b8 5 4 64,
          .binImm .add64 6 5 1,
          .store .b8 4 64 6,
          .constImm 7 0
        ]
        term := .ret 7 }
    ]
  }
  rodata := ByteArray.empty

def guardedCert : DataLenBoundsCert :=
  (synthDataLenBoundsCert guardedProg).getD default

theorem guarded_synth_some : (synthDataLenBoundsCert guardedProg).isSome = true := by
  decide

theorem guarded_cert_minSlots : guardedCert.minSlots = 1 := by
  decide

theorem guarded_cert_checks : checkDataLenBounds guardedCert guardedProg = true := by
  decide

/-- Concrete 1-slot `DataLenLayout` (`dataLen = 165`, `reserved = 165 + 10240`) demonstrating
    non-vacuous instantiation of `checkDataLenBounds_sound` and `Simd0460.StrictState.checkReadRegions`. -/
def sampleSlot0 : SlotLayout where
  basePtr := ACC_MEM_LO + 8
  dataLen := 165
  reserved := 165 + 10240
  region := { mapped := 165, reserved := 165 + 10240, writable := true, delta := 0 }
  hMapped := rfl
  hRes := rfl
  hLeRes := by decide
  hGeLo := by decide
  hNoWrap := by decide

def sampleLayout1 : DataLenLayout where
  inputBase := ACC_MEM_LO
  slots := [sampleSlot0]
  ixBase := ACC_MEM_LO + 8 + 88 + 165 + 10240 + 8
  rodataBase := 0x100000000
  hInputGe := by decide
  hInputNW := by decide
  hSlot0 := by
    intro s0 h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rfl
  hSlotStep := by
    intro k sk sn _ hsn
    cases k with
    | zero => simp at hsn
    | succ k' => simp at hsn
  hDisjSlots := by
    intro i j si sj hi hj hne
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ _ => simp at hj
    | succ _ => simp at hi
  hInputDisj := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    decide
  hIxNW := by decide
  hIxDisj := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    decide
  hRodataLo := by decide

theorem guarded_sound_instantiated {x : Input} {c : IRCursor}
    (hHdr : sampleLayout1.HeadersIntact x.initMem)
    (hPtr : x.ptr = ACC_MEM_LO)
    (hRo : x.rodataBase = 0x100000000)
    (hSp : x.initStackSp = 0x200001000)
    (hCpi : CpiPreservesHeaders sampleLayout1)
    (hReach : IRSegs guardedProg (initCursor guardedProg x guardedProg.entry.blocks[0]!) c)
    {s : Stmt} {rest : List Stmt} (hStmts : c.stmts = s :: rest) :
    StmtAccessInBounds sampleLayout1.regions c.st s := by
  have hValid : ValidDataLenEntryState guardedCert sampleLayout1 guardedProg x :=
    { hMinSlots := by
        rw [guarded_cert_minSlots]
        decide
      hHeaders := hHdr
      hInputPtr := hPtr
      hRodata := hRo
      hStackLo := by
        rw [hSp]
        decide
      hStackHi := by
        rw [hSp]
        decide }
  exact (checkDataLenBounds_sound guarded_cert_checks hValid hCpi (by rfl) hReach).2 s rest hStmts

/-! ### 2. Negative (Distinguishing) Tests: Unguarded & Straddling Reads Rejected -/

/-- Unguarded IR handler: reads `u64` at `dataPtr + 64` WITHOUT checking `dataLen`. -/
def unguardedProg : Program where
  entry := {
    name := "unguarded_handler"
    params := #[0]
    blocks := #[
      { id := 0
        stmts := #[
          .binImm .add64 1 0 8,
          .binImm .add64 4 1 88,
          .load .b8 5 4 64
        ]
        term := .ret 5 }
    ]
  }
  rodata := ByteArray.empty

theorem unguarded_synth_none : synthDataLenBoundsCert unguardedProg = none := by
  decide

/-- Universal rejection: NO certificate `cert` can make `checkDataLenBounds cert unguardedProg = true`! -/
theorem unguarded_rejected_for_all_certs (cert : DataLenBoundsCert) :
    checkDataLenBounds cert unguardedProg = false := by
  cases h : checkDataLenBounds cert unguardedProg
  · rfl
  · exfalso
    simp only [checkDataLenBounds, Bool.and_eq_true] at h
    rcases h with ⟨⟨hAbi, hFunc⟩, _⟩
    simp only [checkEntryAbi, unguardedProg, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hAbi
    rcases hAbi with ⟨⟨hPml, hPkSz⟩, hAbi0⟩
    have hSz1 : (#[0] : Array VReg).size = 1 := rfl
    simp only [hSz1, show (1 = 0) ↔ False by decide, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hAbi0
    simp only [checkFuncDataLenBounds, unguardedProg, Bool.and_eq_true, List.all_eq_true] at hFunc
    rcases hFunc with ⟨⟨_, hB0⟩, hAll⟩
    simp only [findBlockById?, List.find?, beq_self_eq_true] at hB0
    cases hGet0 : assocGet cert.entry.blocks 0 with
    | none => simp [hGet0] at hB0
    | some env0 =>
      rw [hGet0] at hB0
      simp only [Bool.and_eq_true] at hB0
      have hKLlen : cert.entry.paramKinds.toList.length = 1 := by
        rw [Array.length_toList, hPkSz]
        rfl
      cases hKL : cert.entry.paramKinds.toList with
      | nil =>
        rw [hKL] at hKLlen
        cases hKLlen
      | cons k0 krest =>
        have hk0 : k0 = .inputPtr := by
          have hPos : 0 < cert.entry.paramKinds.size := by omega
          have hGet : cert.entry.paramKinds[0]! = k0 := by
            simp [getElem!_pos, hPos, ← Array.getElem_toList, hKL]
          rw [← hGet]
          exact hAbi0.1
        have hInitEq : DataLenEnv.ofParams #[0] cert.entry.paramKinds cert.entry.paramMinLens =
            ({ regs := [], minLen := [] } : DataLenEnv).setReg 0 .inputPtr := by
          unfold DataLenEnv.ofParams
          rw [hPml, hKL, hk0]
          rfl
        have hLe := hB0.2
        rw [hInitEq] at hLe
        simp only [DataLenEnv.le, Bool.and_eq_true, List.all_eq_true] at hLe
        have hMin0 : env0.getMinLen 0 = 0 := by
          unfold DataLenEnv.getMinLen
          cases hm : assocGet env0.minLen 0 with
          | none => rfl
          | some m =>
            have hMle := of_decide_eq_true (hLe.2 (0, m) (assocGet_some_mem hm))
            have hZ : (({ regs := [], minLen := [] } : DataLenEnv).setReg 0 .inputPtr).getMinLen 0 = 0 := rfl
            rw [hZ] at hMle
            simp only [Option.getD_some]
            omega
        have hReg0 : env0.getReg 0 = .inputPtr ∨ env0.getReg 0 = .unknown := by
          unfold DataLenEnv.getReg
          cases hr0 : assocGet env0.regs 0 with
          | none => exact Or.inr rfl
          | some k =>
            have hKl := hLe.1 (0, k) (assocGet_some_mem hr0)
            have hI0 : (({ regs := [], minLen := [] } : DataLenEnv).setReg 0 .inputPtr).getReg 0 =
                .inputPtr := rfl
            rw [hI0] at hKl
            cases k with
            | unknown => exact Or.inr rfl
            | inputPtr => exact Or.inl rfl
            | _ => simp [PtrKind.le] at hKl
        have hBlk0 := hAll { id := 0, stmts := #[.binImm .add64 1 0 8, .binImm .add64 4 1 88,
            .load .b8 5 4 64], term := .ret 5 } (by simp)
        unfold checkBlock at hBlk0
        dsimp only at hBlk0
        rw [hGet0] at hBlk0
        simp only [Bool.and_eq_true] at hBlk0
        have hSt := hBlk0.2
        dsimp only [checkAndStepStmts, checkAndStepStmt] at hSt
        rcases hReg0 with hIn | hUnk
        · rw [hIn] at hSt
          cases hlt : decide (0 < cert.minSlots) with
          | false =>
            simp only [transferBinImm, hlt, Bool.and_false, getReg_setReg_same,
              checkMemAccess, Bool.not_false] at hSt
            cases hSt
          | true =>
            have hT1 : transferBinImm cert.minSlots .add64 .inputPtr 8 = .slotBase 0 := by
              simp [transferBinImm, hlt]
            have hT2 : transferBinImm cert.minSlots .add64 (.slotBase 0) 88 = .slotData 0 0 := rfl
            rw [hT1, getReg_setReg_same, hT2, getReg_setReg_same] at hSt
            have hM2 : ((env0.setReg 1 (.slotBase 0)).setReg 4 (.slotData 0 0)).getMinLen 0 = 0 := by
              rw [getMinLen_setReg, getMinLen_setReg, hMin0]
            have hFail : checkMemAccess ((env0.setReg 1 (.slotBase 0)).setReg 4 (.slotData 0 0))
                false (.slotData 0 0) (64 : Int16).toInt (rodataStride .b8) = false := by
              simp only [checkMemAccess, hM2, rodataStride, show (64 : Int16).toInt = 64 by decide]
              decide
            rw [hFail] at hSt
            cases hSt
        · rw [hUnk] at hSt
          simp only [transferBinImm, getReg_setReg_same, checkMemAccess, Bool.not_false] at hSt
          cases hSt

/-- Boundary-straddling IR handler: guards `dataLen >= 64` (passes `dataLen = 64`), then loads
    `u64` at `dataPtr + 64` (bytes `[64..72)` straddling into the 10 KiB growth reserve!). -/
def straddlingProg : Program where
  entry := {
    name := "straddling_handler"
    params := #[0]
    blocks := #[
      { id := 0
        stmts := #[
          .binImm .add64 1 0 8,
          .load .b8 2 1 80
        ]
        term := .brCmpImm .ult 2 64 1 #[] 2 #[] },
      { id := 1
        stmts := #[.constImm 3 1]
        term := .ret 3 },
      { id := 2
        stmts := #[
          .binImm .add64 4 1 88,
          .load .b8 5 4 64
        ]
        term := .ret 5 }
    ]
  }
  rodata := ByteArray.empty

theorem straddling_synth_none : synthDataLenBoundsCert straddlingProg = none := by
  decide

/-! ### 3. Multi-Slot (`==` & `>=`) + Clock Sysvar + Cross-Slot Write Test -/

/-- Two-slot handler:
    - Slot 0: checks `dataLen == 165`, advances via Solana ABI stride to Slot 1
    - Calls `sol_get_clock_sysvar` into stack buffer (`r10 - 64`)
    - Slot 1: checks `dataLen >= 82`
    - Reads `u64` from Slot 0 `[64..72)`, writes `u64` to Slot 1 `[72..80)`, reads `u8` at `[81..82)`. -/
def multiSlotProg : Program where
  entry := {
    name := "multi_slot_handler"
    params := #[0]
    blocks := #[
      { id := 0
        stmts := #[
          .binImm .add64 1 0 8,
          .load .b8 2 1 80
        ]
        term := .brCmpImm .eq 2 165 2 #[] 1 #[] },
      { id := 1
        stmts := #[.constImm 3 1]
        term := .ret 3 },
      { id := 2
        stmts := #[
          .binImm .add64 10 2 10343,
          .binImm .and64 11 10 (-8),
          .binOp .add64 12 1 11,
          .stackAddr 13 (-64),
          .syscall (some 14) "sol_get_clock_sysvar" #[13],
          .load .b8 15 12 80
        ]
        term := .brCmpImm .uge 15 82 3 #[] 1 #[] },
      { id := 3
        stmts := #[
          .binImm .add64 20 1 88,
          .load .b8 21 20 64,
          .binImm .add64 22 12 88,
          .store .b8 22 72 21,
          .load .b1 23 22 81,
          .constImm 24 0
        ]
        term := .ret 24 }
    ]
  }
  rodata := ByteArray.empty

def multiSlotCert : DataLenBoundsCert :=
  (synthDataLenBoundsCert multiSlotProg).getD default

theorem multiSlot_synth_some : (synthDataLenBoundsCert multiSlotProg).isSome = true := by
  decide

theorem multiSlot_minSlots_eq_2 : multiSlotCert.minSlots = 2 := by
  decide

theorem multiSlot_cert_checks : checkDataLenBounds multiSlotCert multiSlotProg = true := by
  decide

/-! ### 4. Post-CPI `after` Stage Tests (Stale Pre-CPI Guard Rejected, Re-Guarded Accepted) -/

/-- Post-CPI handler that FAILS to re-check `data_len` after `sol_invoke_signed_c`. -/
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
          .syscall (some 4) "sol_invoke_signed_c" #[],
          .binImm .add64 5 1 88,
          .load .b8 6 5 64
        ]
        term := .ret 6 }
    ]
  }
  rodata := ByteArray.empty

theorem cpiAfterBad_synth_none : synthDataLenBoundsCert cpiAfterBadProg = none := by
  decide

/-- Post-CPI handler that RE-READS `[slotBase + 80]` and RE-GUARDS `dataLen >= 72` after CPI. -/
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
          .syscall (some 4) "sol_invoke_signed_c" #[],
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

end LeanSVM.Compiler.DataLenBounds.Tests

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.DataLenBounds.Tests"
