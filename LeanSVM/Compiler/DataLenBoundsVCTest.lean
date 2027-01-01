/-
  LeanSVM.Compiler.DataLenBoundsVCTest
  Kernel-verified positive, universal negative (distinguishing), multi-slot, memory-reading
  syscall, nested helper-call, stack-buffer, and stale-post-CPI regression tests for `DataLenBoundsVC` /
  `DataLenBoundsSound` (`aeyakovenko/lean-svm#136`).

  Every test compiles purely in the Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`).
-/
import LeanSVM.Compiler.DataLenBoundsInfer
import LeanSVM.Compiler.DataLenBoundsSound
import LeanSVM.Compiler.DataLenBoundsNeutral
import LeanSVM.Compiler.DataLenBoundsSynth
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds.Tests

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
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

/-- Concrete 1-slot `DataLenLayout` (`initDataLen = 165`, `reserved = 165 + 10240`) with dynamic
    live length `curDataLen mem` read from `[basePtr + 80..88)`. -/
def sampleSlot0 : SlotLayout where
  basePtr := ACC_MEM_LO + 8
  initDataLen := 165
  reserved := 165 + 10240
  hLeRes := by decide
  hGeLo := by decide
  hNoWrap := by decide

def sampleLayout1 : DataLenLayout where
  inputBase := ACC_MEM_LO
  slots := [sampleSlot0]
  ixBase := ACC_MEM_LO + 8 + 10504 + 8
  ixLen := 0
  hIxLen := by decide
  hNumLt := by decide
  hIxGe := by decide
  hIxEnd := by decide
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
  hProgNW := by decide
  hRodataLo := by decide

/-- Non-vacuous CPI-free soundness instantiation with no hypothesis on the CPI host. -/
theorem guarded_sound_instantiated {x : Input} {c : IRCursor}
    (hHdr : sampleLayout1.InitHeadersIntact x.initMem)
    (hIx : sampleLayout1.IxHeadersIntact x.initMem)
    (hPtr : x.ptr = ACC_MEM_LO)
    (hRo : x.rodataBase = 0x100000000)
    (hSp : x.initStackSp = 0x200001000)
    (hReach : IRReachWithCalls guardedProg (initCursor guardedProg x guardedProg.entry.blocks[0]!) c)
    {s : Stmt} {rest : List Stmt} (hStmts : c.stmts = s :: rest) :
    StmtAccessInBounds (sampleLayout1.liveRegions c.st.mem) c.st s := by
  have hValid : ValidDataLenEntryState guardedCert sampleLayout1 guardedProg x :=
    { hMinSlots := by
        rw [guarded_cert_minSlots]
        decide
      hHeaders := hHdr
      hIxHeaders := hIx
      hInputPtr := hPtr
      hRodata := hRo
      hStackLo := by
        rw [hSp]
        decide
      hStackHi := by
        rw [hSp]
        decide }
  exact (checkDataLenBounds_sound_no_cpi guarded_cert_checks hValid (by decide) (by rfl)
    hReach).2 s rest hStmts

/-! ### 2. Shared Universal-Rejection Helper & Negative (Distinguishing) Tests -/

/-- Shared extractor for universal-rejection proofs on 1-param (`#[0]`) entry programs whose first
    block has `id = 0`: extracts `env0` at block 0, `env0.getMinLen 0 = 0`, `env0.getReg 0 ∈
    {.inputPtr, .unknown}`, and the block-checking witness for every block in `prog.entry`. -/
theorem entry1_block0_bounds {prog : Program} {cert : DataLenBoundsCert} {b0 : Block}
    (hParams : prog.entry.params = #[0])
    (hB0Find : findBlockById? prog.entry.blocks.toList 0 = some b0)
    (hOk : checkDataLenBounds cert prog = true) :
    ∃ env0 : DataLenEnv,
      assocGet cert.entry.blocks 0 = some env0 ∧
      env0.getMinLen 0 = 0 ∧
      (env0.getReg 0 = .inputPtr ∨ env0.getReg 0 = .unknown) ∧
      env0.numAccs = none ∧
      env0.walk = [] ∧
      ∀ blk ∈ prog.entry.blocks.toList,
        checkBlock cert.minSlots prog.helpers.toList cert.helpers prog.entry.blocks.toList
          cert.entry blk = true := by
  simp only [checkDataLenBounds, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨hAbi, hFunc⟩, _⟩
  simp only [checkEntryAbi, hParams, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hAbi
  rcases hAbi with ⟨⟨⟨⟨hPml, hPre⟩, hPkSz⟩, _⟩, hAbi0⟩
  have hSz1 : (#[0] : Array VReg).size = 1 := rfl
  simp only [hSz1, show (1 = 0) ↔ False by decide, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hAbi0
  simp only [checkFuncDataLenBounds, hB0Find, Bool.and_eq_true, List.all_eq_true] at hFunc
  rcases hFunc with ⟨⟨_, hB0⟩, hAll⟩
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
      have hInitEq : DataLenEnv.ofParams prog.entry.params cert.entry.paramKinds
          cert.entry.paramMinLens cert.entry.paramPreCpi cert.entry.paramUsed =
          ({ regs := [], minLen := [], preCpi := true, used := cert.entry.paramUsed } : DataLenEnv).setReg 0
            .inputPtr := by
        unfold DataLenEnv.ofParams
        rw [hParams, hPml, hPre, hKL, hk0]
        rfl
      have hLe := hB0.2
      rw [hInitEq] at hLe
      simp only [DataLenEnv.le, Bool.and_eq_true, List.all_eq_true] at hLe
      have hMin0 : env0.getMinLen 0 = 0 := by
        unfold DataLenEnv.getMinLen
        cases hm : assocGet env0.minLen 0 with
        | none => rfl
        | some m =>
          have hMle := of_decide_eq_true (hLe.1.1.1.2 (0, m) (assocGet_some_mem hm))
          have hZ : (({ regs := [], minLen := [], preCpi := true, used := cert.entry.paramUsed } :
              DataLenEnv).setReg 0 .inputPtr).getMinLen 0 = 0 := rfl
          rw [hZ] at hMle
          simp only [Option.getD_some]
          omega
      have hReg0 : env0.getReg 0 = .inputPtr ∨ env0.getReg 0 = .unknown := by
        unfold DataLenEnv.getReg
        cases hr0 : assocGet env0.regs 0 with
        | none => exact Or.inr rfl
        | some k =>
          have hKl := hLe.1.1.1.1.2 (0, k) (assocGet_some_mem hr0)
          have hI0 : (({ regs := [], minLen := [], preCpi := true, used := cert.entry.paramUsed } :
              DataLenEnv).setReg 0 .inputPtr).getReg 0 = .inputPtr := rfl
          rw [hI0] at hKl
          cases k with
          | unknown => exact Or.inr rfl
          | inputPtr => exact Or.inl rfl
          | _ => simp [PtrKind.le] at hKl
      have hNum0 : env0.numAccs = none := by
        have h := hLe.1.1.2.2
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact eq_of_beq h
        · exact (eq_of_beq h).symm
      have hWalk0 : env0.walk = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
          have h := hLe.1.2 p hp
          simp [walk_setReg, walkKill] at h
      exact ⟨env0, rfl, hMin0, hReg0, hNum0, hWalk0, hAll⟩

private theorem getMinLen_le_of_le {a b : DataLenEnv} {slot : Nat}
    (h : a.le b = true) : b.getMinLen slot ≤ a.getMinLen slot := by
  simp only [DataLenEnv.le, Bool.and_eq_true, List.all_eq_true] at h
  unfold DataLenEnv.getMinLen
  cases hm : assocGet b.minLen slot with
  | none => simp
  | some m =>
    have hM := of_decide_eq_true (h.1.1.1.2 (slot, m) (assocGet_some_mem hm))
    simpa [DataLenEnv.getMinLen] using hM

private theorem getReg_le_of_le {a b : DataLenEnv} {r : VReg}
    (h : a.le b = true) : PtrKind.le (a.getReg r) (b.getReg r) = true := by
  simp only [DataLenEnv.le, Bool.and_eq_true, List.all_eq_true] at h
  unfold DataLenEnv.getReg
  cases hr : assocGet b.regs r with
  | none => simp [PtrKind.le]
  | some k => exact h.1.1.1.1.2 (r, k) (assocGet_some_mem hr)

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

/-- Universal rejection: no certificate `cert` satisfies `checkDataLenBounds cert unguardedProg`. -/
theorem unguarded_rejected_for_all_certs (cert : DataLenBoundsCert) :
    checkDataLenBounds cert unguardedProg = false := by
  cases h : checkDataLenBounds cert unguardedProg
  · rfl
  · exfalso
    obtain ⟨env0, hGet0, hMin0, hReg0, hNum0, hWalk0, hAll⟩ :=
      entry1_block0_bounds (b0 := unguardedProg.entry.blocks[0]!) rfl (by decide) h
    have hBlk0 := hAll { id := 0, stmts := #[.binImm .add64 1 0 8, .binImm .add64 4 1 88,
      .load .b8 5 4 64], term := .ret 5 } (by simp [unguardedProg])
    unfold checkBlock at hBlk0
    dsimp only [unguardedProg] at hBlk0
    rw [hGet0] at hBlk0
    simp only [Bool.and_eq_true] at hBlk0
    have hSt := hBlk0.2
    rw [stmts_eq_core _ _ _ _ _ _ hWalk0 (by decide)] at hSt
    dsimp only [coreStmts, checkAndStepStmtCore] at hSt
    simp only [walkReadOk_nil, walk_setReg, hWalk0, walkKill_nil, Bool.or_false] at hSt
    have hEnd0 : ∀ k imm, endKindImm env0.numAccs .add64 k imm = none := fun k imm => by
      rw [hNum0]
      cases k
      all_goals rfl
    simp only [numAccs_setReg, hEnd0, Option.getD_none] at hSt
    rcases hReg0 with hIn | hUnk
    · rw [hIn] at hSt
      cases hlt : decide (0 < cert.minSlots) with
      | false =>
        simp only [transferBinImm, hlt, Bool.and_false, getReg_setReg_same,
          checkMemAccess, checkSlotBaseAccess, Bool.not_false] at hSt
        cases hSt
      | true =>
        have hT1 : transferBinImm cert.minSlots env0.preCpi .add64 .inputPtr 8 = .slotBase 0 := by
          simp [transferBinImm, hlt]
        have hT2 : transferBinImm cert.minSlots (env0.setReg 1 (.slotBase 0)).preCpi .add64
            (.slotBase 0) 88 = .slotData 0 0 := rfl
        rw [hT1, getReg_setReg_same, hT2, getReg_setReg_same] at hSt
        have hM2 : ((env0.setReg 1 (.slotBase 0)).setReg 4 (.slotData 0 0)).getMinLen 0 = 0 := by
          rw [getMinLen_setReg, getMinLen_setReg, hMin0]
        have hFail : checkMemAccess ((env0.setReg 1 (.slotBase 0)).setReg 4 (.slotData 0 0))
            false (.slotData 0 0) (64 : Int16).toInt (rodataStride .b8) = false := by
          simp only [checkMemAccess, hM2, rodataStride, show (64 : Int16).toInt = 64 by decide]
          decide
        rw [hFail, Bool.false_and] at hSt
        cases hSt
    · rw [hUnk] at hSt
      simp only [transferBinImm, getReg_setReg_same, checkMemAccess, Bool.false_and, Bool.not_false] at hSt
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

/-- Universal rejection: no certificate `cert` satisfies `checkDataLenBounds cert straddlingProg`
    (the `!(dataLen < 64)` branch refines `minLen[0]` to at most `64`, rejecting `[64..72)`!). -/
theorem straddling_rejected_for_all_certs (cert : DataLenBoundsCert) :
    checkDataLenBounds cert straddlingProg = false := by
  cases h : checkDataLenBounds cert straddlingProg
  · rfl
  · exfalso
    obtain ⟨env0, hGet0, hMin0, hReg0, hNum0, hWalk0, hAll⟩ :=
      entry1_block0_bounds (b0 := straddlingProg.entry.blocks[0]!) rfl (by decide) h
    let b0 : Block := {
      id := 0
      stmts := #[.binImm .add64 1 0 8, .load .b8 2 1 80]
      term := .brCmpImm .ult 2 64 1 #[] 2 #[] }
    let b2 : Block := {
      id := 2
      stmts := #[.binImm .add64 4 1 88, .load .b8 5 4 64]
      term := .ret 5 }
    have hBlk0 := hAll b0 (by simp [straddlingProg, b0])
    have hBlk2 := hAll b2 (by simp [straddlingProg, b2])
    unfold checkBlock at hBlk0 hBlk2
    dsimp only [straddlingProg, b0, b2] at hBlk0 hBlk2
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
        change (let (tEnv, eEnv) := refineTerm (.brCmpImm .ult 2 64 1 #[] 2 #[]) envEnd0
          checkEdge straddlingProg.entry.blocks.toList cert.entry.blocks tEnv 1 #[] &&
          checkEdge straddlingProg.entry.blocks.toList cert.entry.blocks eEnv 2 #[]) = true at hSt0
        have hEnd0Reg2 : envEnd0.getReg 2 = .slotDataLen 0 := getReg_setReg_same _ _ _
        simp only [refineTerm, hEnd0Reg2, Bool.and_eq_true] at hSt0
        have hEdge2 := hSt0.2
        unfold checkEdge at hEdge2
        have hFind2 : findBlockById? straddlingProg.entry.blocks.toList 2 = some b2 := by
          decide
        rw [hFind2] at hEdge2
        cases hGet2 : assocGet cert.entry.blocks 2 with
        | none => simp [hGet2] at hEdge2
        | some env2 =>
          rw [hGet2] at hEdge2 hBlk2
          simp only [Bool.and_eq_true] at hEdge2 hBlk2
          have hLe2 : (refineCmpTrue (CmpOp.ult.invert) 0 (signExt32 64) envEnd0).le env2 = true := by
            simpa [DataLenEnv.bindParams, b2, refineKind, walkRefine] using hEdge2.2
          have hMinEnd0 : envEnd0.getMinLen 0 = 0 := by
            simp only [envEnd0, getMinLen_setReg, hMin0]
          have h64Nat : (signExt32 64).toNat = 64 := by decide
          have hMin2Le : env2.getMinLen 0 ≤ 64 := by
            have h1 := getMinLen_le_of_le (slot := 0) hLe2
            have hRef : (refineCmpTrue (CmpOp.ult.invert) 0 (signExt32 64) envEnd0).getMinLen 0 =
                64 := by
              simp only [refineCmpTrue, CmpOp.invert, DataLenEnv.raiseMinLen, hMinEnd0, h64Nat,
                Nat.max_eq_right (Nat.zero_le _), show (64 == 0) = false by decide,
                Bool.false_eq_true, ↓reduceIte]
              simp only [DataLenEnv.getMinLen, assocGet_set_same, Option.getD_some]
            omega
          have hReg1Le : PtrKind.le (.slotBase 0) (env2.getReg 1) = true := by
            have h1 := getReg_le_of_le (r := 1) hLe2
            have hE1 : (refineCmpTrue (CmpOp.ult.invert) 0 (signExt32 64) envEnd0).getReg 1 =
                .slotBase 0 := by
              simp only [refineCmpTrue, CmpOp.invert, DataLenEnv.raiseMinLen, hMinEnd0, h64Nat,
                Nat.max_eq_right (Nat.zero_le _), show (64 == 0) = false by decide,
                Bool.false_eq_true, ↓reduceIte, DataLenEnv.getReg, envEnd0]
              change ((env0.setReg 1 (.slotBase 0)).setReg 2 (.slotDataLen 0)).getReg 1 = .slotBase 0
              rw [getReg_setReg_ne _ 2 1 _ (by decide), getReg_setReg_same]
            simpa [hE1] using h1
          have hNum2 : env2.numAccs = none := by
            have h := hLe2
            simp only [DataLenEnv.le, Bool.and_eq_true, Bool.or_eq_true] at h
            have hA : (refineCmpTrue (CmpOp.ult.invert) 0 (signExt32 64) envEnd0).numAccs =
                none := by
              simp only [refineCmpTrue, CmpOp.invert, DataLenEnv.raiseMinLen, hMinEnd0, h64Nat,
                Nat.max_eq_right (Nat.zero_le _), show (64 == 0) = false by decide,
                Bool.false_eq_true, ↓reduceIte, envEnd0, numAccs_setReg, hNum0]
            rcases h.1.1.2.2 with hn | hn
            · exact eq_of_beq hn
            · rw [hA] at hn
              exact (eq_of_beq hn).symm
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
          simp only [walkReadOk_nil, walk_setReg, hWalk2, walkKill_nil, Bool.or_false] at hSt2
          have hEnd2 : ∀ k imm, endKindImm env2.numAccs .add64 k imm = none := fun k imm => by
            rw [hNum2]
            cases k
            all_goals rfl
          simp only [hEnd2, Option.getD_none] at hSt2
          cases hk1 : env2.getReg 1 with
          | slotBase s =>
            rw [hk1] at hReg1Le hSt2
            have hs0 : s = 0 := by
              simp only [PtrKind.le, decide_eq_true_eq] at hReg1Le
              cases hReg1Le
              rfl
            subst hs0
            have hT4 : transferBinImm cert.minSlots env2.preCpi .add64 (.slotBase 0) 88 =
                .slotData 0 0 := rfl
            rw [hT4, getReg_setReg_same] at hSt2
            have hM4 : (env2.setReg 4 (.slotData 0 0)).getMinLen 0 ≤ 64 := by
              rw [getMinLen_setReg]
              exact hMin2Le
            have hFail : checkMemAccess (env2.setReg 4 (.slotData 0 0)) false (.slotData 0 0)
                (64 : Int16).toInt (rodataStride .b8) = false := by
              simp only [checkMemAccess, rodataStride, show (64 : Int16).toInt = 64 by decide,
                Bool.false_eq_true, ↓reduceIte]
              have hF1 : decide (-88 ≤ (0 : Int) + 64 ∧ (0 : Int) + 64 + (8 : Nat) ≤ 0) = false := by
                decide
              have hF2 : decide (0 ≤ (0 : Int) + 64 ∧ ((0 : Int) + 64).toNat + 8 ≤
                  (env2.setReg 4 (.slotData 0 0)).getMinLen 0) = false :=
                decide_eq_false (by omega)
              rw [hF1, hF2]
              rfl
            rw [hFail] at hSt2
            cases hSt2
          | unknown =>
            rw [hk1] at hSt2
            simp only [transferBinImm, getReg_setReg_same, checkMemAccess, Bool.false_and, Bool.not_false] at hSt2
            cases hSt2
          | _ =>
            rw [hk1] at hReg1Le
            simp [PtrKind.le] at hReg1Le
    · rw [hUnk] at hSt0
      simp only [transferBinImm, getReg_setReg_same, checkMemAccess, Bool.false_and, Bool.not_false] at hSt0
      cases hSt0

/-! ### 3. Multi-Slot (`==` & `>=`) + Clock Sysvar + Guarded `sol_log_` + Cross-Slot Write -/

/-- Two-slot handler covering:
    - Slot 0: `dataLen == 165`, ABI stride to Slot 1, guarded `sol_log_(dataPtr, 32)`
    - `sol_get_clock_sysvar` into stack buffer (`r10 - 64`)
    - Slot 1: `dataLen >= 82`, cross-slot `u64` load/store + `u8` load at `[81..82)`. -/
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
          .constImm 25 32,
          .syscall none "sol_log_" #[20, 25],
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

/-- Negative syscall test: unguarded `sol_log_(dataPtr, 32)` without `dataLen >= 32` is rejected. -/
def unguardedLogProg : Program where
  entry := {
    name := "unguarded_log_handler"
    params := #[0]
    blocks := #[
      { id := 0
        stmts := #[
          .binImm .add64 1 0 8,
          .binImm .add64 2 1 88,
          .constImm 3 32,
          .syscall none "sol_log_" #[2, 3],
          .constImm 4 0
        ]
        term := .ret 4 }
    ]
  }
  rodata := ByteArray.empty

theorem unguardedLog_synth_none : synthDataLenBoundsCert unguardedLogProg = none := by
  decide

/-! ### 4. Nested Helper-Call Soundness Test (`IRReachWithCalls.enterCall`) -/

def readSlot0Helper : Func where
  name := "read_slot0_u64"
  labelPrefix := "helper_read_slot0"
  params := #[0]
  blocks := #[
    { id := 0
      stmts := #[.load .b8 1 0 64]
      term := .ret 1 }
  ]

def helperCallProg : Program where
  entry := {
    name := "helper_caller"
    params := #[0]
    blocks := #[
      { id := 0
        stmts := #[
          .binImm .add64 1 0 8,
          .load .b8 2 1 80
        ]
        term := .brCmpImm .ult 2 72 1 #[] 2 #[] },
      { id := 1
        stmts := #[.constImm 3 1]
        term := .ret 3 },
      { id := 2
        stmts := #[
          .binImm .add64 4 1 88,
          .call (some 5) "helper_read_slot0" #[4]
        ]
        term := .ret 5 }
    ]
  }
  helpers := #[readSlot0Helper]
  rodata := ByteArray.empty

def helperCallCert : DataLenBoundsCert where
  minSlots := 1
  entry := {
    rank := 1
    paramKinds := #[.inputPtr]
    paramMinLens := []
    paramPreCpi := true
    retKind := .unknown
    blocks := [
      (0, { regs := [(0, .inputPtr)], minLen := [], preCpi := true }),
      (1, { regs := [], minLen := [], preCpi := true }),
      (2, { regs := [(1, .slotBase 0)], minLen := [(0, 72)], preCpi := true })
    ]
  }
  helpers := [
    ("helper_read_slot0", {
      rank := 0
      paramKinds := #[.slotData 0 0]
      paramMinLens := [(0, 72)]
      paramPreCpi := true
      retKind := .unknown
      blocks := [
        (0, { regs := [(0, .slotData 0 0)], minLen := [(0, 72)], preCpi := true })
      ]
    })
  ]

theorem helperCall_cert_checks : checkDataLenBounds helperCallCert helperCallProg = true := by
  decide

/-- Concrete `IRReachWithCalls.enterCall` witness: enters `helper_read_slot0` and discharges
    `StmtAccessInBounds` for the helper-internal `.load .b8 1 0 64` via
    `checkDataLenBounds_sound_no_cpi`. -/
theorem helperCall_reaches_helper_load {x : Input}
    (hHdr : sampleLayout1.InitHeadersIntact x.initMem)
    (hIx : sampleLayout1.IxHeadersIntact x.initMem)
    (hPtr : x.ptr = ACC_MEM_LO)
    (hRo : x.rodataBase = 0x100000000)
    (hSp : x.initStackSp = 0x200001000) :
    ∃ cH : IRCursor,
      cH.func = readSlot0Helper ∧
      cH.stmts = [.load .b8 1 0 64] ∧
      IRReachWithCalls helperCallProg
        (initCursor helperCallProg x helperCallProg.entry.blocks[0]!) cH ∧
      StmtAccessInBounds (sampleLayout1.liveRegions cH.st.mem) cH.st (.load .b8 1 0 64) := by
  have hLen0 : loadBytes x.initMem (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 = 165 :=
    (hHdr sampleSlot0 (by simp [sampleLayout1])).1
  have hBaseAddr : x.ptr + signExt32 8 = sampleSlot0.basePtr := by
    rw [hPtr]
    rfl
  have hLenAddr : sampleSlot0.basePtr + signExt16 80 =
      sampleSlot0.basePtr + ABI.accDataLenOffset := rfl
  let c0 := initCursor helperCallProg x helperCallProg.entry.blocks[0]!
  have hS1 : IRStep helperCallProg c0 { c0 with
      stmts := [.load .b8 2 1 80],
      st := c0.st.setVReg 1 (c0.st.vregs 0 + signExt32 8) } :=
    .plain rfl rfl rfl
  let c1 : IRCursor := { c0 with
    stmts := [.load .b8 2 1 80],
    st := c0.st.setVReg 1 (c0.st.vregs 0 + signExt32 8) }
  have hS2 : IRStep helperCallProg c1 { c1 with stmts := [], st := c1.st.setVReg 2 165 } := by
    have hV1 : c1.st.vregs 1 = sampleSlot0.basePtr := by
      change x.ptr + signExt32 8 = sampleSlot0.basePtr
      exact hBaseAddr
    have hMem1 : c1.st.mem = x.initMem := rfl
    have hEval : evalIRStmt (.load .b8 2 1 80) c1.st = some (c1.st.setVReg 2 165) := by
      simp only [evalIRStmt, hV1, hLenAddr, hMem1, hLen0]
    exact .plain rfl rfl hEval
  let c2 : IRCursor := { c1 with stmts := [], st := c1.st.setVReg 2 165 }
  have hJ : IRStep helperCallProg c2 { c2 with
      bid := 2, stmts := helperCallProg.entry.blocks[2]!.stmts.toList,
      st := bindBlockParams #[] #[] c2.st } := by
    have hTerm : evalIRTerm helperCallProg.entry.blocks[0]!.term c2.st = .jump 2 #[] := by
      simp [helperCallProg, evalIRTerm, c2, IRState.setVReg, CmpOp.evalU64]
      decide
    have hB0 : findBlock? c2.func.blocks.toList 0 = some helperCallProg.entry.blocks[0]! := by
      change findBlock? helperCallProg.entry.blocks.toList 0 = some helperCallProg.entry.blocks[0]!
      decide
    have hB2 : findBlock? c2.func.blocks.toList 2 = some helperCallProg.entry.blocks[2]! := by
      change findBlock? helperCallProg.entry.blocks.toList 2 = some helperCallProg.entry.blocks[2]!
      decide
    exact .jump rfl hB0 hTerm hB2 rfl
  let c3 : IRCursor := { c2 with
    bid := 2
    stmts := helperCallProg.entry.blocks[2]!.stmts.toList
    st := bindBlockParams #[] #[] c2.st }
  have hS3 : IRStep helperCallProg c3 { c3 with
      stmts := [.call (some 5) "helper_read_slot0" #[4]],
      st := c3.st.setVReg 4 (c3.st.vregs 1 + signExt32 88) } :=
    .plain rfl rfl rfl
  let c4 : IRCursor := { c3 with
    stmts := [.call (some 5) "helper_read_slot0" #[4]],
    st := c3.st.setVReg 4 (c3.st.vregs 1 + signExt32 88) }
  have hSeg : IRSegs helperCallProg c0 c4 :=
    .step hS1 (.step hS2 (.step hJ (.single hS3)))
  have hReachH : IRReachWithCalls helperCallProg c0
      { func := readSlot0Helper, bid := 0, stmts := readSlot0Helper.blocks[0]!.stmts.toList,
        st := initFuncIRState readSlot0Helper (#[4].toList.map c4.st.vregs) c4.st.mem
          (c4.st.stackPtr + 4096) c4.st.rodataBase c4.st.rodataBytes,
        env := c4.env } :=
    .enterCall (irReachWithCalls_of_irSegs hSeg) rfl rfl rfl rfl
  have hValid : ValidDataLenEntryState helperCallCert sampleLayout1 helperCallProg x :=
    { hMinSlots := by decide
      hHeaders := hHdr
      hIxHeaders := hIx
      hInputPtr := hPtr
      hRodata := hRo
      hStackLo := by
        rw [hSp]
        decide
      hStackHi := by
        rw [hSp]
        decide }
  have hSafe := (checkDataLenBounds_sound_no_cpi helperCall_cert_checks hValid (by decide)
    (by rfl) hReachH).2 (.load .b8 1 0 64) [] rfl
  exact ⟨_, rfl, rfl, hReachH, hSafe⟩

/-! ### Account 0 through folded input-pointer offsets (`[input + 8 + d]`) -/

/-- `data_len >= 8` guard at `[input + 88]`, then a read of `data[off - 96..]` at `[input + off]`. -/
def foldedProg (off : Int16) : Program where
  entry := {
    name := "folded_handler"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.load .b8 1 0 88], term := .brCmpImm .ult 1 8 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 2 1], term := .ret 2 },
      { id := 2, stmts := #[.load .b8 3 0 off], term := .ret 3 }
    ]
  }
  rodata := ByteArray.empty

/-- The guarded read of `data[0..8)` is certified. -/
theorem folded_guarded_certified : (synthDataLenBoundsCert (foldedProg 96)).isSome = true := by
  decide

/-- One byte past the guard (`data[1..9)`) is not. -/
theorem folded_past_guard_rejected : (synthDataLenBoundsCert (foldedProg 97)).isSome = false := by
  decide

/-! ### A callee that returns a tag and a word (lean-svm#173) -/

/-- The callee reads `data[0..8)` of account 0 and returns it as the word; the entry guards `data_len >= 8`. -/
def twoWordProg (off : Int16) (entryLoad : List Stmt) : Program where
  entry := {
    name := "two_word_handler"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.load .b8 1 0 88], term := .brCmpImm .ult 1 8 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 2 1], term := .ret 2 },
      { id := 2, stmts := (.callTagWord 3 4 "fn_1_" #[0] :: entryLoad).toArray, term := .ret 3 }
    ]
  }
  helpers := #[{
    name := "two_word"
    labelPrefix := "fn_1_"
    isEntry := false
    params := #[0]
    blocks := #[{ id := 0, stmts := #[.load .b8 1 0 off, .constImm 2 0], term := .retTagWord 2 1 }]
  }]
  rodata := ByteArray.empty

/-- info: true -/
#guard_msgs in #eval (inferDataLenBoundsCert (twoWordProg 96 [])).isSome
/- The callee reads one byte past the guard. -/
/-- info: false -/
#guard_msgs in #eval (inferDataLenBoundsCert (twoWordProg 97 [])).isSome
/- Nothing is claimed about the word, so the entry may not read at it. -/
/-- info: false -/
#guard_msgs in #eval (inferDataLenBoundsCert (twoWordProg 96 [.binOp .add64 5 0 4, .load .b8 6 5 96])).isSome

/-! ### Stack buffers (lean-svm#265) -/

/-- Takes a 16-byte buffer and runs `body` with its address in `v1`. -/
def bufferProg (body : List Stmt) : Program where
  entry := {
    name := "buffer_handler"
    params := #[0]
    blocks := #[{ id := 0, stmts := (Stmt.alloc 1 16 :: body ++ [Stmt.constImm 9 0]).toArray, term := .ret 9 }]
  }
  rodata := ByteArray.empty

theorem buffer_certified :
    [bufferProg [.storeImm .b8 1 0 7, .load .b8 2 1 8], bufferProg [.binImm .add64 3 1 8, .store .b8 3 0 0],
      -- The buffer taken first keeps its room.
      bufferProg [.alloc 2 8, .storeImm .b8 1 8 7, .storeImm .b8 2 0 7]].all
      (fun p => (inferDataLenBoundsCert p).isSome) = true := by
  decide +kernel

/-- Past the end, before the start, into the next buffer, and `Clock` (40 bytes) into 16. -/
theorem buffer_past_end_rejected :
    [bufferProg [.load .b8 2 1 9], bufferProg [.storeImm .b8 1 (-8) 7],
      bufferProg [.binImm .add64 3 1 8, .store .b8 3 1 0], bufferProg [.alloc 2 8, .storeImm .b8 2 8 7],
      bufferProg [.syscall none "sol_get_clock_sysvar" #[1]]].all
      (fun p => (inferDataLenBoundsCert p).isNone) = true := by
  decide +kernel

/-- There is room for 126,968 bytes in all. -/
theorem buffer_room :
    (inferDataLenBoundsCert (bufferProg [.alloc 2 126952, .storeImm .b8 2 0 7])).isSome = true ∧
    (inferDataLenBoundsCert (bufferProg [.alloc 2 126960, .storeImm .b8 2 0 7])).isNone = true := by
  decide +kernel

/-- A CPI may change the count, so a buffer taken after it is not written through; an earlier one is. -/
theorem buffer_after_cpi :
    let call : Stmt := .syscall none "sol_invoke_signed_c" #[0, 0, 0, 0, 0]
    (inferDataLenBoundsCert (bufferProg [call, .storeImm .b8 1 0 7])).isSome = true ∧
    (inferDataLenBoundsCert (bufferProg [call, .alloc 2 8, .storeImm .b8 2 0 7])).isNone = true := by
  decide +kernel

/-- A loop that takes a buffer in every round. -/
def bufferLoopProg (body : List Stmt) : Program where
  entry := {
    name := "buffer_loop"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.load .b8 1 0 0], term := .jmp 1 #[1] },
      { id := 1, params := #[2], stmts := (Stmt.alloc 3 8 :: body).toArray, term := .brCmpImm .eq 2 0 2 #[] 3 #[] },
      { id := 2, stmts := #[.constImm 4 0], term := .ret 4 },
      { id := 3, stmts := #[.binImm .sub64 5 2 1], term := .jmp 1 #[5] }
    ]
  }
  rodata := ByteArray.empty

/-- No bound holds for the bytes a loop takes: its buffers may be taken, but not written through. -/
theorem buffer_loop :
    (inferDataLenBoundsCert (bufferLoopProg [])).isSome = true ∧
    (inferDataLenBoundsCert (bufferLoopProg [.storeImm .b8 3 0 7])).isNone = true := by
  decide +kernel

end LeanSVM.Compiler.DataLenBounds.Tests

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.DataLenBounds.Tests"
