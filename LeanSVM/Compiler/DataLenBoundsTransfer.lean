/-
  LeanSVM.Compiler.DataLenBoundsTransfer
  Abstract arithmetic, comparison, dynamic branch-refinement, and single-statement soundness
  theorems for `checkDataLenBounds` (`aeyakovenko/lean-svm#136`).
-/
import LeanSVM.Compiler.DataLenBoundsMem

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. Arithmetic & Comparison Transfer Soundness -/

private theorem evalBinOp_eq_evalConst {op : BinOp} {a b v : UInt64}
    (h : op.evalConst a b = some v) : evalBinOp op a b = v := by
  cases op
  all_goals
    simp only [BinOp.evalConst, evalBinOp, evalAlu64, evalAlu32, BinOp.is32,
      BinOp.toAluOp, Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals first
    | (cases h
       rfl)
    | (split at h
       · cases h
       · cases h
         simp_all)

private theorem evalBinImm_eq_evalConst {op : BinOp} {a v : UInt64} {imm : Int32}
    (h : op.evalConst a (if op.is32 then zeroExt32 imm else signExt32 imm) = some v) :
    evalBinImm op a imm = v := by
  have h1 := evalBinOp_eq_evalConst h
  unfold evalBinImm
  unfold evalBinOp at h1
  cases h32 : op.is32
  · simpa [h32] using h1
  · simpa [h32] using h1

theorem transferBinImm_sound {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {numSlots : Nat} {preCpi : Bool} {op : BinOp} {lhs : PtrKind} {a : UInt64} {imm : Int32}
    (hNum : numSlots ≤ layout.slots.length)
    (hPre : preCpi = true → layout.InitHeadersIntact mem)
    (hLhs : PtrKindHolds layout mem a lhs) :
    PtrKindHolds layout mem (evalBinImm op a imm) (transferBinImm numSlots preCpi op lhs imm) := by
  cases lhs with
  | inputPtr =>
    cases op with
    | add64 =>
      dsimp only [transferBinImm]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have h0 : 0 < layout.slots.length := Nat.lt_of_lt_of_le hc.2 hNum
        refine ⟨layout.slots[0], List.getElem?_eq_getElem h0, ?_⟩
        rw [layout.hSlot0 _ (List.getElem?_eq_getElem h0), hLhs, hc.1]
        rfl
      · trivial
    | _ => trivial
  | slotBase slot =>
    cases op with
    | add64 =>
      dsimp only [transferBinImm]
      split
      · rename_i hc
        have ⟨h1, h2⟩ := of_decide_eq_true hc
        rcases hLhs with ⟨s, hs, rfl⟩
        have hNW := s.hNoWrap
        have hAdd := signExt32_add_toNat (a := s.basePtr) (imm := imm) (by omega) (by omega)
        refine ⟨s, hs, by omega, by omega, ?_⟩
        change ((s.basePtr + signExt32 imm).toNat : Int) = (s.basePtr.toNat : Int) + 88 + (imm.toInt - 88)
        omega
      · trivial
    | _ => trivial
  | slotData slot off =>
    cases op with
    | add64 =>
      dsimp only [transferBinImm]
      split
      · rename_i hc
        have ⟨h1, h2⟩ := of_decide_eq_true hc
        rcases hLhs with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
        have hNW := s.hNoWrap
        have hAdd := signExt32_add_toNat (a := a) (imm := imm) (by omega) (by omega)
        refine ⟨s, hs, h1, h2, ?_⟩
        change ((a + signExt32 imm).toNat : Int) = (s.basePtr.toNat : Int) + 88 + (off + imm.toInt)
        omega
      · trivial
    | sub64 =>
      dsimp only [transferBinImm]
      split
      · rename_i hc
        have ⟨h1, h2⟩ := of_decide_eq_true hc
        rcases hLhs with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
        have hNW := s.hNoWrap
        have hSub := signExt32_sub_toNat (a := a) (imm := imm) (by omega) (by omega)
        refine ⟨s, hs, h1, h2, ?_⟩
        change ((a - signExt32 imm).toNat : Int) = (s.basePtr.toNat : Int) + 88 + (off - imm.toInt)
        omega
      · trivial
    | _ => trivial
  | slotDataLen slot =>
    cases op with
    | add64 =>
      dsimp only [transferBinImm]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hLhs with ⟨s, hs, rfl⟩
        have hInit := hPre hc.1 s (List.mem_of_getElem? hs)
        exact ⟨s, hs, by simp [evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hc.2, hInit]⟩
      · trivial
    | _ => trivial
  | slotStrideUnaligned slot =>
    cases op with
    | and64 =>
      dsimp only [transferBinImm]
      split
      · rename_i hc
        have hEq : signExt32 imm = ABI.align8Mask := eq_of_beq hc
        rcases hLhs with ⟨s, hs, rfl⟩
        exact ⟨s, hs, by simp [evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, hEq]⟩
      · trivial
    | _ => trivial
  | ixData off =>
    cases op with
    | add64 =>
      dsimp only [transferBinImm]
      split
      · rename_i hc
        have ⟨h1, h2⟩ := of_decide_eq_true hc
        rcases hLhs with ⟨hLo, hHi, hVNat⟩
        have hIxNW := layout.hIxNW
        have hAdd := signExt32_add_toNat (a := a) (imm := imm) (by omega) (by omega)
        refine ⟨h1, h2, ?_⟩
        change ((a + signExt32 imm).toNat : Int) = (layout.ixBase.toNat : Int) + (off + imm.toInt)
        omega
      · trivial
    | _ => trivial
  | constVal c =>
    dsimp only [transferBinImm]
    cases hEv : op.evalConst c (if op.is32 then zeroExt32 imm else signExt32 imm) with
    | none => trivial
    | some v =>
      rw [hLhs]
      exact evalBinImm_eq_evalConst hEv
  | slotStride _ | stackPtr | rodataPtr | cmpLen _ _ _ | unknown => trivial

private theorem u64_add_toNat_small {a c : UInt64} (h : a.toNat + c.toNat < 2 ^ 64) :
    (a + c).toNat = a.toNat + c.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem add64_comm (a b : UInt64) : evalBinOp .add64 b a = evalBinOp .add64 a b := by
  simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, UInt64.add_comm]

private theorem and64_comm (a b : UInt64) : evalBinOp .and64 b a = evalBinOp .and64 a b := by
  simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, UInt64.and_comm]

private theorem transferAddPtrConst_sound {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {numSlots : Nat} {preCpi : Bool} {p : PtrKind} {x y c : UInt64}
    (hNum : numSlots ≤ layout.slots.length)
    (hPre : preCpi = true → layout.InitHeadersIntact mem)
    (hx : PtrKindHolds layout mem x p) (hy : y = c) :
    PtrKindHolds layout mem (evalBinOp .add64 x y) (transferAddPtrConst numSlots preCpi p c) := by
  cases p with
  | inputPtr =>
    dsimp only [transferAddPtrConst]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      have h0 : 0 < layout.slots.length := Nat.lt_of_lt_of_le hc.2 hNum
      refine ⟨layout.slots[0], List.getElem?_eq_getElem h0, ?_⟩
      rw [layout.hSlot0 _ (List.getElem?_eq_getElem h0), hx, hy, hc.1]
      rfl
    · trivial
  | slotBase slot =>
    dsimp only [transferAddPtrConst]
    split
    · rename_i hc
      have hLe := of_decide_eq_true hc
      rcases hx with ⟨s, hs, rfl⟩
      rw [hy]
      have hNW := s.hNoWrap
      have hM : maxTrackedDataOff.toNat = 10485760 := rfl
      have hAdd := u64_add_toNat_small (a := s.basePtr) (c := c) (by omega)
      refine ⟨s, hs, by omega, by omega, ?_⟩
      change ((s.basePtr + c).toNat : Int) = (s.basePtr.toNat : Int) + 88 + ((c.toNat : Int) - 88)
      omega
    · trivial
  | slotData slot off =>
    dsimp only [transferAddPtrConst]
    split
    · rename_i hc
      have ⟨h1, h2⟩ := of_decide_eq_true hc
      rcases hx with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
      rw [hy]
      have hNW := s.hNoWrap
      have hAdd := u64_add_toNat_small (a := x) (c := c) (by omega)
      refine ⟨s, hs, h1, h2, ?_⟩
      change ((x + c).toNat : Int) = (s.basePtr.toNat : Int) + 88 + (off + (c.toNat : Int))
      omega
    · trivial
  | slotDataLen slot =>
    dsimp only [transferAddPtrConst]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hx with ⟨s, hs, rfl⟩
      have hInit := hPre hc.1 s (List.mem_of_getElem? hs)
      exact ⟨s, hs, by rw [hy, hc.2, hInit]
                       rfl⟩
    · trivial
  | ixData off =>
    dsimp only [transferAddPtrConst]
    split
    · rename_i hc
      have ⟨h1, h2⟩ := of_decide_eq_true hc
      rcases hx with ⟨hLo, hHi, hVNat⟩
      rw [hy]
      have hIxNW := layout.hIxNW
      have hAdd := u64_add_toNat_small (a := x) (c := c) (by omega)
      refine ⟨h1, h2, ?_⟩
      change ((x + c).toNat : Int) = (layout.ixBase.toNat : Int) + (off + (c.toNat : Int))
      omega
    · trivial
  | slotStrideUnaligned _ | slotStride _ | stackPtr | rodataPtr | constVal _
  | cmpLen _ _ _ | unknown => trivial

private theorem binOp_andStride_sound {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {p : PtrKind} {x y c : UInt64}
    (hx : PtrKindHolds layout mem x p) (hy : y = c) :
    PtrKindHolds layout mem (evalBinOp .and64 x y) (transferAndPtrConst p c) := by
  cases p with
  | slotStrideUnaligned slot =>
    dsimp only [transferAndPtrConst]
    split
    · rename_i hc
      rcases hx with ⟨s, hs, rfl⟩
      exact ⟨s, hs, by rw [hy, eq_of_beq hc]
                       rfl⟩
    · trivial
  | _ => trivial

private theorem binOp_slotStep {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {numSlots : Nat} {x y : UInt64} {slot slot' : Nat}
    (hNum : numSlots ≤ layout.slots.length)
    (hx : PtrKindHolds layout mem x (.slotBase slot))
    (hy : PtrKindHolds layout mem y (.slotStride slot')) :
    PtrKindHolds layout mem (evalBinOp .add64 x y)
      (if slot == slot' && decide (slot + 1 < numSlots) then .slotBase (slot + 1) else .unknown) := by
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨rfl, hLt⟩
    rcases hx with ⟨sk, hsk, rfl⟩
    rcases hy with ⟨sk', hsk', rfl⟩
    have hEqS : sk' = sk := Option.some.inj (hsk'.symm.trans hsk)
    subst hEqS
    have hNext : slot + 1 < layout.slots.length := Nat.lt_of_lt_of_le hLt hNum
    refine ⟨layout.slots[slot + 1], List.getElem?_eq_getElem hNext, ?_⟩
    rw [layout.hSlotStep slot sk' layout.slots[slot + 1] hsk (List.getElem?_eq_getElem hNext)]
    rfl
  · trivial

theorem transferBinOp_sound {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {numSlots : Nat} {preCpi : Bool} {op : BinOp} {lhs rhs : PtrKind} {a b : UInt64}
    (hNum : numSlots ≤ layout.slots.length)
    (hPre : preCpi = true → layout.InitHeadersIntact mem)
    (hLhs : PtrKindHolds layout mem a lhs) (hRhs : PtrKindHolds layout mem b rhs) :
    PtrKindHolds layout mem (evalBinOp op a b) (transferBinOp numSlots preCpi op lhs rhs) := by
  unfold transferBinOp
  split
  · rename_i ca cb
    cases hEv : op.evalConst ca cb with
    | none => trivial
    | some v =>
      rw [hLhs, hRhs]
      exact evalBinOp_eq_evalConst hEv
  · cases op with
    | add64 => exact transferAddPtrConst_sound hNum hPre hLhs hRhs
    | and64 => exact binOp_andStride_sound hLhs hRhs
    | _ => trivial
  · cases op with
    | add64 =>
      rw [add64_comm]
      exact transferAddPtrConst_sound hNum hPre hRhs hLhs
    | and64 =>
      rw [and64_comm]
      exact binOp_andStride_sound hRhs hLhs
    | _ => trivial
  · cases op with
    | add64 => exact binOp_slotStep hNum hLhs hRhs
    | _ => trivial
  · cases op with
    | add64 =>
      rw [add64_comm]
      exact binOp_slotStep hNum hRhs hLhs
    | _ => trivial
  · trivial

theorem cmpOp_evalU64_invert (op : CmpOp) (a b : UInt64) :
    op.invert.evalU64 a b = !op.evalU64 a b := by
  cases op with
  | eq =>
    simp [CmpOp.invert, CmpOp.evalU64, bne]
  | ne =>
    simp only [CmpOp.invert, CmpOp.evalU64, bne]
    cases a == b
    all_goals rfl
  | ult | ule | ugt | uge =>
    simp only [CmpOp.invert, CmpOp.evalU64, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    grind
  | slt | sle | sgt | sge =>
    simp only [CmpOp.invert, CmpOp.evalU64, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
    grind

theorem cmpOp_evalU64_flip (op : CmpOp) (a b : UInt64) :
    op.flip.evalU64 b a = op.evalU64 a b := by
  cases op with
  | eq =>
    simp only [CmpOp.flip, CmpOp.evalU64]
    by_cases h : a = b
    · subst h
      simp
    · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
  | ne =>
    simp only [CmpOp.flip, CmpOp.evalU64, bne]
    by_cases h : a = b
    · subst h
      simp
    · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
  | ult | ule | ugt | uge | slt | sle | sgt | sge =>
    rfl

theorem refineCmpTrue_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {op : CmpOp} {slot : Nat} {s : SlotLayout} {bound : UInt64}
    (hEnv : DataLenEnvHolds layout env st)
    (hSlot : layout.slots[slot]? = some s)
    (hCmp : op.evalU64 (loadBytes st.mem (s.basePtr + ABI.accDataLenOffset) .b8) bound = true) :
    DataLenEnvHolds layout (refineCmpTrue op slot bound env) st := by
  have hRaise : ∀ k, k ≤ s.curDataLen st.mem → DataLenEnvHolds layout (env.raiseMinLen slot k) st := by
    intro k hk
    dsimp only [DataLenEnv.raiseMinLen]
    split
    · exact hEnv
    · refine ⟨hEnv.hLive, hEnv.hPreCpi, hEnv.hRegs, fun slot' s' hs' => ?_⟩
      by_cases hEq : slot' = slot
      · subst hEq
        have hss : s' = s := Option.some.inj (hs'.symm.trans hSlot)
        subst hss
        simp only [DataLenEnv.getMinLen, assocGet_set_same, Option.getD_some]
        exact Nat.max_le.mpr ⟨hEnv.hMinLen slot' s' hs', hk⟩
      · simp only [DataLenEnv.getMinLen, assocGet_set_ne _ _ _ _ hEq]
        exact hEnv.hMinLen slot' s' hs'
  cases op with
  | eq =>
    have hEq : loadBytes st.mem (s.basePtr + ABI.accDataLenOffset) .b8 = bound := eq_of_beq hCmp
    exact hRaise bound.toNat (Nat.le_of_eq (by unfold SlotLayout.curDataLen
                                               rw [hEq]))
  | uge =>
    simp only [CmpOp.evalU64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hCmp
    exact hRaise bound.toNat hCmp
  | ugt =>
    simp only [CmpOp.evalU64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hCmp
    exact hRaise (bound.toNat + 1) hCmp
  | ne =>
    dsimp only [refineCmpTrue]
    split
    · rename_i h0
      have hb0 : bound = 0 := eq_of_beq h0
      subst hb0
      simp only [CmpOp.evalU64, bne_iff_ne] at hCmp
      have hPos : 0 < s.curDataLen st.mem :=
        match hdl : s.curDataLen st.mem with
        | 0 => False.elim (hCmp (by
            apply UInt64.toNat_inj.mp
            exact hdl))
        | _ + 1 => Nat.zero_lt_succ _
      exact hRaise 1 hPos
    · exact hEnv
  | ult | ule | slt | sle | sgt | sge =>
    exact hEnv

/-! ### 2. Single Plain-Statement Soundness -/

/-- Single plain statement soundness: preserves `DataLenEnvHolds` and enforces `StmtAccessInBounds`
    against the dynamic live account regions `layout.liveRegions st.mem`. -/
theorem step_preserves_env {layout : DataLenLayout} {numSlots curRank : Nat}
    {helpers : List Func} {helperCerts : List (String × FuncDataLenCert)}
    {env env1 : DataLenEnv} {s : Stmt} {st st1 : IRState}
    (hNum : numSlots ≤ layout.slots.length)
    (hEnv : DataLenEnvHolds layout env st)
    (hRo : st.rodataBase = layout.rodataBase)
    (hStkLo : 65536 ≤ st.stackPtr.toNat)
    (hStkHi : st.stackPtr.toNat + 66560 ≤ ACC_MEM_LO.toNat)
    (hChk : checkAndStepStmt numSlots curRank helpers helperCerts env s = some env1)
    (hEval : evalIRStmt s st = some st1) :
    StmtAccessInBounds (layout.liveRegions st.mem) st s ∧
    DataLenEnvHolds layout env1 st1 ∧
    st1.stackPtr = st.stackPtr ∧
    st1.rodataBase = st.rodataBase ∧
    layout.HeadersAgree st.mem st1.mem := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  cases s with
  | constImm d val =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    exact ⟨trivial, dataLenEnv_setReg_sound hEnv rfl, rfl, rfl, fun _ _ => rfl⟩
  | constRodata d off =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    have hRoLo := layout.hRodataLo
    have hOffLt : off.toNat < 2 ^ 32 := off.toNat_lt
    refine ⟨trivial, dataLenEnv_setReg_sound hEnv ?_, rfl, rfl, fun _ _ => rfl⟩
    show (st.rodataBase + off.toUInt64).toNat + maxTrackedRodataOff.toNat + 1024 ≤ ACC_MEM_LO.toNat
    rw [hRo, UInt64.toNat_add, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
    omega
  | mov d src =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    exact ⟨trivial, dataLenEnv_setReg_sound hEnv (hEnv.hRegs src), rfl, rfl, fun _ _ => rfl⟩
  | binImm op d lhs imm =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt] at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · simp only [Option.some.injEq] at hEval
        subst hChk
        subst hEval
        exact ⟨trivial, dataLenEnv_setReg_sound hEnv
          (transferBinImm_sound hNum hEnv.hPreCpi (hEnv.hRegs lhs)), rfl, rfl, fun _ _ => rfl⟩
  | binOp op d lhs rhs =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt] at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · simp only [Option.some.injEq] at hEval
        subst hChk
        subst hEval
        exact ⟨trivial, dataLenEnv_setReg_sound hEnv
          (transferBinOp_sound hNum hEnv.hPreCpi (hEnv.hRegs lhs) (hEnv.hRegs rhs)),
          rfl, rfl, fun _ _ => rfl⟩
  | neg64 d src =>
    simp only [checkAndStepStmt] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    cases hk : env.getReg src with
    | constVal v =>
      rw [hk] at hChk
      simp only [Option.some.injEq] at hChk
      subst hChk
      have hs : st.vregs src = v := by
        have := hEnv.hRegs src
        rw [hk] at this
        exact this
      exact ⟨trivial, dataLenEnv_setReg_sound hEnv (by
        show 0 - st.vregs src = 0 - v
        rw [hs]), rfl, rfl, fun _ _ => rfl⟩
    | _ =>
      rw [hk] at hChk
      simp only [Option.some.injEq] at hChk
      subst hChk
      exact ⟨trivial, dataLenEnv_setReg_sound hEnv trivial, rfl, rfl, fun _ _ => rfl⟩
  | cmp op d lhs rhs =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    refine ⟨trivial, dataLenEnv_setReg_sound hEnv ?_, rfl, rfl, fun _ _ => rfl⟩
    have hl := hEnv.hRegs lhs
    have hr := hEnv.hRegs rhs
    cases hkl : env.getReg lhs with
    | slotDataLen slot =>
      cases hkr : env.getReg rhs with
      | constVal b =>
        rw [hkl] at hl
        rw [hkr] at hr
        rcases hl with ⟨s, hs, hEqL⟩
        exact ⟨s, hs, by rw [hEqL, hr]⟩
      | _ => trivial
    | constVal b =>
      cases hkr : env.getReg rhs with
      | slotDataLen slot =>
        rw [hkl] at hl
        rw [hkr] at hr
        rcases hr with ⟨s, hs, hEqR⟩
        exact ⟨s, hs, by rw [hl, hEqR, cmpOp_evalU64_flip]⟩
      | _ => trivial
    | _ => trivial
  | load sz d base off =>
    simp only [checkAndStepStmt] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    cases hMa : checkMemAccess env false (env.getReg base) off.toInt (rodataStride sz) with
    | false => simp [hMa] at hChk
    | true =>
      simp only [hMa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hChk
      subst hChk
      refine ⟨checkMemAccess_sound hEnv hMa, dataLenEnv_setReg_sound hEnv ?_, rfl, rfl,
        fun _ _ => rfl⟩
      cases sz with
      | b1 | b2 | b4 => trivial
      | b8 =>
        have hB8 : (MemSize.b8 == MemSize.b8) = true := rfl
        simp only [hB8, ↓reduceIte]
        have hb := hEnv.hRegs base
        cases hkb : env.getReg base with
        | slotBase slot =>
          rw [hkb] at hb
          rcases hb with ⟨s, hs, hEq⟩
          dsimp only
          split
          · rename_i h80
            have h80' : off.toInt = 80 := eq_of_beq h80
            have hNW := s.hNoWrap
            have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hEq
            have hAddr : st.vregs base + signExt16 off = s.basePtr + ABI.accDataLenOffset := by
              apply UInt64.toNat_inj.mp
              have h1 := signExt16_add_toNat (a := st.vregs base) (off := off)
                (by omega) (by omega)
              have h2 : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
                rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              omega
            exact ⟨s, hs, by rw [hAddr]⟩
          · trivial
        | inputPtr =>
          rw [hkb] at hb
          dsimp only
          split
          · rename_i hm
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
            rcases hm with ⟨hm88, hPos⟩
            have hLt : 0 < layout.slots.length := Nat.lt_of_lt_of_le hPos hNum
            have hs : layout.slots[0]? = some layout.slots[0] := List.getElem?_eq_getElem hLt
            have hb0 := layout.hSlot0 _ hs
            have hNW := (layout.slots[0]).hNoWrap
            have hInNW := layout.hInputNW
            have hVNat : (st.vregs base).toNat = layout.inputBase.toNat := congrArg UInt64.toNat hb
            have hbN : (layout.slots[0]).basePtr.toNat = layout.inputBase.toNat + 8 := by
              rw [hb0, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hAddr : st.vregs base + signExt16 off =
                (layout.slots[0]).basePtr + ABI.accDataLenOffset := by
              apply UInt64.toNat_inj.mp
              have h1 := signExt16_add_toNat (a := st.vregs base) (off := off)
                (by omega) (by omega)
              have h2 : ((layout.slots[0]).basePtr + ABI.accDataLenOffset).toNat =
                  (layout.slots[0]).basePtr.toNat + 80 := by
                rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              omega
            exact ⟨_, hs, by rw [hAddr]⟩
          · trivial
        | slotData slot off0 =>
          rw [hkb] at hb
          rcases hb with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
          dsimp only
          split
          · rename_i hm8
            have hm8' : off0 + off.toInt = -8 := eq_of_beq hm8
            have hNW := s.hNoWrap
            have hAddr : st.vregs base + signExt16 off = s.basePtr + ABI.accDataLenOffset := by
              apply UInt64.toNat_inj.mp
              have h1 := signExt16_add_toNat (a := st.vregs base) (off := off)
                (by omega) (by omega)
              have h2 : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
                rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              omega
            exact ⟨s, hs, by rw [hAddr]⟩
          · trivial
        | _ => trivial
  | store sz base off val =>
    simp only [checkAndStepStmt] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    cases hMa : checkMemAccess env true (env.getReg base) off.toInt (rodataStride sz) with
    | false => simp [hMa] at hChk
    | true =>
      simp only [hMa, ↓reduceIte, Option.some.injEq] at hChk
      subst hChk
      have hHa := checkWrite_preserves_headers (val := st.vregs val) hEnv hMa
      exact ⟨checkMemAccess_sound hEnv hMa,
        dataLenEnv_setMem_of_headersAgree hEnv hHa, rfl, rfl, hHa⟩
  | storeImm sz base off imm =>
    simp only [checkAndStepStmt] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    cases hMa : checkMemAccess env true (env.getReg base) off.toInt (rodataStride sz) with
    | false => simp [hMa] at hChk
    | true =>
      simp only [hMa, ↓reduceIte, Option.some.injEq] at hChk
      subst hChk
      have hHa := checkWrite_preserves_headers (val := signExt32 imm) hEnv hMa
      exact ⟨checkMemAccess_sound hEnv hMa,
        dataLenEnv_setMem_of_headersAgree hEnv hHa, rfl, rfl, hHa⟩
  | loadStack sz d off =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hw8 := rodataStride_le_8 sz
    have hAddr := signExt16_add_toNat (a := st.stackPtr) (off := off) (by omega) (by omega)
    exact ⟨access_in_bounds_below_acc (by omega), dataLenEnv_setReg_sound hEnv trivial,
      rfl, rfl, fun _ _ => rfl⟩
  | storeStack sz off val =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hw8 := rodataStride_le_8 sz
    have hAddr := signExt16_add_toNat (a := st.stackPtr) (off := off) (by omega) (by omega)
    have hHa : layout.HeadersAgree st.mem (storeBytes st.mem (st.stackPtr + signExt16 off) sz (st.vregs val)) :=
      slot_headers_agree_of_disj (by omega) fun s _ => by
        left
        have hGe := s.hGeLo
        omega
    exact ⟨access_in_bounds_below_acc (by omega),
      dataLenEnv_setMem_of_headersAgree hEnv hHa, rfl, rfl, hHa⟩
  | storeStackImm sz off imm =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hw8 := rodataStride_le_8 sz
    have hAddr := signExt16_add_toNat (a := st.stackPtr) (off := off) (by omega) (by omega)
    have hHa : layout.HeadersAgree st.mem (storeBytes st.mem (st.stackPtr + signExt16 off) sz (signExt32 imm)) :=
      slot_headers_agree_of_disj (by omega) fun s _ => by
        left
        have hGe := s.hGeLo
        omega
    exact ⟨access_in_bounds_below_acc (by omega),
      dataLenEnv_setMem_of_headersAgree hEnv hHa, rfl, rfl, hHa⟩
  | stackAddr d off =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hAddr := signExt16_add_toNat (a := st.stackPtr) (off := off) (by omega) (by omega)
    exact ⟨trivial, dataLenEnv_setReg_sound hEnv (by
      show 32768 ≤ (st.stackPtr + signExt16 off).toNat ∧
        (st.stackPtr + signExt16 off).toNat + 33792 ≤ ACC_MEM_LO.toNat
      omega), rfl, rfl, fun _ _ => rfl⟩
  | rodataLoad _ d _ _ _ =>
    simp only [checkAndStepStmt, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    exact ⟨trivial, dataLenEnv_setReg_sound hEnv trivial, rfl, rfl, fun _ _ => rfl⟩
  | syscall _ _ _ | call _ _ _ =>
    simp [evalIRStmt] at hEval

end LeanSVM.Compiler.DataLenBounds
