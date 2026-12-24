/-
  LeanSVM.Compiler.DataLenBoundsTransfer
  Abstract arithmetic, comparison, dynamic branch-refinement, and single-statement soundness
  theorems for `checkDataLenBounds` (`aeyakovenko/lean-svm#136`).
-/
import LeanSVM.Compiler.DataLenBoundsIxStep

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

theorem signExt32_toNat {imm : Int32} (h : 0 ≤ imm.toInt) :
    (signExt32 imm).toNat = imm.toInt.toNat := by
  have hLt : imm.toInt < 2147483648 := Int32.toInt_lt imm
  have h0 := signExt32_add_toNat (a := 0) (imm := imm)
    (by
      simp only [UInt64.toNat_zero]
      omega)
    (by
      simp only [UInt64.toNat_zero]
      omega)
  simp only [UInt64.zero_add, UInt64.toNat_zero] at h0
  omega

theorem transferAtMost_sound {layout : DataLenLayout} {mem : UInt64 → UInt8} {op : BinOp}
    {n : Nat} {a : UInt64} {imm : Int32} (h : a.toNat ≤ n) :
    PtrKindHolds layout mem (evalBinImm op a imm) (transferAtMost op n imm) := by
  unfold transferAtMost
  split
  · trivial
  rename_i hImm
  have hImmLt : imm.toInt < 2147483648 := Int32.toInt_lt imm
  have hSExt := signExt32_toNat (imm := imm) (by omega)
  cases op with
  | add64 =>
    dsimp only [PtrKind.upTo]
    split
    · rename_i hc
      change (a + signExt32 imm).toNat ≤ n + imm.toInt.toNat
      rw [UInt64.toNat_add, hSExt, Nat.mod_eq_of_lt (by omega)]
      omega
    · trivial
  | lsh64 =>
    dsimp only
    split
    rotate_left
    · trivial
    rename_i h64
    dsimp only [PtrKind.upTo]
    split
    rotate_left
    · trivial
    rename_i hc
    change (a <<< (signExt32 imm &&& 63)).toNat ≤ n * 2 ^ imm.toInt.toNat
    have hMod : (signExt32 imm &&& 63).toNat % 64 = imm.toInt.toNat := by
      rw [UInt64.toNat_and, hSExt, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hLe : a.toNat * 2 ^ imm.toInt.toNat ≤ n * 2 ^ imm.toInt.toNat :=
      Nat.mul_le_mul_right _ h
    rw [UInt64.toNat_shiftLeft, hMod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    exact hLe
  | _ => trivial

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
      · split
        · rename_i hc
          have ⟨h1, h2, h3⟩ := of_decide_eq_true hc
          have h0 : 0 < layout.slots.length := Nat.lt_of_lt_of_le h3 hNum
          have hs := List.getElem?_eq_getElem h0
          have hNW := (layout.slots[0]).hNoWrap
          have hM : maxTrackedDataOff = 10485760 := rfl
          have hIn := layout.hInputNW
          have hb : (layout.slots[0]).basePtr.toNat = layout.inputBase.toNat + 8 := by
            rw [layout.hSlot0 _ hs, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hAdd := signExt32_add_toNat (a := layout.inputBase) (imm := imm) (by omega) (by omega)
          refine ⟨_, hs, by omega, by omega, ?_⟩
          change ((a + signExt32 imm).toNat : Int) =
            ((layout.slots[0]).basePtr.toNat : Int) + 88 + (imm.toInt - 96)
          rw [show a = layout.inputBase from hLhs]
          omega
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
        have hIxGe := layout.hIxGe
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
  | atMost n => exact transferAtMost_sound hLhs
  | slotStride _ | stackPtr | rodataPtr | cmpLen _ _ _ | unknown | ixLen | numAccs | progId
  | slotDataTo _ _ | ixRoom _ => trivial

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
      exact ⟨s, hs, by rw [hy, hc.2, hInit.1]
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
      have hIxGe := layout.hIxGe
      have hAdd := u64_add_toNat_small (a := x) (c := c) (by omega)
      refine ⟨h1, h2, ?_⟩
      change ((x + c).toNat : Int) = (layout.ixBase.toNat : Int) + (off + (c.toNat : Int))
      omega
    · trivial
  | slotStrideUnaligned _ | slotStride _ | stackPtr | rodataPtr | constVal _
  | cmpLen _ _ _ | unknown | ixLen | numAccs | progId | atMost _ | slotDataTo _ _
  | ixRoom _ => trivial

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

private theorem transferAddRange_sound {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {slot : Nat} {off : Int} {n : Nat} {x y : UInt64}
    (hx : PtrKindHolds layout mem x (.slotData slot off)) (hy : y.toNat ≤ n) :
    PtrKindHolds layout mem (evalBinOp .add64 x y) (transferAddRange slot off n) := by
  unfold transferAddRange
  split
  rotate_left
  · trivial
  rename_i hc
  rcases hx with ⟨s, hs, _, _, hv⟩
  have hNW := s.hNoWrap
  have hM : maxTrackedDataOff = 10485760 := rfl
  have hM' : maxTrackedDataOff.toNat = 10485760 := rfl
  refine ⟨s, off.toNat + y.toNat, hs, by omega, by omega, ?_⟩
  change (x + y).toNat = _
  rw [u64_add_toNat_small (by omega)]
  omega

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
    | add64 => exact transferAddRange_sound hLhs hRhs
    | _ => trivial
  · cases op with
    | add64 =>
      rw [add64_comm]
      exact transferAddRange_sound hRhs hLhs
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
    · refine ⟨hEnv.hLive, hEnv.hPreCpi, hEnv.hRegs, fun slot' s' hs' => ?_,
        hEnv.hIxPre, hEnv.hIxMin, hEnv.hNum, hEnv.hWalk⟩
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

private theorem store_folded_pos {env : DataLenEnv} {numSlots n w : Nat} {k : PtrKind}
    {disp : Int} (hNum : numSlots ≤ n) (hMa : checkMemAccess env true k disp w = true)
    (h : foldedBaseOk numSlots k disp w = true) (hk : k = .inputPtr) : 0 < n := by
  subst hk
  simp only [foldedBaseOk, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨h0, _⟩ | h
  · subst h0
    simp only [checkMemAccess, checkSlotBaseAccess, Bool.not_true, Bool.false_and, Bool.false_or,
      ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hMa
    rcases hMa.2 with ⟨_, _⟩ | ⟨_, _⟩
    all_goals omega
  · exact Nat.lt_of_lt_of_le h hNum

/-! ### 2. Single Plain-Statement Soundness -/

/-- Single plain statement soundness: preserves `DataLenEnvHolds` and enforces `StmtAccessInBounds`
    against the dynamic live account regions `layout.liveRegions st.mem`. -/
theorem step_preserves_env_core {layout : DataLenLayout} {numSlots curRank : Nat}
    {helpers : List Func} {helperCerts : List (String × FuncDataLenCert)}
    {env env1 : DataLenEnv} {s : Stmt} {st st1 : IRState}
    (hNum : numSlots ≤ layout.slots.length)
    (hEnv : DataLenEnvHolds layout env st)
    (hRo : st.rodataBase = layout.rodataBase)
    (hStkLo : 65536 ≤ st.stackPtr.toNat)
    (hStkHi : st.stackPtr.toNat + 66560 ≤ ACC_MEM_LO.toNat)
    (hChk : checkAndStepStmtCore numSlots curRank helpers helperCerts env s = some env1)
    (hEval : evalIRStmt s st = some st1) :
    StmtAccessInBounds (layout.liveRegions st.mem) st s ∧
    DataLenEnvHolds layout env1 st1 ∧
    st1.stackPtr = st.stackPtr ∧
    st1.rodataBase = st.rodataBase ∧
    layout.HeadersAgree st.mem st1.mem := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  cases s with
  | constImm d val =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    exact ⟨trivial, dataLenEnv_setReg_sound hEnv rfl, rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
  | constRodata d off =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    have hRoLo := layout.hRodataLo
    have hOffLt : off.toNat < 2 ^ 32 := off.toNat_lt
    refine ⟨trivial, dataLenEnv_setReg_sound hEnv ?_, rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
    show (st.rodataBase + off.toUInt64).toNat + maxTrackedRodataOff.toNat + 1024 ≤ ACC_MEM_LO.toNat
    rw [hRo, UInt64.toNat_add, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
    omega
  | mov d src =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    exact ⟨trivial, dataLenEnv_setReg_sound hEnv (hEnv.hRegs src), rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
  | binImm op d lhs imm =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt] at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · simp only [Option.some.injEq] at hEval
        subst hChk
        subst hEval
        refine ⟨trivial, dataLenEnv_setReg_sound hEnv ?_, rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
        cases hEnd : endKindImm env.numAccs op (env.getReg lhs) imm with
        | none => exact transferBinImm_sound hNum hEnv.hPreCpi (hEnv.hRegs lhs)
        | some k => exact endKindImm_sound hEnv hEnd
  | binOp op d lhs rhs =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt] at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · simp only [Option.some.injEq] at hEval
        subst hChk
        subst hEval
        refine ⟨trivial, dataLenEnv_setReg_sound hEnv ?_, rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
        cases hEnd : endKindOp env.numAccs op (env.getReg lhs) (env.getReg rhs) with
        | none => exact transferBinOp_sound hNum hEnv.hPreCpi (hEnv.hRegs lhs) (hEnv.hRegs rhs)
        | some k => exact endKindOp_sound hEnv hEnd
  | neg64 d src =>
    simp only [checkAndStepStmtCore] at hChk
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
        rw [hs]), rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
    | _ =>
      rw [hk] at hChk
      simp only [Option.some.injEq] at hChk
      subst hChk
      exact ⟨trivial, dataLenEnv_setReg_sound hEnv trivial, rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
  | cmp op d lhs rhs =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    refine ⟨trivial, dataLenEnv_setReg_sound hEnv ?_, rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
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
    simp only [checkAndStepStmtCore] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    split at hChk
    · cases hChk
    rename_i hOk
    cases hChk
    refine ⟨?_, dataLenEnv_setReg_sound hEnv ?_, rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
    · simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true] at hOk
      rcases hOk with ⟨hMa, _⟩ | hWalk
      · have ⟨_, hEnv', hMa', _⟩ := checkMemAccess_worst hEnv hMa
        exact checkMemAccess_sound hEnv' hMa'
      · exact walkReadOk_sound hEnv hWalk
    · cases sz with
      | b1 | b2 | b4 => trivial
      | b8 => exact loadKind_sound hNum hEnv
  | store sz base off val =>
    simp only [checkAndStepStmtCore] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    cases hMa : checkMemAccess env true ((env.getReg base).worst off.toInt) off.toInt
        (rodataStride sz) with
    | false => simp [hMa] at hChk
    | true =>
      simp only [hMa, Bool.true_and] at hChk
      split at hChk
      rotate_left
      · cases hChk
      rename_i hBaseOk
      cases hChk
      have ⟨_, hEnv', hMa', hSame⟩ := checkMemAccess_worst hEnv hMa
      have hHa := checkWrite_preserves_headers (val := st.vregs val) hEnv' hMa' fun hIn => by
        have hE := hSame hIn
        rw [hE] at hIn hMa'
        exact store_folded_pos hNum hMa' hBaseOk hIn
      exact ⟨checkMemAccess_sound hEnv' hMa',
        dataLenEnv_setMem_of_headersAgree hEnv hHa, rfl, rfl, hHa⟩
  | storeImm sz base off imm =>
    simp only [checkAndStepStmtCore] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    cases hMa : checkMemAccess env true ((env.getReg base).worst off.toInt) off.toInt
        (rodataStride sz) with
    | false => simp [hMa] at hChk
    | true =>
      simp only [hMa, Bool.true_and] at hChk
      split at hChk
      rotate_left
      · cases hChk
      rename_i hBaseOk
      cases hChk
      have ⟨_, hEnv', hMa', hSame⟩ := checkMemAccess_worst hEnv hMa
      have hHa := checkWrite_preserves_headers (val := signExt32 imm) hEnv' hMa' fun hIn => by
        have hE := hSame hIn
        rw [hE] at hIn hMa'
        exact store_folded_pos hNum hMa' hBaseOk hIn
      exact ⟨checkMemAccess_sound hEnv' hMa',
        dataLenEnv_setMem_of_headersAgree hEnv hHa, rfl, rfl, hHa⟩
  | loadStack sz d off =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hw8 := rodataStride_le_8 sz
    have hAddr := signExt16_add_toNat (a := st.stackPtr) (off := off) (by omega) (by omega)
    exact ⟨access_in_bounds_below_acc (by omega), dataLenEnv_setReg_sound hEnv trivial,
      rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
  | storeStack sz off val =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hw8 := rodataStride_le_8 sz
    have hAddr := signExt16_add_toNat (a := st.stackPtr) (off := off) (by omega) (by omega)
    have hHa : layout.HeadersAgree st.mem (storeBytes st.mem (st.stackPtr + signExt16 off) sz (st.vregs val)) :=
      slot_headers_agree_of_disj (by omega) (Or.inl (by
        have := layout.hInputGe
        omega)) (Or.inl (by
        have := layout.hInputGe
        have := layout.hIxGe
        omega)) fun s _ => by
        have hGe := s.hGeLo
        exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
    exact ⟨access_in_bounds_below_acc (by omega),
      dataLenEnv_setMem_of_headersAgree hEnv hHa, rfl, rfl, hHa⟩
  | storeStackImm sz off imm =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hw8 := rodataStride_le_8 sz
    have hAddr := signExt16_add_toNat (a := st.stackPtr) (off := off) (by omega) (by omega)
    have hHa : layout.HeadersAgree st.mem (storeBytes st.mem (st.stackPtr + signExt16 off) sz (signExt32 imm)) :=
      slot_headers_agree_of_disj (by omega) (Or.inl (by
        have := layout.hInputGe
        omega)) (Or.inl (by
        have := layout.hInputGe
        have := layout.hIxGe
        omega)) fun s _ => by
        have hGe := s.hGeLo
        exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
    exact ⟨access_in_bounds_below_acc (by omega),
      dataLenEnv_setMem_of_headersAgree hEnv hHa, rfl, rfl, hHa⟩
  | stackAddr d off =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hAddr := signExt16_add_toNat (a := st.stackPtr) (off := off) (by omega) (by omega)
    exact ⟨trivial, dataLenEnv_setReg_sound hEnv (by
      show 32768 ≤ (st.stackPtr + signExt16 off).toNat ∧
        (st.stackPtr + signExt16 off).toNat + 33792 ≤ ACC_MEM_LO.toNat
      omega), rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
  | rodataLoad _ d _ _ _ =>
    simp only [checkAndStepStmtCore, Option.some.injEq] at hChk
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hChk
    subst hEval
    exact ⟨trivial, dataLenEnv_setReg_sound hEnv trivial, rfl, rfl, DataLenLayout.HeadersAgree.refl _ _⟩
  | syscall _ _ _ | call _ _ _ =>
    simp [evalIRStmt] at hEval

end LeanSVM.Compiler.DataLenBounds
