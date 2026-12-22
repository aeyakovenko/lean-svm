/-
  LeanSVM.Compiler.DataLenBoundsIxStep
  Soundness of the typed 8-byte header loads (`data_len`, account count, `ix_len`) and of the
  account walk's last step onto the instruction-data region (`aeyakovenko/lean-svm#136`).
-/
import LeanSVM.Compiler.DataLenBoundsMem
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. Reaching the `ix_len` field -/

private theorem slot_of_dataLen_addr {st : IRState} {base : VReg} {off : Int16} {s : SlotLayout}
    (h : (st.vregs base).toNat + off.toInt = (s.basePtr.toNat : Int) + 80) :
    st.vregs base + signExt16 off = s.basePtr + ABI.accDataLenOffset := by
  have hNW := s.hNoWrap
  apply UInt64.toNat_inj.mp
  have h1 := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
  have h2 : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
    rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  omega

theorem endKindImm_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {op : BinOp} {lhs : VReg} {imm : Int32} {k : PtrKind}
    (hEnv : DataLenEnvHolds layout env st)
    (h : endKindImm env.numAccs op (env.getReg lhs) imm = some k) :
    PtrKindHolds layout st.mem (evalBinImm op (st.vregs lhs) imm) k := by
  unfold endKindImm at h
  split at h
  · rename_i hk hn
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨hop, himm⟩
      have hop' : op = .add64 := by
        cases op
        all_goals first | rfl | cases hop
      subst hop'
      subst himm
      have hb := hEnv.hRegs lhs
      rw [hk] at hb
      have hEmpty := layout.ixBase_of_empty (hEnv.hNum 0 hn)
      have hIxGe := layout.hIxGe
      have hInNW := layout.hInputNW
      refine ⟨by decide, by decide, ?_⟩
      have h16 := congrArg UInt64.toNat hEmpty
      rw [UInt64.toNat_add, show (16 : UInt64).toNat = 16 from rfl,
        Nat.mod_eq_of_lt (by omega)] at h16
      have hv : (st.vregs lhs).toNat = layout.inputBase.toNat := congrArg UInt64.toNat hb
      have h8 := signExt32_add_toNat (a := st.vregs lhs) (imm := 8)
        (by rw [show (8 : Int32).toInt = 8 by decide]
            omega)
        (by rw [show (8 : Int32).toInt = 8 by decide]
            omega)
      rw [show (8 : Int32).toInt = 8 by decide] at h8
      change ((st.vregs lhs + signExt32 8).toNat : Int) = (layout.ixBase.toNat : Int) + -8
      omega
    · cases h
  · cases h

private theorem stride_end {layout : DataLenLayout} {mem : UInt64 → UInt8} {x y : UInt64}
    {s : Nat} (hx : PtrKindHolds layout mem x (.slotBase s))
    (hy : PtrKindHolds layout mem y (.slotStride s))
    (hLast : s + 1 = layout.slots.length) :
    PtrKindHolds layout mem (x + y) (.ixData (-8)) := by
  rcases hx with ⟨sk, hsk, rfl⟩
  rcases hy with ⟨sk', hsk', rfl⟩
  have hEq : sk' = sk := Option.some.inj (hsk'.symm.trans hsk)
  subst hEq
  have hIx := layout.ixBase_of_last hsk hLast
  have hIxGe := layout.hIxGe
  refine ⟨by decide, by decide, ?_⟩
  have hSum : sk'.basePtr + ((UInt64.ofNat sk'.initDataLen + ABI.accStrideRoundAdd) &&&
      ABI.align8Mask) = layout.ixBase - 8 := by
    rw [hIx, UInt64.add_sub_cancel]
  rw [hSum, layout.ixBase_sub_toNat]
  omega

theorem endKindOp_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {op : BinOp} {lhs rhs : VReg} {k : PtrKind}
    (hEnv : DataLenEnvHolds layout env st)
    (h : endKindOp env.numAccs op (env.getReg lhs) (env.getReg rhs) = some k) :
    PtrKindHolds layout st.mem (evalBinOp op (st.vregs lhs) (st.vregs rhs)) k := by
  have hl := hEnv.hRegs lhs
  have hr := hEnv.hRegs rhs
  unfold endKindOp at h
  split at h
  · rename_i off hkl hkr
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨hop, rfl⟩
      have hop' : op = .add64 := by
        cases op
        all_goals first | rfl | cases hop
      subst hop'
      rw [hkl] at hl
      rw [hkr] at hr
      rcases hl with ⟨_, _, hVNat⟩
      change st.vregs rhs = UInt64.ofNat layout.ixLen at hr
      have hb : (st.vregs rhs).toNat = layout.ixLen := by
        rw [hr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt layout.hIxLen]
      have hNW := layout.hProgNW
      have hC : evalBinOp .add64 (st.vregs lhs) (st.vregs rhs) =
          st.vregs lhs + st.vregs rhs := by
        simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
      show (evalBinOp .add64 (st.vregs lhs) (st.vregs rhs)).toNat =
        layout.ixBase.toNat + layout.ixLen
      rw [hC, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · cases h
  · rename_i s s' n hkl hkr hn
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨hop, rfl⟩, hsn⟩
      have hop' : op = .add64 := by
        cases op
        all_goals first | rfl | cases hop
      subst hop'
      rw [hkl] at hl
      rw [hkr] at hr
      exact stride_end hl hr (hsn.trans (hEnv.hNum n hn).symm)
    · cases h
  · rename_i s' s n hkl hkr hn
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨hop, rfl⟩, hsn⟩
      have hop' : op = .add64 := by
        cases op
        all_goals first | rfl | cases hop
      subst hop'
      rw [hkl] at hl
      rw [hkr] at hr
      have hE := stride_end hr hl (hsn.trans (hEnv.hNum n hn).symm)
      have hC : evalBinOp .add64 (st.vregs lhs) (st.vregs rhs) =
          st.vregs rhs + st.vregs lhs := by
        simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, UInt64.add_comm]
      rwa [hC]
    · cases h
  · cases h

/-! ### 2. Typed 8-byte loads -/

theorem loadKind_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {numSlots : Nat} {base : VReg} {off : Int16}
    (hNum : numSlots ≤ layout.slots.length) (hEnv : DataLenEnvHolds layout env st) :
    PtrKindHolds layout st.mem (loadBytes st.mem (st.vregs base + signExt16 off) .b8)
      (loadKind numSlots env.preCpi (env.getReg base) off.toInt) := by
  have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
  have hoLe : off.toInt < 32768 := Int16.toInt_lt off
  have hb := hEnv.hRegs base
  cases hkb : env.getReg base with
  | slotBase slot =>
    rw [hkb] at hb
    rcases hb with ⟨s, hs, hEq⟩
    dsimp only [loadKind]
    split
    · rename_i h80
      have h80' : off.toInt = 80 := eq_of_beq h80
      have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hEq
      exact ⟨s, hs, by rw [slot_of_dataLen_addr (s := s) (by omega)]⟩
    · trivial
  | inputPtr =>
    rw [hkb] at hb
    have hVNat : (st.vregs base).toNat = layout.inputBase.toNat := congrArg UInt64.toNat hb
    have hInNW := layout.hInputNW
    dsimp only [loadKind]
    split
    · rename_i hm
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      rcases hm with ⟨hm88, hPos⟩
      have hLt : 0 < layout.slots.length := Nat.lt_of_lt_of_le hPos hNum
      have hs : layout.slots[0]? = some layout.slots[0] := List.getElem?_eq_getElem hLt
      have hbN : (layout.slots[0]).basePtr.toNat = layout.inputBase.toNat + 8 := by
        rw [layout.hSlot0 _ hs, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ⟨_, hs, by rw [slot_of_dataLen_addr (s := layout.slots[0]) (by omega)]⟩
    · split
      · rename_i h0
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        have hAddr : st.vregs base + signExt16 off = layout.inputBase := by
          apply UInt64.toNat_inj.mp
          have h1 := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
          omega
        show _ = UInt64.ofNat layout.slots.length
        rw [hAddr]
        exact (hEnv.hIxPre h0.2).1
      · trivial
  | slotData slot off0 =>
    rw [hkb] at hb
    rcases hb with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
    dsimp only [loadKind]
    split
    · rename_i hm8
      have hm8' : off0 + off.toInt = -8 := eq_of_beq hm8
      exact ⟨s, hs, by rw [slot_of_dataLen_addr (s := s) (by omega)]⟩
    · trivial
  | ixData off0 =>
    rw [hkb] at hb
    rcases hb with ⟨_, _, hVNat⟩
    dsimp only [loadKind]
    split
    · rename_i hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      have hIxGe := layout.hIxGe
      have hIxNW := layout.hIxNW
      have hAddr : st.vregs base + signExt16 off = layout.ixBase - 8 := by
        apply UInt64.toNat_inj.mp
        have h1 := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
        rw [layout.ixBase_sub_toNat]
        omega
      show _ = UInt64.ofNat layout.ixLen
      rw [hAddr]
      exact (hEnv.hIxPre hm.2).2
    · trivial
  | _ => trivial

end LeanSVM.Compiler.DataLenBounds

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.DataLenBounds"
