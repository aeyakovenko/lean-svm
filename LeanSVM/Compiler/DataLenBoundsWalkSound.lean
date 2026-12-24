/-
  LeanSVM.Compiler.DataLenBoundsWalkSound
  Soundness of the walk facts: the facts a statement gains, their refinement on the loop counter,
  their renaming across block jumps, and the pruned (infeasible) branch edges
  (`aeyakovenko/lean-svm#136`).
-/
import LeanSVM.Compiler.DataLenBoundsContractSound

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. Boundaries -/

/-- One stride past slot `k` is boundary `k + 1`. -/
theorem atBoundary_succ {layout : DataLenLayout} {k : Nat} {s : SlotLayout}
    (hk : layout.slots[k]? = some s) :
    AtBoundary layout (k + 1) (s.basePtr +
      ((UInt64.ofNat s.initDataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask)) := by
  have hLt : k < layout.slots.length := (List.getElem?_eq_some_iff.mp hk).1
  by_cases hNext : k + 1 < layout.slots.length
  · exact Or.inl ⟨layout.slots[k + 1], List.getElem?_eq_getElem hNext,
      (layout.hSlotStep k s _ hk (List.getElem?_eq_getElem hNext)).symm⟩
  · have hEq : k + 1 = layout.slots.length := by omega
    refine Or.inr ⟨hEq, ?_⟩
    rw [layout.ixBase_of_last hk hEq, UInt64.add_sub_cancel]

/-- A boundary below the account count is a slot header. -/
private theorem atBoundary_slot {layout : DataLenLayout} {i : Nat} {v : UInt64}
    (h : AtBoundary layout i v) (hi : i < layout.slots.length) :
    ∃ s, layout.slots[i]? = some s ∧ v = s.basePtr := by
  rcases h with h | ⟨h, _⟩
  · exact h
  · omega

/-! ### 2. Facts gained by a statement -/

private theorem addNew?_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {d : VReg} {v : UInt64} {o : Option WalkFact}
    (hEnv : DataLenEnvHolds layout env (st.setVReg d v))
    (h : ∀ f, o = some f → WalkHolds layout st.vregs v f) :
    DataLenEnvHolds layout (env.addWalk? d o) (st.setVReg d v) := by
  unfold DataLenEnv.addWalk?
  split
  · rename_i f
    exact addWalk_sound hEnv fun hf => by
      rw [IRState.setVReg_same]
      exact walkHolds_setVReg hf (h f rfl)
  · exact hEnv

/-- A sum or product fact holds when the bound on `r` rules out wrap. -/
private theorem timesFact_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {r : VReg} {c k : Nat} {f : WalkFact} {v : UInt64} (hEnv : DataLenEnvHolds layout env st)
    (h : timesFact env r c k = some f)
    (hv : c * (st.vregs r).toNat + k ≤ 10485760 → v.toNat = c * (st.vregs r).toNat + k) :
    WalkHolds layout st.vregs v f := by
  unfold timesFact at h
  split at h
  rotate_left
  · cases h
  rename_i n hk
  split at h
  rotate_left
  · cases h
  rename_i hLe
  cases h
  have hR := hEnv.hRegs r
  rw [hk] at hR
  change (st.vregs r).toNat ≤ n at hR
  exact hv (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left c hR) k) hLe)

/-- The pointer a loop offset gives is in the range its kind says. -/
private theorem indexedPtr_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {lhs rhs : VReg} {kind : PtrKind} (hEnv : DataLenEnvHolds layout env st)
    (h : indexedPtr env lhs rhs = some kind) :
    PtrKindHolds layout st.mem (st.vregs lhs + st.vregs rhs) kind := by
  unfold indexedPtr at h
  split at h
  rotate_right
  · cases h
  rotate_left
  · rename_i slot off c k r hk hr
    split at h
    rotate_left
    · cases h
    rename_i hc
    cases h
    have hL := hEnv.hRegs lhs
    rw [hk] at hL
    rcases hL with ⟨s, hs, _, _, hv⟩
    have hR : 0 < (st.vregs r).toNat ∧ (st.vregs rhs).toNat + c * (st.vregs r).toNat ≤ k :=
      walkGet_sound hEnv.hWalk hr
    have hMul : c ≤ c * (st.vregs r).toNat := Nat.le_mul_of_pos_right c hR.1
    have hNW := s.hNoWrap
    have hM : maxTrackedDataOff = 10485760 := rfl
    have hM' : maxTrackedDataOff.toNat = 10485760 := rfl
    obtain ⟨h0, h1, h2⟩ := hc
    have hAdd : (st.vregs lhs + st.vregs rhs).toNat =
        (st.vregs lhs).toNat + (st.vregs rhs).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact ⟨s, off.toNat + (st.vregs rhs).toNat, hs, by omega, by omega, by omega⟩
  rename_i off c k j hk hr
  split at h
  rotate_left
  · cases h
  rename_i s hj
  split at h
  rotate_left
  · cases h
  rename_i C K hs
  split at h
  rotate_left
  · cases h
  rename_i hc
  cases h
  have hL := hEnv.hRegs lhs
  rw [hk] at hL
  rcases hL with ⟨_, _, hL⟩
  have hR : (st.vregs rhs).toNat = c * (st.vregs j).toNat + k := walkGet_sound hEnv.hWalk hr
  have hJ : (st.vregs j).toNat < (st.vregs s).toNat := walkGet_sound hEnv.hWalk hj
  have hS : C * (st.vregs s).toNat + K ≤ layout.ixLen := walkGet_sound hEnv.hWalk hs
  have hMul : c * (st.vregs j).toNat + c ≤ C * (st.vregs s).toNat := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul hc.2.1 hJ
  have hNW := layout.hProgNW
  have hAdd : (st.vregs lhs + st.vregs rhs).toNat =
      (st.vregs lhs).toNat + (st.vregs rhs).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h0 := hc.1
  have h1 := hc.2.2
  exact ⟨by omega, by omega⟩

private theorem setVReg_self (st : IRState) (d : VReg) : st.setVReg d (st.vregs d) = st := by
  have h : (st.setVReg d (st.vregs d)).vregs = st.vregs := by
    funext r
    by_cases hr : r = d
    · subst hr
      exact IRState.setVReg_same _ _ _
    · exact IRState.setVReg_ne _ _ _ _ hr
  cases st
  simp only [IRState.setVReg] at h ⊢
  rw [h]

/-- Retyping a register with a kind its current value satisfies. -/
private theorem setReg_self_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {d : VReg} {k : PtrKind} (hEnv : DataLenEnvHolds layout env st)
    (hk : PtrKindHolds layout st.mem (st.vregs d) k) :
    DataLenEnvHolds layout (env.setReg d k) st := by
  have h := dataLenEnv_setReg_sound (d := d) hEnv hk
  rwa [setVReg_self] at h

/-- Recording a fact about the register just written, proved in the pre-state. -/
private theorem addNew_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {d : VReg} {v : UInt64} {f : WalkFact}
    (hEnv : DataLenEnvHolds layout env (st.setVReg d v))
    (h : f.ref ≠ some d → WalkHolds layout st.vregs v f) :
    DataLenEnvHolds layout (env.addWalk d f) (st.setVReg d v) :=
  addWalk_sound hEnv fun hf => by
    rw [IRState.setVReg_same]
    exact walkHolds_setVReg hf (h hf)

private theorem marker_value {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {numSlots : Nat} {base : VReg} {off : Int16} (hNum : numSlots ≤ layout.slots.length)
    (hEnv : DataLenEnvHolds layout env st) (hPre : env.preCpi = true)
    (h : isMarkerAddr numSlots env base off.toInt = true) :
    loadBytes st.mem (st.vregs base + signExt16 off) .b1 = 255 := by
  have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
  have hoLe : off.toInt < 32768 := Int16.toInt_lt off
  have hAt : ∀ s ∈ layout.slots, (st.vregs base).toNat + off.toInt = (s.basePtr.toNat : Int) →
      loadBytes st.mem (st.vregs base + signExt16 off) .b1 = 255 := by
    intro s hs hv
    have hNW := s.hNoWrap
    have hAddr : st.vregs base + signExt16 off = s.basePtr := by
      apply UInt64.toNat_inj.mp
      have h1 := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
      omega
    rw [hAddr]
    exact (hEnv.hPreCpi hPre s hs).2
  unfold isMarkerAddr at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h
    · rename_i r hw
      rcases walkGet_sound hEnv.hWalk hw with ⟨_, _, s, hs, hv⟩
      have h0 : off.toInt = 0 := eq_of_beq h
      have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hv
      exact hAt s (List.mem_of_getElem? hs) (by omega)
    · rename_i hw
      rcases walkGet_sound hEnv.hWalk hw with ⟨s, hs, hv⟩
      have h0 : off.toInt = 0 := eq_of_beq h
      have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hv
      exact hAt s hs (by omega)
    · cases h
  · have hb := hEnv.hRegs base
    split at h
    · rename_i slot hk
      rw [hk] at hb
      rcases hb with ⟨s, hs, hv⟩
      have h0 : off.toInt = 0 := eq_of_beq h
      have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hv
      exact hAt s (List.mem_of_getElem? hs) (by omega)
    · rename_i hk
      rw [hk] at hb
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hLt : 0 < layout.slots.length := Nat.lt_of_lt_of_le h.2 hNum
      have hs : layout.slots[0]? = some layout.slots[0] := List.getElem?_eq_getElem hLt
      have hInNW := layout.hInputNW
      have hbN : (layout.slots[0]).basePtr.toNat = layout.inputBase.toNat + 8 := by
        rw [layout.hSlot0 _ hs, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hVNat : (st.vregs base).toNat = layout.inputBase.toNat := congrArg UInt64.toNat hb
      exact hAt _ (List.mem_of_getElem? hs) (by omega)
    · cases h

private theorem walkLoad_sound {layout : DataLenLayout} {env env' : DataLenEnv} {st : IRState}
    {numSlots : Nat} {sz : MemSize} {d base : VReg} {off : Int16}
    (hNum : numSlots ≤ layout.slots.length) (hEnv : DataLenEnvHolds layout env st)
    (hEnv' : DataLenEnvHolds layout env'
      (st.setVReg d (loadBytes st.mem (st.vregs base + signExt16 off) sz))) :
    DataLenEnvHolds layout (walkPost numSlots env (.load sz d base off) env')
      (st.setVReg d (loadBytes st.mem (st.vregs base + signExt16 off) sz)) := by
  unfold walkPost
  cases sz with
  | b1 =>
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      refine setReg_self_sound hEnv' ?_
      rw [IRState.setVReg_same]
      exact marker_value hNum hEnv h.1 h.2
    · exact hEnv'
  | b8 =>
    dsimp only
    split
    · rename_i r hw
      split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases walkGet_sound hEnv.hWalk hw with ⟨h0, h1, s, hs, hv⟩
        refine addNew_sound hEnv' fun _ => ⟨h0, h1, s, hs, ?_⟩
        have hNW := s.hNoWrap
        have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hv
        have hAddr : st.vregs base + signExt16 off = s.basePtr + ABI.accDataLenOffset := by
          apply UInt64.toNat_inj.mp
          have h2 := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
          have h3 : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
            rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hAddr]
        exact (hEnv.hPreCpi h.1 s (List.mem_of_getElem? hs)).1
      · exact hEnv'
    · rename_i hw
      split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases walkGet_sound hEnv.hWalk hw with ⟨s, hs, hv⟩
        refine addNew_sound hEnv' fun _ => ⟨s, hs, hv, ?_⟩
        have hNW := s.hNoWrap
        have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hv
        have hAddr : st.vregs base + signExt16 off = s.basePtr + ABI.accDataLenOffset := by
          apply UInt64.toNat_inj.mp
          have h2 := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
          have h3 : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
            rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hAddr]
        exact (hEnv.hPreCpi h.1 s hs).1
      · exact hEnv'
    · exact hEnv'
  | b2 | b4 => exact hEnv'

private theorem walkBinImm_sound {layout : DataLenLayout} {env env' : DataLenEnv} {st : IRState}
    {numSlots : Nat} {op : BinOp} {d lhs : VReg} {imm : Int32}
    (hNum : numSlots ≤ layout.slots.length) (hEnv : DataLenEnvHolds layout env st)
    (hEnv' : DataLenEnvHolds layout env' (st.setVReg d (evalBinImm op (st.vregs lhs) imm))) :
    DataLenEnvHolds layout (walkPost numSlots env (.binImm op d lhs imm) env')
      (st.setVReg d (evalBinImm op (st.vregs lhs) imm)) := by
  unfold walkPost
  have hAdd : evalBinImm .add64 (st.vregs lhs) imm = st.vregs lhs + signExt32 imm := by
    simp [evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64]
  have hImm : 0 ≤ imm.toInt → (signExt32 imm).toNat = imm.toInt.toNat := signExt32_toNat
  cases op with
  | mul64 =>
    dsimp only
    split
    rotate_left
    · exact hEnv'
    rename_i h0
    refine addNew?_sound hEnv' fun f hf => timesFact_sound hEnv hf fun hLe => ?_
    have hMul : evalBinImm .mul64 (st.vregs lhs) imm = st.vregs lhs * signExt32 imm := by
      simp [evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64]
    rw [hMul, UInt64.toNat_mul, hImm h0, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega), Nat.add_zero]
  | add64 =>
    dsimp only
    split
    · rename_i r hw
      split
      · rename_i h
        rcases walkGet_sound hEnv.hWalk hw with ⟨h0, h1, s, hs, hv⟩
        refine addNew_sound hEnv' fun _ => ⟨h0, h1, s, hs, ?_⟩
        rw [hAdd, hv, eq_of_beq h]
      · exact hEnv'
    · rename_i r hw
      split
      · rename_i h
        rcases walkGet_sound hEnv.hWalk hw with ⟨s, hs, hr, hv⟩
        refine addNew_sound hEnv' fun _ => ⟨s, hs, hr, ?_⟩
        rw [hAdd, hv, eq_of_beq h]
      · exact hEnv'
    · rename_i c k r hw
      split
      rotate_left
      · exact hEnv'
      rename_i h0
      refine addNew?_sound hEnv' fun f hf => timesFact_sound hEnv hf fun hLe => ?_
      have hv : (st.vregs lhs).toNat = c * (st.vregs r).toNat + k :=
        walkGet_sound hEnv.hWalk hw
      rw [hAdd, UInt64.toNat_add, hImm h0, Nat.mod_eq_of_lt (by omega), hv, Nat.add_assoc]
    · rename_i c k r hw
      split
      rotate_left
      · exact hEnv'
      rename_i hc
      refine addNew_sound hEnv' fun _ => ?_
      have hv : 0 < (st.vregs r).toNat ∧ (st.vregs lhs).toNat + c * (st.vregs r).toNat ≤ k :=
        walkGet_sound hEnv.hWalk hw
      have hMul : c ≤ c * (st.vregs r).toNat := Nat.le_mul_of_pos_right c hv.1
      have h0 : 0 ≤ imm.toInt := by omega
      have hS : (signExt32 imm).toNat = c := by
        rw [hImm h0]
        omega
      refine ⟨hv.1, ?_⟩
      rw [hAdd, UInt64.toNat_add, hS, Nat.mod_eq_of_lt (by omega)]
      omega
    · split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        refine addNew_sound hEnv' fun _ => ?_
        have hl := hEnv.hRegs lhs
        rw [h.1] at hl
        change st.vregs lhs = UInt64.ofNat layout.slots.length at hl
        have hn : (st.vregs lhs).toNat = layout.slots.length := by
          rw [hl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt layout.hNumLt]
        have hLe : (0 - signExt32 imm).toNat ≤ layout.slots.length := Nat.le_trans h.2.2 hNum
        have hSub : evalBinImm .add64 (st.vregs lhs) imm =
            st.vregs lhs - (0 - signExt32 imm) := by
          rw [hAdd, UInt64.zero_sub, UInt64.sub_eq_add_neg, UInt64.neg_neg]
        show (evalBinImm .add64 (st.vregs lhs) imm).toNat + (0 - signExt32 imm).toNat =
          layout.slots.length
        rw [hSub, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
        omega
      · split
        · rename_i h1
          simp only [Bool.and_eq_true] at h1
          have hImm : imm = -1 := eq_of_beq h1.1
          refine addNew_sound hEnv' fun _ => ?_
          show evalBinImm .add64 (st.vregs lhs) imm = st.vregs lhs - 1
          rw [hAdd, hImm, show signExt32 (-1) = -1 by decide, UInt64.sub_eq_add_neg]
        · exact hEnv'
  | and64 =>
    dsimp only
    split
    · rename_i r hw
      split
      · rename_i h
        rcases walkGet_sound hEnv.hWalk hw with ⟨h0, h1, s, hs, hv⟩
        refine addNew_sound hEnv' fun _ => ⟨h0, h1, s, hs, ?_⟩
        simp [evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, eq_of_beq h, hv]
      · exact hEnv'
    · rename_i r hw
      split
      · rename_i h
        rcases walkGet_sound hEnv.hWalk hw with ⟨s, hs, hr, hv⟩
        refine addNew_sound hEnv' fun _ => ⟨s, hs, hr, ?_⟩
        simp [evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu64, eq_of_beq h, hv]
      · exact hEnv'
    · exact hEnv'
  | _ => exact hEnv'

private theorem walkBinOp_sound {layout : DataLenLayout} {env env' : DataLenEnv} {st : IRState}
    {numSlots : Nat} {op : BinOp} {d lhs rhs : VReg} (hEnv : DataLenEnvHolds layout env st)
    (hEnv' : DataLenEnvHolds layout env'
      (st.setVReg d (evalBinOp op (st.vregs lhs) (st.vregs rhs)))) :
    DataLenEnvHolds layout (walkPost numSlots env (.binOp op d lhs rhs) env')
      (st.setVReg d (evalBinOp op (st.vregs lhs) (st.vregs rhs))) := by
  unfold walkPost
  cases op with
  | add64 =>
    have hAdd : evalBinOp .add64 (st.vregs lhs) (st.vregs rhs) = st.vregs lhs + st.vregs rhs := by
      simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
    have hFirst : ∀ (k1 k2 : PtrKind), env.getReg lhs = k1 → env.getReg rhs = k2 →
        DataLenEnvHolds layout (match k1, k2 with
          | .slotBase k, .slotStride k' =>
            if k == k' then env'.addWalk d (.first (k + 1)) else env'
          | _, _ => env')
          (st.setVReg d (evalBinOp .add64 (st.vregs lhs) (st.vregs rhs))) := by
      intro k1 k2 h1 h2
      split
      · rename_i k k'
        split
        · rename_i hkk
          refine addNew_sound hEnv' fun _ => ?_
          have hl := hEnv.hRegs lhs
          have hr := hEnv.hRegs rhs
          rw [h1] at hl
          rw [h2, ← eq_of_beq hkk] at hr
          rcases hl with ⟨s, hs, hl⟩
          rcases hr with ⟨s', hs', hr⟩
          have hEq : s' = s := Option.some.inj (hs'.symm.trans hs)
          show AtBoundary layout (k + 1) (evalBinOp .add64 (st.vregs lhs) (st.vregs rhs))
          rw [hAdd, hl, hr, hEq]
          exact atBoundary_succ hs
        · exact hEnv'
      · exact hEnv'
    have hAfter : walkGet env.walk rhs = some (.strideOf lhs) →
        DataLenEnvHolds layout (env'.addWalk d (.after lhs))
          (st.setVReg d (evalBinOp .add64 (st.vregs lhs) (st.vregs rhs))) := by
      intro hw
      rcases walkGet_sound hEnv.hWalk hw with ⟨s, hMem, hl, hr⟩
      rcases List.getElem?_of_mem hMem with ⟨i, hs⟩
      refine addNew_sound hEnv' fun _ => ⟨i, s, hs, hl, ?_⟩
      rw [hAdd, hl, hr]
      exact atBoundary_succ hs
    dsimp only
    cases hRoom : indexedPtr env lhs rhs with
    | some kind =>
      refine setReg_self_sound hEnv' ?_
      rw [IRState.setVReg_same, hAdd]
      exact indexedPtr_sound hEnv hRoom
    | none => ?_
    dsimp only
    split
    · rename_i r r' hwl hwr
      split
      · rename_i h
        have hrr : r = r' := eq_of_beq h
        subst hrr
        rcases walkGet_sound hEnv.hWalk hwl with ⟨h0, h1, s, hs, hl⟩
        rcases walkGet_sound hEnv.hWalk hwr with ⟨_, _, s', hs', hr⟩
        have hEq : s' = s := Option.some.inj (hs'.symm.trans hs)
        refine addNew_sound hEnv' fun _ => ⟨h0, h1, ?_⟩
        rw [hAdd, hl, hr, hEq]
        exact atBoundary_succ hs
      · exact hEnv'
    · split
      · rename_i h
        exact hAfter (eq_of_beq h)
      · exact hFirst _ _ rfl rfl
  | _ => exact hEnv'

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
  unfold checkAndStepStmt at hChk
  cases hCore : checkAndStepStmtCore numSlots curRank helpers helperCerts env s with
  | none =>
    rw [hCore] at hChk
    cases hChk
  | some env' =>
    rw [hCore] at hChk
    cases hChk
    have ⟨hAcc, hEnv', hSp, hRoX, hHa⟩ :=
      step_preserves_env_core hNum hEnv hRo hStkLo hStkHi hCore hEval
    refine ⟨hAcc, ?_, hSp, hRoX, hHa⟩
    cases s with
    | load sz d base off =>
      simp only [evalIRStmt, Option.some.injEq] at hEval
      subst hEval
      exact walkLoad_sound hNum hEnv hEnv'
    | binImm op d lhs imm =>
      simp only [evalIRStmt] at hEval
      split at hEval
      · cases hEval
      · split at hEval
        · cases hEval
        · cases hEval
          exact walkBinImm_sound hNum hEnv hEnv'
    | binOp op d lhs rhs =>
      simp only [evalIRStmt] at hEval
      split at hEval
      · cases hEval
      · split at hEval
        · cases hEval
        · cases hEval
          exact walkBinOp_sound hEnv hEnv'
    | _ => exact hEnv'

/-! ### 3. Branches on the loop counter -/

private theorem walkExit_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {x : VReg} (hEnv : DataLenEnvHolds layout env st) (hx : st.vregs x = 0) :
    DataLenEnvHolds layout (walkExit x env) st := by
  unfold walkExit
  have h : ∀ (w : List (VReg × WalkFact)) (acc : DataLenEnv),
      (∀ p ∈ w, WalkHolds layout st.vregs (st.vregs p.1) p.2) →
      DataLenEnvHolds layout acc st →
      DataLenEnvHolds layout (w.foldl (fun acc p =>
        if p.2 == .cur x then acc.setReg p.1 (.ixData (-8)) else acc) acc) st := by
    intro w
    induction w with
    | nil => exact fun _ _ h => h
    | cons p rest ih =>
      intro acc hw hAcc
      refine ih _ (fun q hq => hw q (List.mem_cons_of_mem _ hq)) ?_
      dsimp only
      split
      · rename_i hc
        have hp := hw p List.mem_cons_self
        rw [eq_of_beq hc] at hp
        rcases hp with ⟨_, hB⟩
        rw [hx, show (0 : UInt64).toNat = 0 from rfl, Nat.sub_zero] at hB
        refine setReg_self_sound hAcc ⟨by decide, by decide, ?_⟩
        rcases hB with ⟨s, hs, _⟩ | ⟨_, hv⟩
        · exact absurd (List.getElem?_eq_some_iff.mp hs).1 (Nat.lt_irrefl _)
        · have hIxGe := layout.hIxGe
          rw [hv, layout.ixBase_sub_toNat]
          omega
      · exact hAcc
  exact h env.walk env hEnv.hWalk hEnv

private theorem walkEnter_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {x : VReg} (hEnv : DataLenEnvHolds layout env st) (hx : st.vregs x ≠ 0) :
    DataLenEnvHolds layout (walkEnter x env) st := by
  unfold walkEnter
  have hPos : 0 < (st.vregs x).toNat :=
    Nat.pos_of_ne_zero fun h => hx (UInt64.toNat_inj.mp h)
  have h : ∀ (w : List (VReg × WalkFact)) (acc : DataLenEnv),
      (∀ p ∈ w, WalkHolds layout st.vregs (st.vregs p.1) p.2) →
      DataLenEnvHolds layout acc st →
      DataLenEnvHolds layout (w.foldl (fun acc p =>
        if p.2 == .cur x then acc.addWalk p.1 (.slot x) else acc) acc) st := by
    intro w
    induction w with
    | nil => exact fun _ _ h => h
    | cons p rest ih =>
      intro acc hw hAcc
      refine ih _ (fun q hq => hw q (List.mem_cons_of_mem _ hq)) ?_
      dsimp only
      split
      · rename_i hc
        have hp := hw p List.mem_cons_self
        rw [eq_of_beq hc] at hp
        rcases hp with ⟨hLe, hB⟩
        exact addWalk_sound hAcc fun _ => ⟨hPos, hLe, atBoundary_slot hB (by omega)⟩
      · exact hAcc
  exact h env.walk env hEnv.hWalk hEnv

private theorem countEnter_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {x : VReg} (hEnv : DataLenEnvHolds layout env st) (hx : st.vregs x ≠ 0)
    (hFacts : ∀ p ∈ env.walk, WalkHolds layout st.vregs (st.vregs p.1) p.2) :
    DataLenEnvHolds layout (countEnter x env) st := by
  unfold countEnter
  have hPos : 0 < (st.vregs x).toNat :=
    Nat.pos_of_ne_zero fun h => hx (UInt64.toNat_inj.mp h)
  have h : ∀ (w : List (VReg × WalkFact)) (acc : DataLenEnv),
      (∀ p ∈ w, WalkHolds layout st.vregs (st.vregs p.1) p.2) →
      DataLenEnvHolds layout acc st →
      DataLenEnvHolds layout (w.foldl (fun acc p =>
        match p.2 with
        | .sumLe c k r => if r == x then acc.addWalk p.1 (.sumPos c k x) else acc
        | _ => acc) acc) st := by
    intro w
    induction w with
    | nil => exact fun _ _ h => h
    | cons p rest ih =>
      intro acc hw hAcc
      refine ih _ (fun q hq => hw q (List.mem_cons_of_mem _ hq)) ?_
      dsimp only
      split
      · rename_i c k r hp
        split
        · rename_i hr
          have hF := hw p List.mem_cons_self
          rw [hp, eq_of_beq hr] at hF
          exact addWalk_sound hAcc fun _ => ⟨hPos, hF⟩
        · exact hAcc
      · exact hAcc
  exact h _ _ hFacts hEnv

theorem walkRefine_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {op : CmpOp} {lhs : VReg} {imm : Int32} (hEnv : DataLenEnvHolds layout env st)
    (hCmp : op.evalU64 (st.vregs lhs) (signExt32 imm) = true) :
    DataLenEnvHolds layout (walkRefine op lhs imm env) st := by
  unfold walkRefine
  split
  · rename_i h0
    have h0' : imm = 0 := eq_of_beq h0
    subst h0'
    rw [show signExt32 0 = 0 by decide] at hCmp
    cases op with
    | eq => exact walkExit_sound hEnv (eq_of_beq hCmp)
    | ne =>
      have hx : st.vregs lhs ≠ 0 := by simpa [CmpOp.evalU64] using hCmp
      have h := walkEnter_sound hEnv hx
      exact countEnter_sound h hx h.hWalk
    | _ => exact hEnv
  · exact hEnv

/-- A pruned edge is never taken: the taken side of a branch is always marked feasible. -/
theorem termFeasible_of_eval {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {op : CmpOp} {lhs : VReg} {imm : Int32} {tBlk eBlk : BlockId} {tArgs eArgs : Array VReg}
    (hEnv : DataLenEnvHolds layout env st) :
    (op.evalU64 (st.vregs lhs) (signExt32 imm) = true →
      (termFeasible (.brCmpImm op lhs imm tBlk tArgs eBlk eArgs) env).1 = true) ∧
    (op.evalU64 (st.vregs lhs) (signExt32 imm) = false →
      (termFeasible (.brCmpImm op lhs imm tBlk tArgs eBlk eArgs) env).2 = true) := by
  unfold termFeasible
  dsimp only
  cases hk : env.getReg lhs with
  | constVal v =>
    have hl := hEnv.hRegs lhs
    rw [hk] at hl
    change st.vregs lhs = v at hl
    rw [hl]
    refine ⟨fun h => h, fun h => ?_⟩
    show (!op.evalU64 v (signExt32 imm)) = true
    rw [h]
    rfl
  | _ => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ### 4. Block-parameter binding -/

private theorem walkHolds_withRef {layout : DataLenLayout} {vr vr' : VReg → UInt64} {x : UInt64}
    {f : WalkFact} {r s : VReg} (hr : f.ref = some r) (hs : vr' s = vr r)
    (h : WalkHolds layout vr x f) : WalkHolds layout vr' x (f.withRef s) := by
  cases f
  case first _ | numDec _ | hdr | ixFits _ _ => cases hr
  all_goals cases hr
  all_goals simpa only [WalkFact.withRef, WalkHolds, hs] using h

private theorem walkRename_sound {layout : DataLenLayout} {vr vr' : VReg → UInt64} {x : UInt64}
    {f g : WalkFact} {params : List VReg} {pairs : List (VReg × VReg)}
    (hAt : ∀ q a, (q, a) ∈ pairs → vr' q = vr a)
    (hOther : ∀ r, params.contains r = false → vr' r = vr r)
    (hRen : walkRename params pairs f = some g) (h : WalkHolds layout vr x f) :
    WalkHolds layout vr' x g := by
  unfold walkRename at hRen
  split at hRen
  · rename_i hr
    cases hRen
    cases f
    case first _ | numDec _ | hdr | ixFits _ _ => exact h
    all_goals cases hr
  · rename_i r hr
    split at hRen
    · rename_i q hq
      cases hRen
      have h2 : q.2 = r := by simpa using List.find?_some hq
      refine walkHolds_withRef hr ?_ h
      rw [← h2]
      exact hAt q.1 q.2 (List.mem_of_find?_eq_some hq)
    · split at hRen
      · cases hRen
      · rename_i hc
        cases hRen
        have hEq := hOther r (by simpa using hc)
        cases f
        case first _ | numDec _ | hdr | ixFits _ _ => exact h
        all_goals cases hr
        all_goals simpa only [WalkHolds, hEq] using h

private theorem walkBind_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {vr' : VReg → UInt64} {params : List VReg} {pairs : List (VReg × VReg)} {a : VReg}
    {g : WalkFact} (hEnv : DataLenEnvHolds layout env st)
    (hAt : ∀ q a, (q, a) ∈ pairs → vr' q = st.vregs a)
    (hOther : ∀ r, params.contains r = false → vr' r = st.vregs r)
    (hBind : walkBind env.walk params pairs a = some g) :
    WalkHolds layout vr' (st.vregs a) g := by
  unfold walkBind at hBind
  split at hBind
  · cases hBind
  · rename_i k hw
    have hF := walkGet_sound hEnv.hWalk hw
    split at hBind
    · rename_i q hq
      cases hBind
      have h2 : walkGet env.walk q.2 = some (.numDec k) := by simpa using List.find?_some hq
      have hD : (st.vregs q.2).toNat + k = layout.slots.length := walkGet_sound hEnv.hWalk h2
      have hV := hAt q.1 q.2 (List.mem_of_find?_eq_some hq)
      have hLe : (vr' q.1).toNat ≤ layout.slots.length := by
        rw [hV]
        omega
      refine ⟨hLe, ?_⟩
      rw [hV, show layout.slots.length - (st.vregs q.2).toNat = k by omega]
      exact hF
    · cases hBind
      exact hF
  · rename_i r hw
    have hF := walkGet_sound hEnv.hWalk hw
    split at hBind
    · rename_i q hq
      cases hBind
      have h2 : walkGet env.walk q.2 = some (.dec r) := by simpa using List.find?_some hq
      have hD : st.vregs q.2 = st.vregs r - 1 := walkGet_sound hEnv.hWalk h2
      have hV := hAt q.1 q.2 (List.mem_of_find?_eq_some hq)
      rcases hF with ⟨h0, h1, hB⟩
      have h1n : (1 : UInt64).toNat = 1 := rfl
      have hSub : (st.vregs q.2).toNat = (st.vregs r).toNat - 1 := by
        rw [hD, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1n]
      have hLe : (vr' q.1).toNat ≤ layout.slots.length := by
        rw [hV]
        omega
      refine ⟨hLe, ?_⟩
      rw [hV, show layout.slots.length - (st.vregs q.2).toNat =
        layout.slots.length - (st.vregs r).toNat + 1 by omega]
      exact hB
    · exact walkRename_sound hAt hOther hBind hF
  · rename_i c k r hw
    have hF : 0 < (st.vregs r).toNat ∧ (st.vregs a).toNat + c * (st.vregs r).toNat ≤ k + c :=
      walkGet_sound hEnv.hWalk hw
    split at hBind
    · rename_i q hq
      cases hBind
      have h2 : walkGet env.walk q.2 = some (.dec r) := by simpa using List.find?_some hq
      have hD : st.vregs q.2 = st.vregs r - 1 := walkGet_sound hEnv.hWalk h2
      have hV := hAt q.1 q.2 (List.mem_of_find?_eq_some hq)
      have h1n : (1 : UInt64).toNat = 1 := rfl
      have hSub : (st.vregs q.2).toNat = (st.vregs r).toNat - 1 := by
        rw [hD, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1n]
      have hMul : c * (st.vregs r).toNat = c * ((st.vregs r).toNat - 1) + c := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      show (st.vregs a).toNat + c * (vr' q.1).toNat ≤ k
      rw [hV, hSub]
      omega
    · exact walkRename_sound hAt hOther hBind hF
  · rename_i f _ _ _ hw
    exact walkRename_sound hAt hOther hBind (walkGet_sound hEnv.hWalk hw)

theorem bindParams_sound {layout : DataLenLayout} {params args : Array VReg}
    {env : DataLenEnv} {st : IRState}
    (hSz : args.size = params.size) (hNoDup : listNoDupNat params.toList = true)
    (hEnv : DataLenEnvHolds layout env st) :
    DataLenEnvHolds layout (env.bindParams params args)
      (LowerProofs.bindBlockParams params args st) := by
  unfold DataLenEnv.bindParams LowerProofs.bindBlockParams
  have hCore : DataLenEnvHolds layout
      ((params.toList.zip (args.toList.map env.getReg)).foldl
        (fun acc kv => acc.setReg kv.1 kv.2) env)
      (bindParallelVals st (params.toList.zip (args.toList.map st.vregs))) := by
    refine bindParallelVals_mem_sound layout st.mem params.toList (args.toList.map st.vregs)
      (args.toList.map env.getReg) (by simp [hSz]) (by simp [hSz]) hNoDup ?_ env st rfl hEnv
    intro i hi
    simp only [List.getElem_map]
    exact hEnv.hRegs _
  have hAt := bindParallelVals_at st.vregs params.toList args.toList st hNoDup
  have hOther : ∀ r, params.toList.contains r = false →
      (bindParallelVals st (params.toList.zip (args.toList.map st.vregs))).vregs r =
        st.vregs r :=
    fun r hr => bindParallelVals_other _ _ _ _ (by simpa using hr)
  have hFold : ∀ (l : List (VReg × VReg)) (acc : DataLenEnv),
      (∀ q ∈ l, q ∈ params.toList.zip args.toList) →
      DataLenEnvHolds layout acc
        (bindParallelVals st (params.toList.zip (args.toList.map st.vregs))) →
      DataLenEnvHolds layout (l.foldl (fun acc q =>
          match walkBind env.walk params.toList (params.toList.zip args.toList) q.2 with
          | some f => acc.addWalk q.1 f
          | none => acc) acc)
        (bindParallelVals st (params.toList.zip (args.toList.map st.vregs))) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons q rest ih =>
      intro acc hl hAcc
      refine ih _ (fun p hp => hl p (List.mem_cons_of_mem _ hp)) ?_
      dsimp only
      split
      · rename_i f hf
        refine addWalk_sound hAcc fun _ => ?_
        rw [hAt q.1 q.2 (hl q List.mem_cons_self)]
        exact walkBind_sound hEnv hAt hOther hf
      · exact hAcc
  exact hFold _ _ (fun _ h => h) hCore

end LeanSVM.Compiler.DataLenBounds
