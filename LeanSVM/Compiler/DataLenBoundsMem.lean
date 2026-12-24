/-
  LeanSVM.Compiler.DataLenBoundsMem
  Sign-extension, dynamic SIMD-0460 memory-access bounds (`checkMemAccess_sound`, for arbitrary
  width `w ≤ 1024`), and serialized `data_len` header preservation (`checkWrite_preserves_headers`)
  for `checkDataLenBounds` (`aeyakovenko/lean-svm#136`).
-/
import LeanSVM.Compiler.DataLenBoundsEnv

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. Sign-Extension Helpers -/

theorem signExt16_add_toNat {a : UInt64} {off : Int16}
    (hLo : 0 ≤ (a.toNat : Int) + off.toInt) (hHi : (a.toNat : Int) + off.toInt < 2 ^ 64) :
    ((a + signExt16 off).toNat : Int) = (a.toNat : Int) + off.toInt := by
  have h1 := a.toNat_lt
  have h2 := Int16.le_toInt off
  have h3 := Int16.toInt_lt off
  have hSE : (signExt16 off).toNat = (off.toInt % (2 ^ 64 : Int)).toNat := by
    simp [signExt16, Int64.ofInt, UInt64.toNat]
  rw [UInt64.toNat_add, hSE]
  omega

theorem signExt32_add_toNat {a : UInt64} {imm : Int32}
    (hLo : 0 ≤ (a.toNat : Int) + imm.toInt) (hHi : (a.toNat : Int) + imm.toInt < 2 ^ 64) :
    ((a + signExt32 imm).toNat : Int) = (a.toNat : Int) + imm.toInt := by
  have h1 := a.toNat_lt
  have h2 := Int32.le_toInt imm
  have h3 := Int32.toInt_lt imm
  have hSE : (signExt32 imm).toNat = (imm.toInt % (2 ^ 64 : Int)).toNat := by
    simp [signExt32, Int64.ofInt, UInt64.toNat]
  rw [UInt64.toNat_add, hSE]
  omega

theorem signExt32_sub_toNat {a : UInt64} {imm : Int32}
    (hLo : 0 ≤ (a.toNat : Int) - imm.toInt) (hHi : (a.toNat : Int) - imm.toInt < 2 ^ 64) :
    ((a - signExt32 imm).toNat : Int) = (a.toNat : Int) - imm.toInt := by
  have h1 := a.toNat_lt
  have h2 := Int32.le_toInt imm
  have h3 := Int32.toInt_lt imm
  have hSE : (signExt32 imm).toNat = (imm.toInt % (2 ^ 64 : Int)).toNat := by
    simp [signExt32, Int64.ofInt, UInt64.toNat]
  rw [UInt64.toNat_sub, hSE]
  omega

/-! ### 2. Dynamic Region-Disjointness & `checkMemAccess_sound` -/

theorem access_in_bounds_of_disjoint {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {addr : Ptr} {w : Nat}
    (hDisj : ∀ s ∈ layout.slots,
      addr.toNat + w ≤ s.dataPtr.toNat ∨ s.dataPtr.toNat + s.reserved ≤ addr.toNat) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  intro entry hMem hInt
  simp only [DataLenLayout.liveRegions, List.mem_map] at hMem
  rcases hMem with ⟨s, hsMem, rfl⟩
  have hInt' : addr.toNat < s.dataPtr.toNat + s.reserved ∧ s.dataPtr.toNat < addr.toNat + w := by
    simp only [Simd0460.StrictState.intersectsReserved, SlotLayout.liveRegion] at hInt
    exact of_decide_eq_true hInt
  rcases hDisj s hsMem with hL | hR
  · omega
  · omega

theorem access_in_bounds_of_slot {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {slot : Nat} {s : SlotLayout} {addr : Ptr} {w : Nat}
    (hLive : layout.LiveBoundsIntact mem)
    (hSlot : layout.slots[slot]? = some s)
    (hLo : s.dataPtr.toNat ≤ addr.toNat)
    (hHi : addr.toNat + w ≤ s.dataPtr.toNat + s.curDataLen mem) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  intro entry hMem hInt
  simp only [DataLenLayout.liveRegions, List.mem_map] at hMem
  rcases hMem with ⟨s', hs'Mem, rfl⟩
  have hInt' : addr.toNat < s'.dataPtr.toNat + s'.reserved ∧ s'.dataPtr.toNat < addr.toNat + w := by
    simp only [Simd0460.StrictState.intersectsReserved, SlotLayout.liveRegion] at hInt
    exact of_decide_eq_true hInt
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'Mem
  by_cases hEq : j = slot
  · subst hEq
    have hss' : layout.slots[j] = s := by
      have h1 : layout.slots[j]? = some layout.slots[j] := List.getElem?_eq_getElem hj
      rw [h1] at hSlot
      exact Option.some.inj hSlot
    rw [hss']
    exact ⟨hLo, hHi⟩
  · have hD := layout.hDisjSlots j slot layout.slots[j] s (List.getElem?_eq_getElem hj) hSlot hEq
    have hDp1 := (layout.slots[j]).dataPtr_toNat
    have hDp2 := s.dataPtr_toNat
    have hLe := hLive s (List.mem_of_getElem? hSlot)
    omega

theorem access_in_bounds_of_header {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {slot : Nat} {s : SlotLayout} {addr : Ptr} {w : Nat}
    (hSlot : layout.slots[slot]? = some s)
    (hLo : s.basePtr.toNat ≤ addr.toNat)
    (hHi : addr.toNat + w ≤ s.basePtr.toNat + 88) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  refine access_in_bounds_of_disjoint ?_
  intro s' hs'Mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'Mem
  have hDp' := (layout.slots[j]).dataPtr_toNat
  by_cases hEq : j = slot
  · subst hEq
    have hss' : layout.slots[j] = s := by
      have h1 : layout.slots[j]? = some layout.slots[j] := List.getElem?_eq_getElem hj
      rw [h1] at hSlot
      exact Option.some.inj hSlot
    rw [hss'] at hDp' ⊢
    left
    omega
  · have hD := layout.hDisjSlots j slot layout.slots[j] s (List.getElem?_eq_getElem hj) hSlot hEq
    rcases hD with hL | hR
    · right
      omega
    · left
      omega

theorem access_in_bounds_below_acc {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {addr : Ptr} {w : Nat}
    (hBelow : addr.toNat + w ≤ ACC_MEM_LO.toNat) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  refine access_in_bounds_of_disjoint ?_
  intro s _
  left
  have hDp := s.dataPtr_toNat
  have hGe := s.hGeLo
  omega

theorem rodataStride_le_8 (sz : MemSize) : rodataStride sz ≤ 8 := by
  cases sz
  all_goals decide

private theorem slot_access_of_eff {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {slot : Nat} {s : SlotLayout} {addr : Ptr} {w minL : Nat} {eff : Int} {isWrite : Bool}
    (hLive : layout.LiveBoundsIntact mem)
    (hSlot : layout.slots[slot]? = some s) (hMin : minL ≤ s.curDataLen mem)
    (hAddr : (addr.toNat : Int) = (s.basePtr.toNat : Int) + 88 + eff)
    (hChk : (if isWrite then
        decide (-87 ≤ eff ∧ eff + (w : Int) ≤ -8) || decide (0 ≤ eff ∧ eff.toNat + w ≤ minL)
      else
        decide (-88 ≤ eff ∧ eff + (w : Int) ≤ 0) || decide (0 ≤ eff ∧ eff.toNat + w ≤ minL)) = true) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  have hDp := s.dataPtr_toNat
  have hCases : (-88 ≤ eff ∧ eff + (w : Int) ≤ 0) ∨ (0 ≤ eff ∧ eff.toNat + w ≤ minL) := by
    cases isWrite
    · simpa [Bool.or_eq_true, decide_eq_true_eq] using hChk
    · simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
      rcases hChk with ⟨h1, h2⟩ | hR
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr hR
  rcases hCases with ⟨_, _⟩ | ⟨_, _⟩
  · exact access_in_bounds_of_header hSlot (by omega) (by omega)
  · exact access_in_bounds_of_slot hLive hSlot (by omega) (by omega)

/-- Soundness of `checkSlotBaseAccess` at any address equal to `s.basePtr + disp`. -/
private theorem slotBase_access_sound {layout : DataLenLayout} {env : DataLenEnv}
    {mem : UInt64 → UInt8} {isWrite : Bool} {slot w : Nat} {disp : Int} {s : SlotLayout}
    {addr : Ptr} (hLive : layout.LiveBoundsIntact mem)
    (hs : layout.slots[slot]? = some s) (hMin : env.getMinLen slot ≤ s.curDataLen mem)
    (hAddr : (addr.toNat : Int) = (s.basePtr.toNat : Int) + disp)
    (hChk : checkSlotBaseAccess env isWrite slot disp w = true) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  have hShift : (if isWrite then
      decide (-87 ≤ disp - 88 ∧ disp - 88 + (w : Int) ≤ -8) ||
        decide (0 ≤ disp - 88 ∧ (disp - 88).toNat + w ≤ env.getMinLen slot)
    else
      decide (-88 ≤ disp - 88 ∧ disp - 88 + (w : Int) ≤ 0) ||
        decide (0 ≤ disp - 88 ∧ (disp - 88).toNat + w ≤ env.getMinLen slot)) = true := by
    unfold checkSlotBaseAccess at hChk
    cases isWrite
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk ⊢
    all_goals rcases hChk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals first | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr ⟨by omega, by omega⟩
  exact slot_access_of_eff hLive hs hMin (by omega) hShift

/-- A header read through a walk slot stays in the slot header. -/
theorem walkReadOk_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {base : VReg} {off : Int16} {w : Nat} (hEnv : DataLenEnvHolds layout env st)
    (h : walkReadOk env base off.toInt w = true) :
    AccountDataAccessInBounds (layout.liveRegions st.mem) (st.vregs base + signExt16 off) w := by
  unfold walkReadOk at h
  split at h
  · rename_i r hw
    have hF := walkGet_sound hEnv.hWalk hw
    rcases hF with ⟨_, _, s, hs, hv⟩
    simp only [decide_eq_true_eq] at h
    have hNW := s.hNoWrap
    have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hv
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    refine slotBase_access_sound (env := env) (isWrite := false)
      (slot := layout.slots.length - (st.vregs r).toNat) (disp := off.toInt)
      hEnv.hLive hs (hEnv.hMinLen _ s hs) (by omega) ?_
    simp only [checkSlotBaseAccess, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
      decide_eq_true_eq]
    exact Or.inl h
  · rename_i hw
    rcases walkGet_sound hEnv.hWalk hw with ⟨s, hMem, hv⟩
    rcases List.getElem?_of_mem hMem with ⟨i, hs⟩
    simp only [decide_eq_true_eq] at h
    have hNW := s.hNoWrap
    have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hv
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    refine slotBase_access_sound (env := env) (isWrite := false) (slot := i) (disp := off.toInt)
      hEnv.hLive hs (hEnv.hMinLen _ s hs) (by omega) ?_
    simp only [checkSlotBaseAccess, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
      decide_eq_true_eq]
    exact Or.inl h
  · cases h

/-- General bounds soundness for ANY access width `w ≤ 1024` (covering both direct IR loads/stores
    with `w ∈ {1, 2, 4, 8}` and memory-reading syscalls `sol_log_` / `sol_set_return_data`). -/
theorem checkMemAccess_sound_width {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {isWrite : Bool} {base : VReg} {off : Int16} {w : Nat}
    (hw : w ≤ 1024)
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemAccess env isWrite (env.getReg base) off.toInt w = true) :
    AccountDataAccessInBounds (layout.liveRegions st.mem) (st.vregs base + signExt16 off) w := by
  have hBase := hEnv.hRegs base
  have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
  have hoLe : off.toInt < 32768 := Int16.toInt_lt off
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hM : maxTrackedDataOff.toNat = 10485760 := rfl
  cases hk : env.getReg base with
  | inputPtr =>
    rw [hk] at hBase hChk
    simp only [checkMemAccess, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hChk
    have hVNat : (st.vregs base).toNat = layout.inputBase.toNat := congrArg UInt64.toNat hBase
    have hInNW := layout.hInputNW
    rcases hChk with ⟨_, h0, hw8⟩ | hSlot
    · have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
      refine access_in_bounds_of_disjoint fun s hsMem => Or.inl ?_
      have hDp := s.dataPtr_toNat
      have hD := layout.hInputDisj s hsMem
      omega
    · replace hSlot := hSlot.2
      cases hs : layout.slots[0]? with
      | none =>
        have hNil : layout.slots = [] := by simpa using hs
        intro entry hMem
        simp [DataLenLayout.liveRegions, hNil] at hMem
      | some s =>
        have hb : s.basePtr.toNat = layout.inputBase.toNat + 8 := by
          rw [layout.hSlot0 s hs, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hNW := s.hNoWrap
        have hDisp : 8 ≤ off.toInt := by
          unfold checkSlotBaseAccess at hSlot
          cases isWrite
          all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            decide_eq_true_eq] at hSlot
          all_goals rcases hSlot with ⟨_, _⟩ | ⟨_, _⟩
          all_goals omega
        have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
        exact slotBase_access_sound hEnv.hLive hs (hEnv.hMinLen 0 s hs) (by omega) hSlot
  | slotBase slot =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨s, hs, hEq⟩
    have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hEq
    have hNW := s.hNoWrap
    simp only [checkMemAccess] at hChk
    have hOffGe : 0 ≤ off.toInt := by
      unfold checkSlotBaseAccess at hChk
      cases isWrite
      all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
      all_goals rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    exact slotBase_access_sound hEnv.hLive hs (hEnv.hMinLen slot s hs) (by omega) hChk
  | slotData slot off0 =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
    have hNW := s.hNoWrap
    have hMin := hEnv.hMinLen slot s hs
    have hLeRes := hEnv.hLive s (List.mem_of_getElem? hs)
    simp only [checkMemAccess] at hChk
    have hEffB : -88 ≤ off0 + off.toInt ∧ off0 + off.toInt ≤ (s.curDataLen st.mem : Int) := by
      cases isWrite
      all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
      all_goals rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    exact slot_access_of_eff hEnv.hLive hs hMin (by omega) hChk
  | ixData off0 =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨hOffLo, hOffHi, hVNat⟩
    simp only [checkMemAccess, Bool.and_eq_true, Bool.not_eq_true'] at hChk
    rcases hChk with ⟨_, hR⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hR
    have hIxNW := layout.hIxNW
    have hIxGe := layout.hIxGe
    have hM1 : maxTrackedIxOff.toNat = 1280 := rfl
    have hEff : -8 ≤ off0 + off.toInt := by omega
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    refine access_in_bounds_of_disjoint fun s hsMem => Or.inr ?_
    have hDp := s.dataPtr_toNat
    have hD := layout.hIxDisj s hsMem
    omega
  | progId =>
    rw [hk] at hBase hChk
    change (st.vregs base).toNat = layout.ixBase.toNat + layout.ixLen at hBase
    simp only [checkMemAccess, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    rcases hChk with ⟨_, h1, h2⟩
    have hNW := layout.hProgNW
    have hIxGe := layout.hIxGe
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    refine access_in_bounds_of_disjoint fun s hsMem => Or.inr ?_
    have hDp := s.dataPtr_toNat
    have hD := layout.hIxDisj s hsMem
    omega
  | ixRoom n =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨hLo, hHi⟩
    simp only [checkMemAccess, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    rcases hChk with ⟨_, h1, h2⟩
    have hNW := layout.hProgNW
    have hIxGe := layout.hIxGe
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    refine access_in_bounds_of_disjoint fun s hsMem => Or.inr ?_
    have hDp := s.dataPtr_toNat
    have hD := layout.hIxDisj s hsMem
    omega
  | stackPtr =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨hLo, hHi⟩
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    exact access_in_bounds_below_acc (by omega)
  | rodataPtr =>
    rw [hk] at hBase hChk
    simp only [PtrKindHolds] at hBase
    simp only [checkMemAccess, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    rcases hChk with ⟨_, h1, h2⟩
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    exact access_in_bounds_below_acc (by omega)
  | slotDataLen _ | slotStrideUnaligned _ | slotStride _ | constVal _ | cmpLen _ _ _ | unknown
  | ixLen | numAccs | atMost _ | slotDataTo _ _ =>
    rw [hk] at hChk
    simp [checkMemAccess] at hChk

theorem checkMemAccess_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {isWrite : Bool} {base : VReg} {off : Int16} {sz : MemSize}
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemAccess env isWrite (env.getReg base) off.toInt (rodataStride sz) = true) :
    AccountDataAccessInBounds (layout.liveRegions st.mem) (st.vregs base + signExt16 off)
      (rodataStride sz) :=
  checkMemAccess_sound_width (Nat.le_trans (rodataStride_le_8 sz) (by decide)) hEnv hChk

/-- A check at the last offset of a pointer range is a check at the offset the register holds. -/
theorem checkMemAccess_worst {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {isWrite : Bool} {base : VReg} {off : Int16} {w : Nat}
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemAccess env isWrite ((env.getReg base).worst off.toInt) off.toInt w = true) :
    ∃ env' : DataLenEnv, DataLenEnvHolds layout env' st ∧
      checkMemAccess env' isWrite (env'.getReg base) off.toInt w = true ∧
      (env'.getReg base = .inputPtr → env' = env) := by
  have hBase := hEnv.hRegs base
  cases hk : env.getReg base with
  | slotDataTo slot max =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨s, o, hs, ho, hMax, hv⟩
    have hM : maxTrackedDataOff.toNat = 10485760 := rfl
    have hM' : maxTrackedDataOff = 10485760 := rfl
    have hK : PtrKindHolds layout st.mem (st.vregs base) (.slotData slot o) :=
      ⟨s, hs, by omega, by omega, by omega⟩
    have hGet : (env.learn base (.slotData slot o)).getReg base = .slotData slot o := by
      simp [DataLenEnv.learn, DataLenEnv.getReg, assocGet_set_same]
    refine ⟨env.learn base (.slotData slot o), learn_holds hEnv hK, ?_,
      fun h => absurd (hGet.symm.trans h) (by simp)⟩
    rw [hGet]
    simp only [PtrKind.worst] at hChk
    by_cases hd : 0 ≤ off.toInt
    rotate_left
    · rw [ite_eq_right hd] at hChk
      simp [checkMemAccess] at hChk
    rw [ite_eq_left hd] at hChk
    have hSame : (env.learn base (.slotData slot o)).getMinLen slot = env.getMinLen slot := rfl
    cases isWrite
    all_goals
      simp only [checkMemAccess, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        decide_eq_true_eq, hSame] at hChk ⊢
      rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  | _ =>
    refine ⟨env, hEnv, ?_, fun _ => rfl⟩
    rw [hk] at hChk ⊢
    exact hChk

/-! ### 3. Store Header-Preservation Lemmas -/

private theorem loadBytes_b8_storeBytes_disjoint (mem : UInt64 → UInt8) (wAddr rAddr : UInt64)
    (sz : MemSize) (val : UInt64)
    (hNWw : wAddr.toNat + rodataStride sz < 2 ^ 64) (hNWr : rAddr.toNat + 8 < 2 ^ 64)
    (hDisj : wAddr.toNat + rodataStride sz ≤ rAddr.toNat ∨ rAddr.toNat + 8 ≤ wAddr.toNat) :
    loadBytes (storeBytes mem wAddr sz val) rAddr .b8 = loadBytes mem rAddr .b8 := by
  have hByte : ∀ (k : UInt64), k.toNat < 8 →
      storeBytes mem wAddr sz val (rAddr + k) = mem (rAddr + k) := by
    intro k hk
    have hNe : ∀ (j : UInt64), j.toNat < rodataStride sz →
        (rAddr + k == wAddr + j) = false := by
      intro j hj
      apply beq_eq_false_iff_ne.mpr
      intro hEq
      have hNat := congrArg UInt64.toNat hEq
      rw [UInt64.toNat_add, UInt64.toNat_add,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
      omega
    have hNe0 : (rAddr + k == wAddr) = false := by
      have := hNe 0 (by cases sz
                        all_goals decide)
      simpa using this
    cases sz with
    | b1 => simp only [storeBytes, writeByte, hNe0, Bool.false_eq_true, ↓reduceIte]
    | b2 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), Bool.false_eq_true, ↓reduceIte]
    | b4 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), hNe 2 (by decide),
        hNe 3 (by decide), Bool.false_eq_true, ↓reduceIte]
    | b8 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), hNe 2 (by decide),
        hNe 3 (by decide), hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide),
        hNe 7 (by decide), Bool.false_eq_true, ↓reduceIte]
  have h0 : storeBytes mem wAddr sz val rAddr = mem rAddr := by
    simpa using hByte 0 (by decide)
  simp only [loadBytes, h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide),
    hByte 4 (by decide), hByte 5 (by decide), hByte 6 (by decide), hByte 7 (by decide)]

private theorem loadBytes_b1_storeBytes_disjoint (mem : UInt64 → UInt8) (wAddr rAddr : UInt64)
    (sz : MemSize) (val : UInt64) (hNWw : wAddr.toNat + rodataStride sz < 2 ^ 64)
    (hDisj : wAddr.toNat + rodataStride sz ≤ rAddr.toNat ∨ rAddr.toNat + 1 ≤ wAddr.toNat) :
    loadBytes (storeBytes mem wAddr sz val) rAddr .b1 = loadBytes mem rAddr .b1 := by
  have hNe : ∀ (j : UInt64), j.toNat < rodataStride sz → (rAddr == wAddr + j) = false := by
    intro j hj
    apply beq_eq_false_iff_ne.mpr
    intro hEq
    have hNat := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at hNat
    omega
  have hNe0 : (rAddr == wAddr) = false := by
    have := hNe 0 (by cases sz
                      all_goals decide)
    simpa using this
  have h0 : storeBytes mem wAddr sz val rAddr = mem rAddr := by
    cases sz with
    | b1 => simp only [storeBytes, writeByte, hNe0, Bool.false_eq_true, ↓reduceIte]
    | b2 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), Bool.false_eq_true, ↓reduceIte]
    | b4 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), hNe 2 (by decide),
        hNe 3 (by decide), Bool.false_eq_true, ↓reduceIte]
    | b8 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), hNe 2 (by decide),
        hNe 3 (by decide), hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide),
        hNe 7 (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [loadBytes, h0]

theorem slot_headers_agree_of_disj {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {wAddr : Ptr} {sz : MemSize} {val : UInt64}
    (hNWw : wAddr.toNat + rodataStride sz < 2 ^ 64)
    (hIn : wAddr.toNat + rodataStride sz ≤ layout.inputBase.toNat ∨
      layout.inputBase.toNat + 8 ≤ wAddr.toNat)
    (hIxL : wAddr.toNat + rodataStride sz ≤ layout.ixBase.toNat - 8 ∨
      layout.ixBase.toNat ≤ wAddr.toNat)
    (hDisj : ∀ s ∈ layout.slots,
      (wAddr.toNat + rodataStride sz ≤ s.basePtr.toNat + 80 ∨ s.basePtr.toNat + 88 ≤ wAddr.toNat) ∧
      (wAddr.toNat + rodataStride sz ≤ s.basePtr.toNat ∨ s.basePtr.toNat + 1 ≤ wAddr.toNat)) :
    layout.HeadersAgree mem (storeBytes mem wAddr sz val) := by
  have hInNW := layout.hInputNW
  have hIxNW := layout.hIxNW
  have hIxGe := layout.hIxGe
  have hSub := layout.ixBase_sub_toNat
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  rotate_left
  · exact loadBytes_b8_storeBytes_disjoint _ _ _ _ _ hNWw (by omega) hIn
  · exact loadBytes_b8_storeBytes_disjoint _ _ _ _ _ hNWw (by omega)
      (by rcases hIxL with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
  have hNW := s.hNoWrap
  have h80 : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
    rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨loadBytes_b8_storeBytes_disjoint _ _ _ _ _ hNWw (by omega)
    (by rcases (hDisj s hs).1 with hL | hR
        · left
          omega
        · right
          omega), loadBytes_b1_storeBytes_disjoint _ _ _ _ _ hNWw (hDisj s hs).2⟩

private theorem slot_write_headers_agree {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {slot : Nat} {s : SlotLayout} {wAddr : Ptr} {sz : MemSize} {val : UInt64}
    (hLive : layout.LiveBoundsIntact mem) (hSlot : layout.slots[slot]? = some s)
    (hRange : (s.basePtr.toNat + 1 ≤ wAddr.toNat ∧ wAddr.toNat + rodataStride sz ≤ s.basePtr.toNat + 80) ∨
      (s.basePtr.toNat + 88 ≤ wAddr.toNat ∧
        wAddr.toNat + rodataStride sz ≤ s.basePtr.toNat + 88 + s.curDataLen mem)) :
    layout.HeadersAgree mem (storeBytes mem wAddr sz val) := by
  have hNW := s.hNoWrap
  have hLeRes := hLive s (List.mem_of_getElem? hSlot)
  have hMemS := List.mem_of_getElem? hSlot
  have hAbove := layout.hInputDisj s hMemS
  have hBelow := layout.hIxDisj s hMemS
  refine slot_headers_agree_of_disj (by rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
                                        all_goals omega)
    (Or.inr (by rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
                all_goals omega))
    (Or.inl (by rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
                all_goals omega)) fun s' hs' => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
  by_cases hEqIdx : j = slot
  · subst hEqIdx
    have hss : layout.slots[j] = s := by
      have h1 : layout.slots[j]? = some layout.slots[j] := List.getElem?_eq_getElem hj
      rw [h1] at hSlot
      exact Option.some.inj hSlot
    rw [hss]
    rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
    · exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
    · exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · have hD := layout.hDisjSlots j slot layout.slots[j] s (List.getElem?_eq_getElem hj) hSlot hEqIdx
    rcases hD with hL | hR
    · rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
      all_goals exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
      all_goals exact ⟨Or.inl (by omega), Or.inl (by omega)⟩

private theorem slotBase_write_headers {layout : DataLenLayout} {env : DataLenEnv}
    {mem : UInt64 → UInt8} {slot : Nat} {disp : Int} {s : SlotLayout} {addr : Ptr}
    {sz : MemSize} {val : UInt64} (hLive : layout.LiveBoundsIntact mem)
    (hs : layout.slots[slot]? = some s) (hMin : env.getMinLen slot ≤ s.curDataLen mem)
    (hAddr : (addr.toNat : Int) = (s.basePtr.toNat : Int) + disp)
    (hChk : checkSlotBaseAccess env true slot disp (rodataStride sz) = true) :
    layout.HeadersAgree mem (storeBytes mem addr sz val) := by
  simp only [checkSlotBaseAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
  exact slot_write_headers_agree hLive hs
    (by rcases hChk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩)

theorem checkWrite_preserves_headers {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {base : VReg} {off : Int16} {sz : MemSize} {val : UInt64}
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemAccess env true (env.getReg base) off.toInt (rodataStride sz) = true)
    (hIn : env.getReg base = .inputPtr → 0 < layout.slots.length) :
    layout.HeadersAgree st.mem (storeBytes st.mem (st.vregs base + signExt16 off) sz val) := by
  have hBase := hEnv.hRegs base
  have hw8 := rodataStride_le_8 sz
  have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
  have hoLe : off.toInt < 32768 := Int16.toInt_lt off
  have hM : maxTrackedDataOff.toNat = 10485760 := rfl
  cases hk : env.getReg base with
  | inputPtr =>
    rw [hk] at hBase hChk
    simp only [checkMemAccess, Bool.not_true, Bool.false_and, Bool.false_or,
      Bool.and_eq_true] at hChk
    replace hChk := hChk.2
    cases hs : layout.slots[0]? with
    | none =>
      have hNil : layout.slots = [] := by simpa using hs
      have hPos := hIn hk
      rw [hNil] at hPos
      cases hPos
    | some s =>
      have hVNat : (st.vregs base).toNat = layout.inputBase.toNat := congrArg UInt64.toNat hBase
      have hInNW := layout.hInputNW
      have hb : s.basePtr.toNat = layout.inputBase.toNat + 8 := by
        rw [layout.hSlot0 s hs, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hNW := s.hNoWrap
      have hDisp : 8 ≤ off.toInt := by
        simp only [checkSlotBaseAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
        rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
        all_goals omega
      have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
      exact slotBase_write_headers hEnv.hLive hs (hEnv.hMinLen 0 s hs) (by omega) hChk
  | slotBase slot =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨s, hs, hEq⟩
    have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hEq
    have hNW := s.hNoWrap
    simp only [checkMemAccess] at hChk
    have hOffGe : 0 ≤ off.toInt := by
      simp only [checkSlotBaseAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
      rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    exact slotBase_write_headers hEnv.hLive hs (hEnv.hMinLen slot s hs) (by omega) hChk
  | slotData slot off0 =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
    have hMin := hEnv.hMinLen slot s hs
    have hNW := s.hNoWrap
    have hLeRes := hEnv.hLive s (List.mem_of_getElem? hs)
    simp only [checkMemAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off)
      (by rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
          all_goals omega)
      (by rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
          all_goals omega)
    exact slot_write_headers_agree hEnv.hLive hs
      (by rcases hChk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩)
  | stackPtr =>
    rw [hk] at hBase
    rcases hBase with ⟨hLo, hHi⟩
    have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    have hInLo := layout.hInputGe
    have hIxGe := layout.hIxGe
    refine slot_headers_agree_of_disj (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      fun s' _ => ?_
    have hGe := s'.hGeLo
    exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  | ixLen | numAccs | progId | ixData _ | ixRoom _ | rodataPtr | slotDataLen _
  | slotStrideUnaligned _ | slotStride _
  | constVal _ | cmpLen _ _ _ | unknown | atMost _ | slotDataTo _ _ =>
    rw [hk] at hChk
    simp [checkMemAccess] at hChk

end LeanSVM.Compiler.DataLenBounds
