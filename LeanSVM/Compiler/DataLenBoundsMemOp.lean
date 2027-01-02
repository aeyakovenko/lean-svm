/-
  LeanSVM.Compiler.DataLenBoundsMemOp
  Soundness of the read-bounds check for `sol_memcpy_`, `sol_memset_` and `sol_memcmp_`
  (`aeyakovenko/lean-svm#332`).
-/
import LeanSVM.Compiler.DataLenBoundsSyscall

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. Concrete spans -/

/-- A span a host call may write: a frame, a buffer ending below `stackCell`, or live account data. -/
def HostWriteSafe (layout : DataLenLayout) (mem : UInt64 → UInt8) (v : UInt64) (w : Nat) : Prop :=
  v.toNat + w ≤ stackCell.toNat ∨
  ∃ s ∈ layout.slots,
    s.dataPtr.toNat ≤ v.toNat ∧ v.toNat + w ≤ s.dataPtr.toNat + s.curDataLen mem ∧
    s.curDataLen mem ≤ s.reserved

/-- A span a host call may use. Besides the writable spans, a read may come from instruction data,
    the program id or below the input region (where `.rodata` lies). -/
def HostSpanSafe (layout : DataLenLayout) (mem : UInt64 → UInt8) (isWrite : Bool)
    (v : UInt64) (w : Nat) : Prop :=
  v.toNat + w < 2 ^ 64 ∧
  AccountDataAccessInBounds (layout.liveRegions mem) v w ∧
  (HostWriteSafe layout mem v w ∨
    (isWrite = false ∧
      ((layout.ixBase.toNat ≤ v.toNat ∧ v.toNat + w ≤ layout.ixBase.toNat + layout.ixLen) ∨
       (layout.ixBase.toNat + layout.ixLen ≤ v.toNat ∧
          v.toNat + w ≤ layout.ixBase.toNat + layout.ixLen + 32) ∨
       v.toNat + w ≤ ACC_MEM_LO.toNat)))

theorem HostSpanSafe.writable {layout : DataLenLayout} {mem : UInt64 → UInt8} {v : UInt64} {w : Nat}
    (h : HostSpanSafe layout mem true v w) : HostWriteSafe layout mem v w := by
  rcases h.2.2 with h | ⟨h, _⟩
  · exact h
  · cases h

private theorem slot_span_safe {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {isWrite : Bool} {slot w : Nat} {v : UInt64} {s : SlotLayout}
    (hLive : layout.LiveBoundsIntact mem) (hs : layout.slots[slot]? = some s)
    (hLo : s.dataPtr.toNat ≤ v.toNat) (hHi : v.toNat + w ≤ s.dataPtr.toNat + s.curDataLen mem) :
    HostSpanSafe layout mem isWrite v w := by
  have hMem := List.mem_of_getElem? hs
  have hLe := hLive s hMem
  have hNW := s.hNoWrap
  have hDp := s.dataPtr_toNat
  exact ⟨by omega, access_in_bounds_of_slot hLive hs hLo hHi,
    Or.inl (Or.inr ⟨s, hMem, hLo, hHi, hLe⟩)⟩

theorem checkHostSpan_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {isWrite : Bool} {k : PtrKind} {v : UInt64} {w : Nat}
    (hEnv : DataLenEnvHolds layout env st) (hk : PtrKindHolds layout st.mem v k)
    (hChk : checkHostSpan env isWrite k w = true) :
    HostSpanSafe layout st.mem isWrite v w := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hCell : stackCell.toNat = 0x20003FFF8 := by decide

  cases k with
  | stackPtr =>
    rcases hk with ⟨_, hHi⟩
    simp only [checkHostSpan, decide_eq_true_eq] at hChk
    exact ⟨by omega, access_in_bounds_below_acc (by omega), Or.inl (Or.inl (by omega))⟩
  | bufPtr room =>
    change v.toNat + room ≤ stackCell.toNat at hk
    simp only [checkHostSpan, decide_eq_true_eq] at hChk
    exact ⟨by omega, access_in_bounds_below_acc (by omega), Or.inl (Or.inl (by omega))⟩
  | slotData slot off =>
    rcases hk with ⟨s, hs, _, _, hv⟩
    simp only [checkHostSpan, decide_eq_true_eq] at hChk
    have hMin := hEnv.hMinLen slot s hs
    have hDp := s.dataPtr_toNat
    exact slot_span_safe hEnv.hLive hs (by omega) (by omega)
  | ixData off =>
    rcases hk with ⟨_, _, hv⟩
    simp only [checkHostSpan, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    have hIx := hEnv.hIxMin
    have hNW := layout.hProgNW
    refine ⟨by omega, access_in_bounds_of_disjoint fun s hs => Or.inr ?_,
      Or.inr ⟨hChk.1, Or.inl ⟨by omega, by omega⟩⟩⟩
    have := layout.hIxDisj s hs
    have := s.dataPtr_toNat
    omega
  | progId =>
    change v.toNat = layout.ixBase.toNat + layout.ixLen at hk
    simp only [checkHostSpan, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    have hNW := layout.hProgNW
    refine ⟨by omega, access_in_bounds_of_disjoint fun s hs => Or.inr ?_,
      Or.inr ⟨hChk.1, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩
    have := layout.hIxDisj s hs
    have := s.dataPtr_toNat
    omega
  | rodataPtr =>
    change v.toNat + maxTrackedRodataOff.toNat + 1024 ≤ ACC_MEM_LO.toNat at hk
    simp only [checkHostSpan, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    exact ⟨by omega, access_in_bounds_below_acc (by omega),
      Or.inr ⟨hChk.1, Or.inr (Or.inr (by omega))⟩⟩
  | inputPtr | slotBase _ | slotDataLen _ | slotStrideUnaligned _ | slotStride _ | ixLen
  | numAccs | constVal _ | cmpLen _ _ _ | unknown =>
    simp [checkHostSpan] at hChk

theorem checkHostSpanLen_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {isWrite : Bool} {p len : VReg}
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkHostSpanLen env isWrite (env.getReg p) (env.getReg len) = true) :
    HostSpanSafe layout st.mem isWrite (st.vregs p) (st.vregs len).toNat := by
  have hP := hEnv.hRegs p
  have hL := hEnv.hRegs len
  unfold checkHostSpanLen at hChk
  cases hl : env.getReg len with
  | constVal n =>
    rw [hl] at hChk hL
    change st.vregs len = n at hL
    rw [hL]
    exact checkHostSpan_sound hEnv hP hChk
  | slotDataLen slot =>
    rw [hl] at hChk hL
    rcases hL with ⟨s, hs, hv⟩
    cases hp : env.getReg p
    all_goals rw [hp] at hChk hP
    all_goals try (simp [ ] at hChk; done)
    rename_i slot' off
    simp only [Bool.and_eq_true, beq_iff_eq] at hChk
    rcases hChk with ⟨rfl, rfl⟩
    rcases hP with ⟨s', hs', _, _, hv'⟩
    rw [hs] at hs'
    cases hs'
    have hDp := s.dataPtr_toNat
    have hLen : (st.vregs len).toNat = s.curDataLen st.mem := by
      rw [hv]
      rfl
    exact slot_span_safe hEnv.hLive hs (by omega) (by omega)
  | ixLen =>
    rw [hl] at hChk hL
    change st.vregs len = UInt64.ofNat layout.ixLen at hL
    cases hp : env.getReg p
    all_goals rw [hp] at hChk hP
    all_goals try (simp at hChk; done)
    rename_i off
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hChk
    rcases hChk with ⟨hw, rfl⟩
    rcases hP with ⟨_, _, hv⟩
    have hLen : (st.vregs len).toNat = layout.ixLen := by
      rw [hL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt layout.hIxLen]
    have hNW := layout.hProgNW
    rw [hLen]
    refine ⟨by omega, access_in_bounds_of_disjoint fun s hs => Or.inr ?_,
      Or.inr ⟨hw, Or.inl ⟨by omega, by omega⟩⟩⟩
    have := layout.hIxDisj s hs
    have := s.dataPtr_toNat
    omega
  | inputPtr | slotBase _ | slotData _ _ | slotStrideUnaligned _ | slotStride _ | ixData _
  | progId | numAccs | stackPtr | bufPtr _ | rodataPtr | cmpLen _ _ _ | unknown =>
    rw [hl] at hChk
    simp at hChk

/-- The spans of an accepted copy, fill or compare are safe. -/
def MemOpSafe (layout : DataLenLayout) (st : IRState) (sym : String) (args : Array VReg) : Prop :=
  (sym = "sol_memcpy_" ∧ ∃ (_ : 2 < args.size),
      HostSpanSafe layout st.mem true (st.vregs args[0]) (st.vregs args[2]).toNat ∧
      HostSpanSafe layout st.mem false (st.vregs args[1]) (st.vregs args[2]).toNat) ∨
  (sym = "sol_memset_" ∧ ∃ (_ : 2 < args.size),
      HostSpanSafe layout st.mem true (st.vregs args[0]) (st.vregs args[2]).toNat) ∨
  (sym = "sol_memcmp_" ∧ ∃ (_ : 3 < args.size),
      HostSpanSafe layout st.mem false (st.vregs args[0]) (st.vregs args[2]).toNat ∧
      HostSpanSafe layout st.mem false (st.vregs args[1]) (st.vregs args[2]).toNat ∧
      HostSpanSafe layout st.mem true (st.vregs args[3]) 4)

theorem checkMemOpSyscall_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {sym : String} {args : Array VReg} (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemOpSyscall env sym args = true) : MemOpSafe layout st sym args := by
  unfold checkMemOpSyscall at hChk
  split at hChk
  · rename_i hC
    split at hChk
    · rename_i h
      simp only [Bool.and_eq_true] at hChk
      exact Or.inl ⟨eq_of_beq hC, h, checkHostSpanLen_sound hEnv hChk.1.2,
        checkHostSpanLen_sound hEnv hChk.2⟩
    · cases hChk
  · split at hChk
    · rename_i hS
      split at hChk
      · rename_i h
        simp only [Bool.and_eq_true] at hChk
        exact Or.inr (Or.inl ⟨eq_of_beq hS, h, checkHostSpanLen_sound hEnv hChk.2⟩)
      · cases hChk
    · split at hChk
      · rename_i hM
        split at hChk
        · rename_i h
          simp only [Bool.and_eq_true] at hChk
          exact Or.inr (Or.inr ⟨eq_of_beq hM, h, checkHostSpanLen_sound hEnv hChk.1.1.2,
            checkHostSpanLen_sound hEnv hChk.1.2,
            checkHostSpan_sound hEnv (hEnv.hRegs args[3]) hChk.2⟩)
        · cases hChk
      · cases hChk

/-! ### 2. Preservation of headers and the buffer count -/

/-- `m2` differs from `m1` at most inside `[dst, dst + w)`. -/
def KeepsOutside (m1 m2 : UInt64 → UInt8) (dst : UInt64) (w : Nat) : Prop :=
  ∀ a : UInt64, (a.toNat < dst.toNat ∨ dst.toNat + w ≤ a.toNat) → m2 a = m1 a

private theorem outside_offset {a dst : UInt64} {w : Nat} (hNW : dst.toNat + w < 2 ^ 64)
    (h : a.toNat < dst.toNat ∨ dst.toNat + w ≤ a.toNat) : ¬ (a - dst).toNat < w := by
  have ha := a.toNat_lt
  have hd := dst.toNat_lt
  rw [UInt64.toNat_sub]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have : 2 ^ 64 - dst.toNat + a.toNat = (a.toNat - dst.toNat) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem load_eq_of_bytes {m1 m2 : UInt64 → UInt8} {q : UInt64} {n : Nat} {sz : MemSize}
    (hB : ∀ i : Nat, i < n → m2 (q + UInt64.ofNat i) = m1 (q + UInt64.ofNat i))
    (hsz : (sz = .b1 ∧ 1 ≤ n) ∨ (sz = .b8 ∧ 8 ≤ n)) :
    loadBytes m2 q sz = loadBytes m1 q sz := by
  rcases hsz with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · have h0 := hB 0 (by omega)
    simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
    simp only [loadBytes, h0]
  · have k0 := hB 0 (by omega)
    have k1 := hB 1 (by omega)
    have k2 := hB 2 (by omega)
    have k3 := hB 3 (by omega)
    have k4 := hB 4 (by omega)
    have k5 := hB 5 (by omega)
    have k6 := hB 6 (by omega)
    have k7 := hB 7 (by omega)
    simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at k0
    change m2 (q + 1) = m1 (q + 1) at k1
    change m2 (q + 2) = m1 (q + 2) at k2
    change m2 (q + 3) = m1 (q + 3) at k3
    change m2 (q + 4) = m1 (q + 4) at k4
    change m2 (q + 5) = m1 (q + 5) at k5
    change m2 (q + 6) = m1 (q + 6) at k6
    change m2 (q + 7) = m1 (q + 7) at k7
    simp only [loadBytes, k0, k1, k2, k3, k4, k5, k6, k7]

private theorem load_keeps {m1 m2 : UInt64 → UInt8} {dst q : UInt64} {w n : Nat} {sz : MemSize}
    (hK : KeepsOutside m1 m2 dst w) (hNW : q.toNat + n < 2 ^ 64)
    (hD : dst.toNat + w ≤ q.toNat ∨ q.toNat + n ≤ dst.toNat)
    (hsz : (sz = .b1 ∧ 1 ≤ n) ∨ (sz = .b8 ∧ 8 ≤ n)) :
    loadBytes m2 q sz = loadBytes m1 q sz := by
  refine load_eq_of_bytes (fun i hi => hK _ ?_) hsz
  have hi' : (UInt64.ofNat i).toNat = i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hi', Nat.mod_eq_of_lt (by omega)]
  omega

/-- A safe write keeps every serialized header and the count in `stackCell`. -/
theorem hostWrite_preserves {layout : DataLenLayout} {m1 m2 : UInt64 → UInt8} {dst : UInt64} {w : Nat}
    (hW : HostWriteSafe layout m1 dst w) (hK : KeepsOutside m1 m2 dst w) :
    layout.HeadersAgree m1 m2 ∧ loadBytes m2 stackCell .b8 = loadBytes m1 stackCell .b8 := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hCell : stackCell.toNat = 0x20003FFF8 := by decide
  have hInGe := layout.hInputGe
  have hInNW := layout.hInputNW
  have hIxGe := layout.hIxGe
  have hIxNW := layout.hIxNW
  have hSub := layout.ixBase_sub_toNat
  have hDisj : (dst.toNat + w ≤ layout.inputBase.toNat ∨ layout.inputBase.toNat + 8 ≤ dst.toNat) ∧
      (dst.toNat + w ≤ layout.ixBase.toNat - 8 ∨ layout.ixBase.toNat - 8 + 8 ≤ dst.toNat) ∧
      (∀ s ∈ layout.slots,
        (dst.toNat + w ≤ s.basePtr.toNat + 80 ∨ s.basePtr.toNat + 80 + 8 ≤ dst.toNat) ∧
        (dst.toNat + w ≤ s.basePtr.toNat ∨ s.basePtr.toNat + 1 ≤ dst.toNat)) ∧
      (dst.toNat + w ≤ stackCell.toNat ∨ stackCell.toNat + 8 ≤ dst.toNat) := by
    rcases hW with hB | ⟨s, hs, hLo, hHi, hLe⟩
    · refine ⟨Or.inl (by omega), Or.inl (by omega), fun s _ => ?_, Or.inl hB⟩
      have := s.hGeLo
      exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
    · have hDp := s.dataPtr_toNat
      have hAbove := layout.hInputDisj s hs
      have hBelow := layout.hIxDisj s hs
      have hGe := s.hGeLo
      refine ⟨Or.inr (by omega), Or.inl (by omega), fun s' hs' => ?_, Or.inr (by omega)⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
      by_cases hEq : j = i
      · subst hEq
        exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
      · have hD := layout.hDisjSlots j i layout.slots[j] layout.slots[i]
          (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hi) hEq
        rcases hD with hD | hD
        · exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
        · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  rcases hDisj with ⟨hIn, hIx, hSlots, hC⟩
  refine ⟨⟨fun s hs => ?_, load_keeps (n := 8) hK (by omega) hIn (Or.inr ⟨rfl, by decide⟩),
    load_keeps (n := 8) hK (by rw [hSub]; omega) (by rw [hSub]; exact hIx) (Or.inr ⟨rfl, by decide⟩)⟩, ?_⟩
  · have hNW := s.hNoWrap
    have h80 : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
      rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    exact ⟨load_keeps (n := 8) hK (by rw [h80]; omega) (by rw [h80]; exact (hSlots s hs).1) (Or.inr ⟨rfl, by decide⟩),
      load_keeps (n := 1) hK (by omega) (hSlots s hs).2 (Or.inl ⟨rfl, by decide⟩)⟩
  · exact load_keeps (n := 8) hK (by omega) hC (Or.inr ⟨rfl, by decide⟩)

/-! ### 3. Effects of the three host calls -/

private theorem memcpy_loop_keeps (dst src len : UInt64) (hNW : dst.toNat + len.toNat < 2 ^ 64) :
    ∀ (n : Nat) (s : SvmState), n ≤ len.toNat →
      (sysMemcpy.loop dst src len n s).cpiHandler = s.cpiHandler ∧
      KeepsOutside s.mem (sysMemcpy.loop dst src len n s).mem dst len.toNat := by
  intro n
  induction n with
  | zero =>
    intro s _
    exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro s hn
    rw [sysMemcpy.loop]
    obtain ⟨hH, hK⟩ := ih (s.writeU8 (dst + (len.toNat - (n + 1)).toUInt64)
      (s.readU8 (src + (len.toNat - (n + 1)).toUInt64))) (by omega)
    refine ⟨hH, fun a ha => ?_⟩
    rw [hK a ha]
    simp only [SvmState.writeU8]
    have hNe : (a == dst + (len.toNat - (n + 1)).toUInt64) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro hEq
      apply outside_offset hNW ha
      rw [hEq]
      have hOff : ((len.toNat - (n + 1)).toUInt64).toNat = len.toNat - (n + 1) := by
        change (UInt64.ofNat (len.toNat - (n + 1))).toNat = _
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := dst.toNat_lt; omega)]
      rw [UInt64.add_comm, UInt64.add_sub_cancel, hOff]
      omega
    simp [hNe]

private theorem writeU8_keeps (s : SvmState) (dst p : UInt64) (v : UInt8) (w k : Nat)
    (hNW : dst.toNat + w < 2 ^ 64) (hp : p = dst + UInt64.ofNat k) (hk : k < w) :
    KeepsOutside s.mem (s.writeU8 p v).mem dst w := by
  intro a ha
  simp only [SvmState.writeU8]
  have hNe : (a == p) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro hEq
    have := congrArg UInt64.toNat hEq
    rw [hp, UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  simp [hNe]

private theorem KeepsOutside.trans {m1 m2 m3 : UInt64 → UInt8} {dst : UInt64} {w : Nat}
    (h1 : KeepsOutside m1 m2 dst w) (h2 : KeepsOutside m2 m3 dst w) : KeepsOutside m1 m3 dst w :=
  fun a ha => (h2 a ha).trans (h1 a ha)

private theorem writeU16_keeps (s : SvmState) (dst p : UInt64) (v : UInt16) (k : Nat)
    (hNW : dst.toNat + 4 < 2 ^ 64) (hp : p = dst + UInt64.ofNat k) (hk : k + 2 ≤ 4) :
    KeepsOutside s.mem (s.writeU16 p v).mem dst 4 := by
  unfold SvmState.writeU16
  refine KeepsOutside.trans (writeU8_keeps s dst p v.toUInt8 4 k hNW hp (by omega)) ?_
  refine writeU8_keeps _ dst (p + 1) (v >>> 8).toUInt8 4 (k + 1) hNW ?_ (by omega)
  rw [hp, UInt64.add_assoc, UInt64.ofNat_add]
  rfl

private theorem writeU32_keeps (s : SvmState) (dst : UInt64) (v : UInt32)
    (hNW : dst.toNat + 4 < 2 ^ 64) :
    KeepsOutside s.mem (s.writeU32 dst v).mem dst 4 := by
  unfold SvmState.writeU32
  refine KeepsOutside.trans (writeU16_keeps s dst dst v.toUInt16 0 hNW (by simp) (by decide)) ?_
  exact writeU16_keeps _ dst (dst + 2) (v >>> 16).toUInt16 2 hNW rfl (by decide)

/-- An accepted copy, fill or compare keeps the headers, the buffer count and the CPI handler. -/
theorem memOp_syscall_preserves {layout : DataLenLayout} {env : DataLenEnv}
    {st : IRState} {sym : String} {args : Array VReg} {rv : UInt64}
    {mem' : UInt64 → UInt8} {md md' : SvmMeta}
    (hEnv : DataLenEnvHolds layout env st)
    (hCall : solanaSyscallSem.call sym (evalCallArgs st args) st.mem md = some (rv, mem', md'))
    (hChk : checkMemOpSyscall env sym args = true) :
    (layout.HeadersAgree st.mem mem' ∧ loadBytes mem' stackCell .b8 = loadBytes st.mem stackCell .b8) ∧ md'.cpiHandler = md.cpiHandler := by
  rcases checkMemOpSyscall_sound hEnv hChk with ⟨rfl, h, hD, hS⟩ | ⟨rfl, h, hD⟩ | ⟨rfl, h, _, _, hR⟩
  · have h0 : 0 < args.size := by omega
    have h1 : 1 < args.size := by omega
    change (match sysMemcpy (evalCallArgs st args).1 (evalCallArgs st args).2.1
        (evalCallArgs st args).2.2.1 (SvmState.ofMemMeta st.mem md) with
      | .ok () s' => some (0, s'.mem, s'.toMeta) | .err _ _ => none) = some (rv, mem', md') at hCall
    simp only [evalCallArgs, h0, h1, h, ↓reduceDIte] at hCall
    cases hS : sysMemcpy (st.vregs args[0]) (st.vregs args[1]) (st.vregs args[2])
        (SvmState.ofMemMeta st.mem md) with
    | err _ _ =>
      rw [hS] at hCall
      cases hCall
    | ok u s' =>
      rw [hS] at hCall
      simp only [Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨_, rfl, rfl⟩
      rw [sysMemcpy_eq_loop] at hS
      split at hS
      · cases hS
      · cases hS
        obtain ⟨hH, hK⟩ := memcpy_loop_keeps (st.vregs args[0]) (st.vregs args[1]) (st.vregs args[2])
          hD.1 (st.vregs args[2]).toNat (SvmState.ofMemMeta st.mem md) (Nat.le_refl _)
        exact ⟨hostWrite_preserves hD.writable hK, hH⟩
  · have h0 : 0 < args.size := by omega
    have h1 : 1 < args.size := by omega
    change (match sysMemset (evalCallArgs st args).1 (evalCallArgs st args).2.1
        (evalCallArgs st args).2.2.1 (SvmState.ofMemMeta st.mem md) with
      | .ok () s' => some (0, s'.mem, s'.toMeta) | .err _ _ => none) = some (rv, mem', md') at hCall
    simp only [evalCallArgs, h0, h1, h, ↓reduceDIte] at hCall
    cases hS : sysMemset (st.vregs args[0]) (st.vregs args[1]) (st.vregs args[2])
        (SvmState.ofMemMeta st.mem md) with
    | err _ _ =>
      rw [hS] at hCall
      cases hCall
    | ok u s' =>
      rw [hS] at hCall
      simp only [Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨_, rfl, rfl⟩
      unfold sysMemset at hS
      split at hS
      · cases hS
      · cases hS
        refine ⟨hostWrite_preserves hD.writable (fun a ha => ?_), rfl⟩
        simp only [memFillBytes, outside_offset hD.1 ha, ↓reduceIte]
        rfl
  · have h0 : 0 < args.size := by omega
    have h1 : 1 < args.size := by omega
    have h2 : 2 < args.size := by omega
    change (match sysMemcmp (evalCallArgs st args).1 (evalCallArgs st args).2.1
        (evalCallArgs st args).2.2.1 (evalCallArgs st args).2.2.2.1
        (SvmState.ofMemMeta st.mem md) with
      | .ok () s' => some (0, s'.mem, s'.toMeta) | .err _ _ => none) = some (rv, mem', md') at hCall
    simp only [evalCallArgs, h0, h1, h2, h, ↓reduceDIte] at hCall
    cases hS : sysMemcmp (st.vregs args[0]) (st.vregs args[1]) (st.vregs args[2])
        (st.vregs args[3]) (SvmState.ofMemMeta st.mem md) with
    | err _ _ =>
      rw [hS] at hCall
      cases hCall
    | ok u s' =>
      rw [hS] at hCall
      simp only [Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨_, rfl, rfl⟩
      unfold sysMemcmp at hS
      split at hS
      · cases hS
      · cases hS
        exact ⟨hostWrite_preserves hR.writable (writeU32_keeps _ _ _ hR.1), rfl⟩

/-- An accepted copy, fill or compare statement satisfies the access predicate. -/
theorem MemOpSafe.access {layout : DataLenLayout} {st : IRState} {dst? : Option VReg}
    {sym : String} {args : Array VReg} (hSafe : MemOpSafe layout st sym args) :
    StmtAccessInBounds (layout.liveRegions st.mem) st (.syscall dst? sym args) := by
  rcases hSafe with ⟨rfl, h, h0, h1⟩ | ⟨rfl, h, h0⟩ | ⟨rfl, h, h0, h1, h3⟩
  · simp only [StmtAccessInBounds,
      show isMemReadSyscall "sol_memcpy_" = false from rfl,
      show isStackOutSyscall "sol_memcpy_" = false from rfl, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    exact ⟨h, h0.2.1, h1.2.1⟩
  · simp only [StmtAccessInBounds,
      show isMemReadSyscall "sol_memset_" = false from rfl,
      show isStackOutSyscall "sol_memset_" = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show ("sol_memset_" == "sol_memcpy_") = false from rfl, beq_self_eq_true]
    exact ⟨h, h0.2.1⟩
  · simp only [StmtAccessInBounds,
      show isMemReadSyscall "sol_memcmp_" = false from rfl,
      show isStackOutSyscall "sol_memcmp_" = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show ("sol_memcmp_" == "sol_memcpy_") = false from rfl,
      show ("sol_memcmp_" == "sol_memset_") = false from rfl, beq_self_eq_true]
    exact ⟨h, h0.2.1, h1.2.1, h3.2.1⟩

end LeanSVM.Compiler.DataLenBounds
