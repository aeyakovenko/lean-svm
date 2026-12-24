/-
  LeanSVM.Compiler.DataLenBoundsIxSound
  Soundness for certificates that take the instruction-data pointer as second entry argument
  (r2, SIMD-0321), and the instruction-data bound itself (`aeyakovenko/lean-svm#136`).

  `StmtAccessInBounds` speaks about account regions only.  `checkDataLenBounds_ix_loads` adds that
  every load is entirely below the `ix_len` field, or inside `[ix_len field, ixBase + ix_len)`.
-/
import LeanSVM.Compiler.DataLenBoundsSound

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. Two-argument (SIMD-0321) entry -/

/-- `initCursor` with the instruction-data pointer as second entry argument. -/
def initCursorIx (p : Program) (x : Input) (ixPtr : UInt64) (blk : Block) : IRCursor :=
  { initCursor p x blk with
    st := initFuncIRState p.entry [x.ptr, ixPtr] x.initMem x.initStackSp x.rodataBase p.rodata }

private theorem entry_cursorInv_ix {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {noCpi : Bool}
    (hProg : checkDataLenBounds cert prog = true)
    (hIxAbi : usesIxParam cert = true)
    (hValid : ValidDataLenMemState cert layout prog x)
    (hNoCpi : noCpi = true → funcHasNoCpi prog.entry = true)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0) :
    CursorInv cert layout prog x.hostState noCpi cert.entry
      (initCursorIx prog x layout.ixBase b0) := by
  have hProg' := hProg
  simp only [checkDataLenBounds, Bool.and_eq_true] at hProg'
  exact entry_cursorInv_of_env hProg hValid
    (entry_init_env_holds_ix hProg'.1.1 hIxAbi hValid) hNoCpi hBlk0

/-- `checkDataLenBounds_sound` for a certificate using the instruction-data argument.  The entry
    state passes `layout.ixBase` in r2. -/
theorem checkDataLenBounds_sound_ix {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {c : IRCursor}
    (hProg : checkDataLenBounds cert prog = true)
    (hIxAbi : usesIxParam cert = true)
    (hValid : ValidDataLenMemState cert layout prog x)
    (hCpi : CpiHostBounded layout x.hostState)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0)
    (hReach : IRReachWithCalls prog (initCursorIx prog x layout.ixBase b0) c) :
    (∃ env, DataLenEnvHolds layout env c.st) ∧
    (∀ s rest, c.stmts = s :: rest → StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s) := by
  have hInv0 := entry_cursorInv_ix (noCpi := false) hProg hIxAbi hValid (fun h => by cases h) hBlk0
  obtain ⟨_, hInvC⟩ :=
    reachWithCalls_preserves_cursorInv hProg hValid.hMinSlots hReach (Or.inr hCpi) hInv0
  exact conclude_sound hInvC

/-- CPI-free form of `checkDataLenBounds_sound_ix`. -/
theorem checkDataLenBounds_sound_ix_no_cpi {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {c : IRCursor}
    (hProg : checkDataLenBounds cert prog = true)
    (hIxAbi : usesIxParam cert = true)
    (hValid : ValidDataLenMemState cert layout prog x)
    (hNoCpi : funcHasNoCpi prog.entry = true)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0)
    (hReach : IRReachWithCalls prog (initCursorIx prog x layout.ixBase b0) c) :
    (∃ env, DataLenEnvHolds layout env c.st) ∧
    (∀ s rest, c.stmts = s :: rest → StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s) := by
  have hInv0 := entry_cursorInv_ix (noCpi := true) hProg hIxAbi hValid (fun _ => hNoCpi) hBlk0
  obtain ⟨_, hInvC⟩ :=
    reachWithCalls_preserves_cursorInv hProg hValid.hMinSlots hReach (Or.inl rfl) hInv0
  exact conclude_sound hInvC

/-! ### 2. Instruction-data bounds -/

/-- `[addr, addr + w)` lies in the serialized instruction data, including its `ix_len` field. -/
def IxAccessInBounds (layout : DataLenLayout) (addr : Ptr) (w : Nat) : Prop :=
  layout.ixBase.toNat - 8 ≤ addr.toNat ∧ addr.toNat + w ≤ layout.ixBase.toNat + layout.ixLen

/-- `[addr, addr + w)` lies in the 32-byte `program_id` that follows the instruction data. -/
def ProgramIdAccessInBounds (layout : DataLenLayout) (addr : Ptr) (w : Nat) : Prop :=
  layout.ixBase.toNat + layout.ixLen ≤ addr.toNat ∧
    addr.toNat + w ≤ layout.ixBase.toNat + layout.ixLen + 32

/-- An access the checker accepts through an instruction-data pointer stays inside `ix`. -/
theorem checkMemAccess_ix_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {isWrite : Bool} {base : VReg} {off : Int16} {w : Nat} {o : Int}
    (hEnv : DataLenEnvHolds layout env st)
    (hKind : env.getReg base = .ixData o)
    (hChk : checkMemAccess env isWrite (env.getReg base) off.toInt w = true) :
    IxAccessInBounds layout (st.vregs base + signExt16 off) w := by
  have hb := hEnv.hRegs base
  rw [hKind] at hb hChk
  rcases hb with ⟨hLo, hHi, hVNat⟩
  have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
  have hoLe : off.toInt < 32768 := Int16.toInt_lt off
  have hIxNW := layout.hIxNW
  have hIxGe := layout.hIxGe
  have hM : maxTrackedIxOff.toNat = 1280 := rfl
  have hMin := hEnv.hIxMin
  simp only [checkMemAccess, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hChk
  have hR := hChk.2
  have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
  unfold IxAccessInBounds
  omega

private theorem below_ix_of_slot {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {env : DataLenEnv} {isWrite : Bool} {slot w : Nat} {disp : Int} {s : SlotLayout}
    {addr : Ptr} (hLive : layout.LiveBoundsIntact mem)
    (hs : layout.slots[slot]? = some s) (hMin : env.getMinLen slot ≤ s.curDataLen mem)
    (hAddr : (addr.toNat : Int) = (s.basePtr.toNat : Int) + disp)
    (hChk : checkSlotBaseAccess env isWrite slot disp w = true) :
    addr.toNat + w ≤ layout.ixBase.toNat - 8 := by
  have hMem := List.mem_of_getElem? hs
  have hLe := hLive s hMem
  have hD := layout.hIxDisj s hMem
  have hEnd : disp + (w : Int) ≤ 88 + (s.reserved : Int) := by
    unfold checkSlotBaseAccess at hChk
    cases isWrite
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
    all_goals rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
    all_goals omega
  omega

/-- Every access the checker accepts is entirely below the instruction data (the `ix_len` field
    and what follows), entirely inside `ix_len` plus `ix`, or inside `program_id`. -/
theorem checkMemAccess_ix_dichotomy {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {isWrite : Bool} {base : VReg} {off : Int16} {w : Nat}
    (hw : w ≤ 1024) (hEnv : DataLenEnvHolds layout env st)
    (hFold : env.getReg base = .inputPtr → (off.toInt = 0 ∧ w = 8) ∨ 0 < layout.slots.length)
    (hChk : checkMemAccess env isWrite (env.getReg base) off.toInt w = true) :
    (st.vregs base + signExt16 off).toNat + w ≤ layout.ixBase.toNat - 8 ∨
      IxAccessInBounds layout (st.vregs base + signExt16 off) w ∨
      ProgramIdAccessInBounds layout (st.vregs base + signExt16 off) w := by
  have hb := hEnv.hRegs base
  have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
  have hoLe : off.toInt < 32768 := Int16.toInt_lt off
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hInGe := layout.hInputGe
  have hInNW := layout.hInputNW
  have hIxGe := layout.hIxGe
  cases hk : env.getReg base with
  | ixData o => exact Or.inr (Or.inl (checkMemAccess_ix_sound hEnv hk hChk))
  | ixRoom n =>
    refine Or.inr (Or.inl ?_)
    rw [hk] at hb hChk
    rcases hb with ⟨hLo, hHi⟩
    simp only [checkMemAccess, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    rcases hChk with ⟨_, h1, h2⟩
    have hNW := layout.hProgNW
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    unfold IxAccessInBounds
    omega
  | progId =>
    refine Or.inr (Or.inr ?_)
    rw [hk] at hb hChk
    change (st.vregs base).toNat = layout.ixBase.toNat + layout.ixLen at hb
    simp only [checkMemAccess, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    rcases hChk with ⟨_, h1, h2⟩
    have hNW := layout.hProgNW
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    unfold ProgramIdAccessInBounds
    omega
  | inputPtr =>
    refine Or.inl ?_
    have hF := hFold hk
    rw [hk] at hb hChk
    have hVNat : (st.vregs base).toNat = layout.inputBase.toNat := congrArg UInt64.toNat hb
    simp only [checkMemAccess, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hChk
    by_cases h0 : off.toInt = 0 ∧ w = 8
    · have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
      omega
    · have hPos : 0 < layout.slots.length := hF.resolve_left h0
      have hs : layout.slots[0]? = some layout.slots[0] := List.getElem?_eq_getElem hPos
      have hbN : (layout.slots[0]).basePtr.toNat = layout.inputBase.toNat + 8 := by
        rw [layout.hSlot0 _ hs, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hNW := (layout.slots[0]).hNoWrap
      have hM : maxTrackedDataOff.toNat = 10485760 := rfl
      rcases hChk with ⟨_, hd⟩ | ⟨_, hSlot⟩
      · exact absurd hd h0
      have hDisp : 8 ≤ off.toInt := by
        unfold checkSlotBaseAccess at hSlot
        cases isWrite
        all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
          decide_eq_true_eq] at hSlot
        all_goals rcases hSlot with ⟨_, _⟩ | ⟨_, _⟩
        all_goals omega
      have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
      exact below_ix_of_slot hEnv.hLive hs (hEnv.hMinLen 0 _ hs) (by omega) hSlot
  | slotBase slot =>
    refine Or.inl ?_
    rw [hk] at hb hChk
    rcases hb with ⟨s, hs, hEq⟩
    have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hEq
    have hNW := s.hNoWrap
    have hM : maxTrackedDataOff.toNat = 10485760 := rfl
    simp only [checkMemAccess] at hChk
    have hOffGe : 0 ≤ off.toInt := by
      unfold checkSlotBaseAccess at hChk
      cases isWrite
      all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
      all_goals rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    exact below_ix_of_slot hEnv.hLive hs (hEnv.hMinLen slot s hs) (by omega) hChk
  | slotData slot off0 =>
    refine Or.inl ?_
    rw [hk] at hb hChk
    rcases hb with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
    have hNW := s.hNoWrap
    have hMin := hEnv.hMinLen slot s hs
    have hMem := List.mem_of_getElem? hs
    have hLe := hEnv.hLive s hMem
    have hD := layout.hIxDisj s hMem
    have hM : maxTrackedDataOff.toNat = 10485760 := rfl
    simp only [checkMemAccess] at hChk
    have hEff : -88 ≤ off0 + off.toInt ∧ off0 + off.toInt + (w : Int) ≤ (s.reserved : Int) := by
      cases isWrite
      all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
      all_goals rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    omega
  | stackPtr =>
    refine Or.inl ?_
    rw [hk] at hb hChk
    rcases hb with ⟨hLo, hHi⟩
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    omega
  | rodataPtr =>
    refine Or.inl ?_
    rw [hk] at hb hChk
    simp only [PtrKindHolds] at hb
    simp only [checkMemAccess, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    rcases hChk with ⟨_, h1, h2⟩
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    omega
  | slotDataLen _ | slotStrideUnaligned _ | slotStride _ | constVal _ | cmpLen _ _ _ | unknown
  | ixLen | numAccs | atMost _ | slotDataTo _ _ =>
    rw [hk] at hChk
    simp [checkMemAccess] at hChk

/-- A header read through a walk slot is below the instruction data. -/
private theorem walkReadOk_below_ix {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {base : VReg} {off : Int16} {w : Nat} (hEnv : DataLenEnvHolds layout env st)
    (h : walkReadOk env base off.toInt w = true) :
    (st.vregs base + signExt16 off).toNat + w ≤ layout.ixBase.toNat - 8 := by
  unfold walkReadOk at h
  split at h
  · rename_i r hw
    rcases walkGet_sound hEnv.hWalk hw with ⟨_, _, s, hs, hv⟩
    simp only [decide_eq_true_eq] at h
    have hNW := s.hNoWrap
    have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hv
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    have hD := layout.hIxDisj s (List.mem_of_getElem? hs)
    omega
  · rename_i hw
    rcases walkGet_sound hEnv.hWalk hw with ⟨s, hMem, hv⟩
    simp only [decide_eq_true_eq] at h
    have hNW := s.hNoWrap
    have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hv
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    have hD := layout.hIxDisj s hMem
    omega
  · cases h

/-- At any cursor satisfying `CursorInv`, the next load is below the instruction data, inside it,
    or inside `program_id`. -/
theorem cursorInv_load_ix {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {noCpi : Bool} {fcert : FuncDataLenCert}
    {c : IRCursor} {sz : MemSize} {d base : VReg} {off : Int16} {rest : List Stmt}
    (hMinSlots : cert.minSlots ≤ layout.slots.length)
    (hInv : CursorInv cert layout prog h0 noCpi fcert c)
    (hStmts : c.stmts = .load sz d base off :: rest) :
    (c.st.vregs base + signExt16 off).toNat + rodataStride sz ≤ layout.ixBase.toNat - 8 ∨
      IxAccessInBounds layout (c.st.vregs base + signExt16 off) (rodataStride sz) ∨
      ProgramIdAccessInBounds layout (c.st.vregs base + signExt16 off) (rodataStride sz) := by
  rcases hInv with ⟨_, _, _, _, env, _, _, _, hChk, _, hEnv, _, _, _⟩
  rw [hStmts] at hChk
  simp only [checkAndStepStmts] at hChk
  cases hOne : checkAndStepStmt cert.minSlots fcert.rank prog.helpers.toList cert.helpers env
      (.load sz d base off) with
  | none => simp [hOne] at hChk
  | some env1 =>
    obtain ⟨env2, hCore, _⟩ := Option.map_eq_some_iff.mp hOne
    simp only [checkAndStepStmtCore] at hCore
    split at hCore
    · cases hCore
    rename_i hOk
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true] at hOk
    rcases hOk with ⟨hMa, hF⟩ | hWalk
    · have ⟨_, hEnv', hMa', hSame⟩ := checkMemAccess_worst hEnv hMa
      refine checkMemAccess_ix_dichotomy (Nat.le_trans (rodataStride_le_8 sz) (by decide)) hEnv'
        (fun hk => ?_) hMa'
      have hE := hSame hk
      rw [hE] at hk
      rw [hk] at hF
      simp only [foldedBaseOk, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hF
      rcases hF with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.lt_of_lt_of_le h hMinSlots)
    · exact Or.inl (walkReadOk_below_ix hEnv hWalk)

/-- Instruction-data safety for the one-argument entry: every load at every reachable cursor is
    below the instruction data, inside `ix_len` plus `ix`, or inside `program_id`. -/
theorem checkDataLenBounds_ix_loads {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {c : IRCursor}
    {sz : MemSize} {d base : VReg} {off : Int16} {rest : List Stmt}
    (hProg : checkDataLenBounds cert prog = true)
    (hValid : ValidDataLenEntryState cert layout prog x)
    (hCpi : CpiHostBounded layout x.hostState)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0)
    (hReach : IRReachWithCalls prog (initCursor prog x b0) c)
    (hStmts : c.stmts = .load sz d base off :: rest) :
    (c.st.vregs base + signExt16 off).toNat + rodataStride sz ≤ layout.ixBase.toNat - 8 ∨
      IxAccessInBounds layout (c.st.vregs base + signExt16 off) (rodataStride sz) ∨
      ProgramIdAccessInBounds layout (c.st.vregs base + signExt16 off) (rodataStride sz) := by
  have hProg' := hProg
  simp only [checkDataLenBounds, Bool.and_eq_true] at hProg'
  have hInv0 := entry_cursorInv_of_env (noCpi := false) hProg hValid.toValidDataLenMemState
    (entry_init_env_holds hProg'.1.1 hValid) (fun h => by cases h) hBlk0
  obtain ⟨_, h1 | ⟨_, h1⟩⟩ :=
    reachWithCalls_preserves_cursorInv hProg hValid.hMinSlots hReach (Or.inr hCpi) hInv0
  · exact cursorInv_load_ix hValid.hMinSlots h1 hStmts
  · exact cursorInv_load_ix hValid.hMinSlots h1 hStmts

/-- `checkDataLenBounds_ix_loads` for the two-argument (SIMD-0321) entry. -/
theorem checkDataLenBounds_ix_loads_ix {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {c : IRCursor}
    {sz : MemSize} {d base : VReg} {off : Int16} {rest : List Stmt}
    (hProg : checkDataLenBounds cert prog = true)
    (hIxAbi : usesIxParam cert = true)
    (hValid : ValidDataLenMemState cert layout prog x)
    (hCpi : CpiHostBounded layout x.hostState)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0)
    (hReach : IRReachWithCalls prog (initCursorIx prog x layout.ixBase b0) c)
    (hStmts : c.stmts = .load sz d base off :: rest) :
    (c.st.vregs base + signExt16 off).toNat + rodataStride sz ≤ layout.ixBase.toNat - 8 ∨
      IxAccessInBounds layout (c.st.vregs base + signExt16 off) (rodataStride sz) ∨
      ProgramIdAccessInBounds layout (c.st.vregs base + signExt16 off) (rodataStride sz) := by
  have hInv0 := entry_cursorInv_ix (noCpi := false) hProg hIxAbi hValid (fun h => by cases h) hBlk0
  obtain ⟨_, h1 | ⟨_, h1⟩⟩ :=
    reachWithCalls_preserves_cursorInv hProg hValid.hMinSlots hReach (Or.inr hCpi) hInv0
  · exact cursorInv_load_ix hValid.hMinSlots h1 hStmts
  · exact cursorInv_load_ix hValid.hMinSlots h1 hStmts

end LeanSVM.Compiler.DataLenBounds

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.DataLenBounds"
