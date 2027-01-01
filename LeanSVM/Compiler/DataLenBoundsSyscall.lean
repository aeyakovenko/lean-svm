/-
  LeanSVM.Compiler.DataLenBoundsSyscall
  Syscall memory/header/handler preservation lemmas (`sol_log_64_`, `sol_log_compute_units_`,
  `sol_log_`, `sol_set_return_data`, `sol_get_clock_sysvar`, `sol_get_rent_sysvar`,
  `sol_invoke_signed_c`) and dynamic terminator branch-refinement soundness (`refineTerm_jump`)
  for `checkDataLenBounds` (`aeyakovenko/lean-svm#136`).
-/
import LeanSVM.Compiler.DataLenBoundsWalkSound

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. Syscall Header-Agreement & Handler-Preservation Lemmas -/

private theorem writeU8_mem_above {s : SvmState} {base p : UInt64} {v : UInt8}
    (hP : base.toNat + 1 ≤ p.toNat) : (s.writeU8 base v).mem p = s.mem p := by
  simp only [SvmState.writeU8]
  have hNe : (p == base) = false := beq_eq_false_iff_ne.mpr (by
    intro heq
    subst heq
    omega)
  simp [hNe]

private theorem writeU16_mem_above {s : SvmState} {base p : UInt64} {v : UInt16}
    (hP : base.toNat + 2 ≤ p.toNat) : (s.writeU16 base v).mem p = s.mem p := by
  have hLt := p.toNat_lt
  have h1 : (base + 1).toNat + 1 ≤ p.toNat := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  unfold SvmState.writeU16
  rw [writeU8_mem_above h1, writeU8_mem_above (by omega)]

private theorem writeU32_mem_above {s : SvmState} {base p : UInt64} {v : UInt32}
    (hP : base.toNat + 4 ≤ p.toNat) : (s.writeU32 base v).mem p = s.mem p := by
  have hLt := p.toNat_lt
  have h2 : (base + 2).toNat + 2 ≤ p.toNat := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  unfold SvmState.writeU32
  rw [writeU16_mem_above h2, writeU16_mem_above (by omega)]

private theorem writeU64_mem_above {s : SvmState} {base v p : UInt64}
    (hP : base.toNat + 8 ≤ p.toNat) : (s.writeU64 base v).mem p = s.mem p := by
  have hLt := p.toNat_lt
  have h4 : (base + 4).toNat + 4 ≤ p.toNat := by
    rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  unfold SvmState.writeU64
  rw [writeU32_mem_above h4, writeU32_mem_above (by omega)]

private theorem writeBytes_mem_above {s : SvmState} {base p : UInt64} {bs : List UInt8}
    (hP : base.toNat + bs.length ≤ p.toNat) : (s.writeBytes base bs).mem p = s.mem p := by
  induction bs generalizing s base with
  | nil => rfl
  | cons b rest ih =>
    simp only [SvmState.writeBytes, List.length_cons] at hP ⊢
    have hLt := p.toNat_lt
    have h1 : (base + 1).toNat + rest.length ≤ p.toNat := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ih h1]
    exact writeU8_mem_above (by omega)

private theorem writeBytes_cpiHandler {s : SvmState} {base : UInt64} {bs : List UInt8} :
    (s.writeBytes base bs).cpiHandler = s.cpiHandler := by
  induction bs generalizing s base with
  | nil => rfl
  | cons b rest ih => exact ih

/-- Two memories agree on the count in `stackCell`, when no frame reaches it. -/
def CellKept (layout : DataLenLayout) (m1 m2 : UInt64 → UInt8) : Prop :=
  layout.stackTop ≤ stackCell.toNat → loadBytes m2 stackCell .b8 = loadBytes m1 stackCell .b8

private theorem word_of_mem_eq_above {m1 m2 : UInt64 → UInt8} {lo : Nat}
    (hEq : ∀ p : UInt64, lo ≤ p.toNat → m2 p = m1 p) (q : UInt64) (hq : lo ≤ q.toNat)
    (hqNW : q.toNat + 8 < 2 ^ 64) : loadBytes m2 q .b8 = loadBytes m1 q .b8 := by
  have hB : ∀ (k : UInt64), k.toNat < 8 → m2 (q + k) = m1 (q + k) := by
    intro k hk
    apply hEq
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have h0b : m2 q = m1 q := by simpa using hB 0 (by decide)
  simp only [loadBytes, h0b, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
    hB 4 (by decide), hB 5 (by decide), hB 6 (by decide), hB 7 (by decide)]

/-- A change below `hi` only, with `hi` below the input region and the cell. -/
private theorem agree_of_mem_eq_above {layout : DataLenLayout} {m1 m2 : UInt64 → UInt8} {hi : Nat}
    (hAccHi : hi ≤ ACC_MEM_LO.toNat) (hCellHi : layout.stackTop ≤ stackCell.toNat → hi ≤ stackCell.toNat)
    (hEq : ∀ p : UInt64, hi ≤ p.toNat → m2 p = m1 p) :
    layout.HeadersAgree m1 m2 ∧ CellKept layout m1 m2 := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hWord := word_of_mem_eq_above hEq
  refine ⟨?_, fun hTop => hWord _ (hCellHi hTop) (by decide)⟩
  have hInGe := layout.hInputGe
  have hInNW := layout.hInputNW
  have hIxGe := layout.hIxGe
  have hIxNW := layout.hIxNW
  have hSub := layout.ixBase_sub_toNat
  refine ⟨fun s _ => ?_, hWord _ (by omega) (by omega), hWord _ (by omega) (by omega)⟩
  have hGe := s.hGeLo
  have hNW := s.hNoWrap
  have hAddr : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
    rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨hWord _ (by omega) (by omega), ?_⟩
  have h0 : m2 s.basePtr = m1 s.basePtr := hEq _ (by omega)
  simp only [loadBytes, h0]

/-- What an accepted `isStackOutSyscall` writes ends below the input region and the cell. -/
theorem stackOut_end {layout : DataLenLayout} {mem : UInt64 → UInt8} {v : UInt64} {sym : String}
    {k : PtrKind} (hk : PtrKindHolds layout mem v k) (hOk : stackOutOk sym k = true) :
    v.toNat + stackOutLen sym ≤ ACC_MEM_LO.toNat ∧
      (layout.stackTop ≤ stackCell.toNat → v.toNat + stackOutLen sym ≤ stackCell.toNat) := by
  have hLen : stackOutLen sym ≤ 40 := by
    unfold stackOutLen
    split
    all_goals decide
  have hTop := layout.hStackTop
  have hCell : stackCell.toNat = 0x20003FFF8 := by decide
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  cases k with
  | stackPtr =>
    have hHi := hk.2
    omega
  | stackBuf room =>
    change v.toNat + room ≤ stackCell.toNat at hk
    have hRoom := of_decide_eq_true hOk
    omega
  | _ => cases hOk

/-- Non-CPI syscalls (`isPureSyscall`, `isMemReadSyscall`, stack-targeted `isStackOutSyscall`)
    preserve `layout.HeadersAgree st.mem mem'`, the count in `stackCell` and `md.cpiHandler`. -/
theorem syscall_non_cpi_preserves {layout : DataLenLayout} {env : DataLenEnv}
    {st : IRState} {sym : String} {args : Array VReg} {rv : UInt64}
    {mem' : UInt64 → UInt8} {md md' : SvmMeta}
    (hEnv : DataLenEnvHolds layout env st)
    (hCall : solanaSyscallSem.call sym (evalCallArgs st args) st.mem md = some (rv, mem', md'))
    (hOk : isPureSyscall sym = true ∨ isMemReadSyscall sym = true ∨
      (isStackOutSyscall sym = true ∧ ∃ h0 : 0 < args.size, stackOutOk sym (env.getReg args[0]) = true)) :
    (layout.HeadersAgree st.mem mem' ∧ CellKept layout st.mem mem') ∧ md'.cpiHandler = md.cpiHandler := by
  rcases hOk with hPure | hRead | ⟨hStk, h0, hStkReg⟩
  · simp only [isPureSyscall, Bool.or_eq_true, beq_iff_eq] at hPure
    rcases hPure with rfl | rfl
    · simp only [solanaSyscallSem, sysLog64, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨_, rfl, rfl⟩
      exact ⟨⟨DataLenLayout.HeadersAgree.refl _ _, fun _ => rfl⟩, rfl⟩
    · simp only [solanaSyscallSem, sysLogComputeUnits, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨_, rfl, rfl⟩
      exact ⟨⟨DataLenLayout.HeadersAgree.refl _ _, fun _ => rfl⟩, rfl⟩
  · simp only [isMemReadSyscall, Bool.or_eq_true, beq_iff_eq] at hRead
    rcases hRead with rfl | rfl
    · simp only [solanaSyscallSem, sysLog, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨_, rfl, rfl⟩
      exact ⟨⟨DataLenLayout.HeadersAgree.refl _ _, fun _ => rfl⟩, rfl⟩
    · change (match sysSetReturnData (evalCallArgs st args).1 (evalCallArgs st args).2.1
          (SvmState.ofMemMeta st.mem md) with
        | .ok () s' => some (0, s'.mem, s'.toMeta) | .err _ _ => none) = some (rv, mem', md') at hCall
      cases hS : sysSetReturnData (evalCallArgs st args).1 (evalCallArgs st args).2.1
          (SvmState.ofMemMeta st.mem md) with
      | err _ _ =>
        rw [hS] at hCall
        cases hCall
      | ok u s' =>
        rw [hS] at hCall
        simp only [Option.some.injEq, Prod.mk.injEq] at hCall
        rcases hCall with ⟨_, rfl, rfl⟩
        unfold sysSetReturnData at hS
        split at hS
        · cases hS
        · cases hS
          exact ⟨⟨DataLenLayout.HeadersAgree.refl _ _, fun _ => rfl⟩, rfl⟩
  · obtain ⟨hOutAcc, hOutCell⟩ := stackOut_end (hEnv.hRegs args[0]) hStkReg
    simp only [isStackOutSyscall, Bool.or_eq_true, beq_iff_eq] at hStk
    rcases hStk with rfl | rfl
    · change (match sysGetClock (evalCallArgs st args).1 (SvmState.ofMemMeta st.mem md) with
        | .ok rc s' => some (rc, s'.mem, s'.toMeta) | .err _ _ => none) = some (rv, mem', md') at hCall
      simp only [evalCallArgs, h0, ↓reduceDIte] at hCall
      cases hS : sysGetClock (st.vregs args[0]) (SvmState.ofMemMeta st.mem md) with
      | err _ _ =>
        rw [hS] at hCall
        cases hCall
      | ok rc s' =>
        rw [hS] at hCall
        simp only [Option.some.injEq, Prod.mk.injEq] at hCall
        rcases hCall with ⟨_, rfl, rfl⟩
        unfold sysGetClock at hS
        split at hS
        · cases hS
          exact ⟨⟨DataLenLayout.HeadersAgree.refl _ _, fun _ => rfl⟩, rfl⟩
        · split at hS
          · cases hS
          · cases hS
            refine ⟨agree_of_mem_eq_above hOutAcc hOutCell fun p hP => ?_, rfl⟩
            change (st.vregs args[0]).toNat + 40 ≤ p.toNat at hP
            have hLt := p.toNat_lt
            have hB : ∀ (k : UInt64), k.toNat ≤ 32 → (st.vregs args[0] + k).toNat + 8 ≤ p.toNat := by
              intro k hk
              rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
              omega
            rw [writeU64_mem_above (hB 32 (by decide)), writeU64_mem_above (hB 24 (by decide)),
              writeU64_mem_above (hB 16 (by decide)), writeU64_mem_above (hB 8 (by decide)),
              writeU64_mem_above (by omega)]
            rfl
    · change (match sysGetRent (evalCallArgs st args).1 (SvmState.ofMemMeta st.mem md) with
        | .ok rc s' => some (rc, s'.mem, s'.toMeta) | .err _ _ => none) = some (rv, mem', md') at hCall
      simp only [evalCallArgs, h0, ↓reduceDIte] at hCall
      cases hS : sysGetRent (st.vregs args[0]) (SvmState.ofMemMeta st.mem md) with
      | err _ _ =>
        rw [hS] at hCall
        cases hCall
      | ok rc s' =>
        rw [hS] at hCall
        simp only [Option.some.injEq, Prod.mk.injEq] at hCall
        rcases hCall with ⟨_, rfl, rfl⟩
        unfold sysGetRent at hS
        split at hS
        · cases hS
          exact ⟨⟨DataLenLayout.HeadersAgree.refl _ _, fun _ => rfl⟩, rfl⟩
        · split at hS
          · cases hS
          · cases hS
            exact ⟨agree_of_mem_eq_above hOutAcc hOutCell fun p hP =>
                writeBytes_mem_above (by rwa [RentSysvar.toBytes_length]),
              by simpa [SvmState.toMeta, SvmState.ofMemMeta] using
                (writeBytes_cpiHandler (s := SvmState.ofMemMeta st.mem md)
                  (base := st.vregs args[0]) (bs := md.rent.toBytes))⟩

private theorem sysInvokeSignedC_cpiHandler (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (s s' : SvmState) (rc : UInt64)
    (hS : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    s'.cpiHandler = s.cpiHandler := by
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
        rcases hH : s.cpiHandler s.mem inv with ⟨rc0, proposedMem⟩
        simp only [inv, hH] at hS
        by_cases h4 : (rc0 != 0) = true
        · simp only [h4, ↓reduceIte] at hS
          cases hS
        · simp only [h4] at hS
          by_cases h5 : (!cpiLamportsBalanced s.mem proposedMem inv) = true
          · simp only [inv, h5, ↓reduceIte] at hS
            cases hS
          · simp only [inv, h5] at hS
            let active := cpiActiveInfos s.mem inv
            let growth := cpiTotalDataIncrease s.mem proposedMem inv active
            let newTxAlloc := s.txDataAllocated + growth
            by_cases h6 : (!cpiDataLensValid s.mem proposedMem inv active) = true
            · simp only [inv, active, h6, ↓reduceIte] at hS
              cases hS
            · simp only [inv, active, h6] at hS
              by_cases h7 : (newTxAlloc < s.txDataAllocated ||
                  newTxAlloc > MAX_TX_DATA_ALLOC) = true
              · simp only [inv, active, growth, newTxAlloc, h7, ↓reduceIte] at hS
                cases hS
              · simp only [inv, active, growth, newTxAlloc, h7] at hS
                cases hS
                rfl

/-- `sol_invoke_signed_c` never modifies `md.cpiHandler`. -/
theorem syscall_cpi_preserves_handler {args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {mem mem' : UInt64 → UInt8} {md md' : SvmMeta} {rv : UInt64}
    (hCall : solanaSyscallSem.call "sol_invoke_signed_c" args mem md = some (rv, mem', md')) :
    md'.cpiHandler = md.cpiHandler := by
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
    rcases hCall with ⟨_, _, rfl⟩
    exact sysInvokeSignedC_cpiHandler _ _ _ _ _ _ _ _ hS

/-! ### 2. Terminator Branch-Refinement Soundness -/

/-- Terminator edge check predicate extracted from `checkBlock`. -/
def TermEdgesOk (blocks : List Block) (fcert : FuncDataLenCert) (envEnd : DataLenEnv)
    (t : Term) : Prop :=
  match t with
  | .jmp tgt args => checkEdge blocks fcert.blocks envEnd tgt args = true
  | .br _ tBlk tArgs eBlk eArgs
  | .brCmp _ _ _ tBlk tArgs eBlk eArgs
  | .brCmpImm _ _ _ tBlk tArgs eBlk eArgs =>
    let (tEnv, eEnv) := refineTerm t envEnd
    let (tOk, eOk) := termFeasible t envEnd
    (tOk = true → checkEdge blocks fcert.blocks tEnv tBlk tArgs = true) ∧
    (eOk = true → checkEdge blocks fcert.blocks eEnv eBlk eArgs = true)
  | .ret v => PtrKind.le (envEnd.getReg v) fcert.retKind = true ∧ usedLe envEnd.used fcert.retUsed = true
  | .retTagWord .. => usedLe envEnd.used fcert.retUsed = true
  | .unreach => True

/-- Refining under a comparison that holds at run time preserves the environment semantics. -/
theorem refineKind_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {k : PtrKind} {v bound : UInt64} {op : CmpOp}
    (hEnv : DataLenEnvHolds layout env st) (hk : PtrKindHolds layout st.mem v k)
    (hCmp : op.evalU64 v bound = true) :
    DataLenEnvHolds layout (refineKind k op bound env) st := by
  cases k with
  | slotDataLen slot =>
    rcases hk with ⟨s, hs, hv⟩
    subst hv
    exact refineCmpTrue_sound hEnv hs hCmp
  | ixLen =>
    change v = UInt64.ofNat layout.ixLen at hk
    have hv : v.toNat = layout.ixLen := by
      rw [hk, UInt64.toNat_ofNat', Nat.mod_eq_of_lt layout.hIxLen]
    have hLow : cmpLower op bound ≤ layout.ixLen := by
      rw [← hv]
      cases op with
      | eq =>
        have h : v = bound := eq_of_beq hCmp
        exact Nat.le_of_eq (congrArg UInt64.toNat h.symm)
      | uge =>
        simp only [CmpOp.evalU64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hCmp
        exact hCmp
      | ugt =>
        simp only [CmpOp.evalU64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hCmp
        exact hCmp
      | ne =>
        dsimp only [cmpLower]
        split
        · rename_i h0
          have hb0 : bound = 0 := eq_of_beq h0
          subst hb0
          simp only [CmpOp.evalU64, bne_iff_ne] at hCmp
          exact Nat.pos_of_ne_zero fun hz => hCmp (UInt64.toNat_inj.mp hz)
        · exact Nat.zero_le _
      | ult | ule | slt | sle | sgt | sge => exact Nat.zero_le _
    exact ⟨hEnv.hLive, hEnv.hPreCpi, hEnv.hRegs, hEnv.hMinLen, hEnv.hIxPre,
      Nat.max_le.mpr ⟨hEnv.hIxMin, hLow⟩, hEnv.hNum, hEnv.hWalk, hEnv.hUsed⟩
  | numAccs =>
    change v = UInt64.ofNat layout.slots.length at hk
    dsimp only [refineKind]
    split
    · rename_i hop
      have hop' : op = .eq := by
        cases op
        all_goals first | rfl | cases hop
      subst hop'
      have h : v = bound := eq_of_beq hCmp
      refine ⟨hEnv.hLive, hEnv.hPreCpi, hEnv.hRegs, hEnv.hMinLen, hEnv.hIxPre, hEnv.hIxMin,
        fun n hn => ?_, hEnv.hWalk, hEnv.hUsed⟩
      cases hn
      rw [← h, hk, UInt64.toNat_ofNat', Nat.mod_eq_of_lt layout.hNumLt]
    · exact hEnv
  | _ => exact hEnv

theorem refineTerm_jump {layout : DataLenLayout} {blocks : List Block}
    {fcert : FuncDataLenCert} {env : DataLenEnv} {st : IRState} {t : Term}
    {tgt : BlockId} {args : Array VReg}
    (hEnv : DataLenEnvHolds layout env st)
    (hTerm : TermEdgesOk blocks fcert env t)
    (hEval : evalIRTerm t st = .jump tgt args) :
    ∃ bEnv, checkEdge blocks fcert.blocks bEnv tgt args = true ∧ DataLenEnvHolds layout bEnv st := by
  cases t with
  | jmp tgt' args' =>
    simp only [evalIRTerm, IRTermResult.jump.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩
    exact ⟨env, hTerm, hEnv⟩
  | br cond tBlk tArgs eBlk eArgs =>
    simp only [TermEdgesOk, refineTerm, termFeasible, true_implies] at hTerm
    simp only [evalIRTerm] at hEval
    cases hkc : env.getReg cond with
    | cmpLen op slot bound =>
      rw [hkc] at hTerm
      have hc := hEnv.hRegs cond
      rw [hkc] at hc
      rcases hc with ⟨s, hs, hVal⟩
      split at hEval
      · rename_i hNz
        simp only [IRTermResult.jump.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩
        have hTrue : op.evalU64 (loadBytes st.mem (s.basePtr + ABI.accDataLenOffset) .b8) bound =
            true := by
          cases hb : op.evalU64 (loadBytes st.mem (s.basePtr + ABI.accDataLenOffset) .b8) bound
          · rw [hb] at hVal
            simp [hVal] at hNz
          · rfl
        exact ⟨refineCmpTrue op slot bound env, hTerm.1, refineCmpTrue_sound hEnv hs hTrue⟩
      · rename_i hZ
        simp only [IRTermResult.jump.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩
        have hFalse : op.invert.evalU64 (loadBytes st.mem (s.basePtr + ABI.accDataLenOffset) .b8)
            bound = true := by
          rw [cmpOp_evalU64_invert]
          cases hb : op.evalU64 (loadBytes st.mem (s.basePtr + ABI.accDataLenOffset) .b8) bound
          · rfl
          · rw [hb] at hVal
            simp [hVal] at hZ
        exact ⟨refineCmpTrue op.invert slot bound env, hTerm.2, refineCmpTrue_sound hEnv hs hFalse⟩
    | _ =>
      rw [hkc] at hTerm
      split at hEval
      · simp only [IRTermResult.jump.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩
        exact ⟨env, hTerm.1, hEnv⟩
      · simp only [IRTermResult.jump.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩
        exact ⟨env, hTerm.2, hEnv⟩
  | brCmp op lhs rhs tBlk tArgs eBlk eArgs =>
    simp only [TermEdgesOk, refineTerm, termFeasible, true_implies] at hTerm
    simp only [evalIRTerm] at hEval
    have hl := hEnv.hRegs lhs
    have hr := hEnv.hRegs rhs
    have hPick : ∀ (tEnv eEnv : DataLenEnv),
        checkEdge blocks fcert.blocks tEnv tBlk tArgs = true →
        checkEdge blocks fcert.blocks eEnv eBlk eArgs = true →
        (op.evalU64 (st.vregs lhs) (st.vregs rhs) = true → DataLenEnvHolds layout tEnv st) →
        (op.invert.evalU64 (st.vregs lhs) (st.vregs rhs) = true →
          DataLenEnvHolds layout eEnv st) →
        ∃ bEnv, checkEdge blocks fcert.blocks bEnv tgt args = true ∧
          DataLenEnvHolds layout bEnv st := by
      intro tEnv eEnv hT hE sT sE
      split at hEval
      · rename_i hc
        simp only [IRTermResult.jump.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩
        exact ⟨tEnv, hT, sT hc⟩
      · rename_i hc
        simp only [IRTermResult.jump.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩
        exact ⟨eEnv, hE, sE (by
          rw [cmpOp_evalU64_invert, Bool.not_eq_true' ]
          exact Bool.eq_false_iff.mpr hc)⟩
    split at hTerm
    · rename_i bound hkr
      rw [hkr] at hr
      change st.vregs rhs = bound at hr
      exact hPick _ _ hTerm.1 hTerm.2
        (fun hc => refineKind_sound hEnv hl (hr ▸ hc))
        (fun hc => refineKind_sound hEnv hl (hr ▸ hc))
    · split at hTerm
      · rename_i bound hkl
        rw [hkl] at hl
        change st.vregs lhs = bound at hl
        exact hPick _ _ hTerm.1 hTerm.2
          (fun hc => refineKind_sound hEnv hr (by rwa [cmpOp_evalU64_flip, ← hl]))
          (fun hc => refineKind_sound hEnv hr (by
            rw [cmpOp_evalU64_invert, cmpOp_evalU64_flip, ← hl, ← cmpOp_evalU64_invert]
            exact hc))
      · exact hPick _ _ hTerm.1 hTerm.2 (fun _ => hEnv) (fun _ => hEnv)
  | brCmpImm op lhs imm tBlk tArgs eBlk eArgs =>
    simp only [TermEdgesOk, refineTerm] at hTerm
    simp only [evalIRTerm] at hEval
    have hl := hEnv.hRegs lhs
    have hFeas := termFeasible_of_eval (op := op) (lhs := lhs) (imm := imm) (tBlk := tBlk)
      (eBlk := eBlk) (tArgs := tArgs) (eArgs := eArgs) hEnv
    split at hEval
    · rename_i hc
      simp only [IRTermResult.jump.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      exact ⟨_, hTerm.1 (hFeas.1 hc), walkRefine_sound (refineKind_sound hEnv hl hc) hc⟩
    · rename_i hc
      simp only [IRTermResult.jump.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have hInv : op.invert.evalU64 (st.vregs lhs) (signExt32 imm) = true := by
        rw [cmpOp_evalU64_invert, Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr hc
      exact ⟨_, hTerm.2 (hFeas.2 (Bool.eq_false_iff.mpr hc)),
        walkRefine_sound (refineKind_sound hEnv hl hInv) hInv⟩
  | ret _ | retTagWord _ _ | unreach => simp [evalIRTerm] at hEval

end LeanSVM.Compiler.DataLenBounds
