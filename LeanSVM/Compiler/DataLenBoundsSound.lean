/-
  LeanSVM.Compiler.DataLenBoundsSound
  Whole-program operational soundness theorem (`checkDataLenBounds_sound`) and certified-artifact
  wrapper (`DataLenCheckedArtifact`) for `checkDataLenBounds` (`aeyakovenko/lean-svm#136`).

  Proves that whenever `checkDataLenBounds cert prog = true` and execution starts from a valid
  serialized-input state (`ValidDataLenEntryState`), `DataLenEnvHolds` is preserved across every
  `IRStep` and `IRSegs` step (plain statements, read-only/clock/rent/CPI syscalls, helper calls,
  and refined conditional branches) and every executed memory load or store satisfies
  `AccountDataAccessInBounds` (equivalently `Simd0460.StrictState.checkReadRegions`).
-/
import LeanSVM.Compiler.DataLenBoundsSyscall
import LeanSVM.Compiler.CheckedArtifact
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. Inductive Cursor Invariant -/

/-- Inductive execution invariant carried across `IRStep` and `IRSegs`. -/
def CursorInv (cert : DataLenBoundsCert) (layout : DataLenLayout) (prog : Program)
    (fcert : FuncDataLenCert) (c : IRCursor) : Prop :=
  checkFuncDataLenBounds cert.minSlots prog.helpers.toList cert.helpers c.func fcert = true ∧
  ∃ (blk : Block) (env envEnd : DataLenEnv),
    findBlock? c.func.blocks.toList c.bid = some blk ∧
    checkAndStepStmts cert.minSlots fcert.rank prog.helpers.toList cert.helpers c.stmts env =
      some envEnd ∧
    TermEdgesOk c.func.blocks.toList fcert envEnd blk.term ∧
    DataLenEnvHolds layout env c.st ∧
    c.st.rodataBase = layout.rodataBase ∧
    65536 ≤ c.st.stackPtr.toNat ∧
    c.st.stackPtr.toNat + 4096 * fcert.rank + 65544 ≤ ACC_MEM_LO.toNat

private theorem findBlock?_mem {blocks : List Block} {bid : BlockId} {blk : Block}
    (h : findBlock? blocks bid = some blk) : blk ∈ blocks ∧ blk.id = bid :=
  ⟨List.mem_of_find?_eq_some h, eq_of_beq (by simpa using List.find?_some h)⟩

private theorem findHelper?_mem {helpers : List Func} {lbl : String} {hf : Func}
    (h : findHelper? helpers lbl = some hf) : hf ∈ helpers ∧ hf.labelPrefix = lbl :=
  ⟨List.mem_of_find?_eq_some h, eq_of_beq (by simpa using List.find?_some h)⟩

private theorem cursorInv_of_block_entry {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {fcert : FuncDataLenCert} {c : IRCursor} {blk : Block} {env0 : DataLenEnv}
    (hFuncOk : checkFuncDataLenBounds cert.minSlots prog.helpers.toList cert.helpers c.func fcert = true)
    (hBlk : findBlock? c.func.blocks.toList c.bid = some blk)
    (hStmtsEq : c.stmts = blk.stmts.toList)
    (hLookup : assocGet fcert.blocks c.bid = some env0)
    (hEnv : DataLenEnvHolds layout env0 c.st)
    (hRo : c.st.rodataBase = layout.rodataBase)
    (hStkLo : 65536 ≤ c.st.stackPtr.toNat)
    (hStkHi : c.st.stackPtr.toNat + 4096 * fcert.rank + 65544 ≤ ACC_MEM_LO.toNat) :
    CursorInv cert layout prog fcert c := by
  have ⟨hMem, hId⟩ := findBlock?_mem hBlk
  have hFuncOrig := hFuncOk
  simp only [checkFuncDataLenBounds, Bool.and_eq_true, List.all_eq_true] at hFuncOk
  have hBlkOk := hFuncOk.2 blk hMem
  unfold checkBlock at hBlkOk
  rw [hId, hLookup] at hBlkOk
  simp only [Bool.and_eq_true] at hBlkOk
  cases hStep : checkAndStepStmts cert.minSlots fcert.rank prog.helpers.toList cert.helpers
      blk.stmts.toList env0 with
  | none =>
    rw [hStep] at hBlkOk
    cases hBlkOk.2
  | some envEnd =>
    rw [hStep] at hBlkOk
    refine ⟨hFuncOrig, blk, env0, envEnd, hBlk, hStmtsEq ▸ hStep, ?_, hEnv, hRo, hStkLo, hStkHi⟩
    cases ht : blk.term with
    | jmp _ _ =>
      rw [ht] at hBlkOk
      exact hBlkOk.2
    | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ =>
      rw [ht] at hBlkOk
      simp only [TermEdgesOk, Bool.and_eq_true] at hBlkOk ⊢
      exact hBlkOk.2
    | ret _ =>
      rw [ht] at hBlkOk
      exact hBlkOk.2
    | unreach => trivial

/-! ### 2. Mutual `IRStep` / `IRSegs` Invariant Preservation -/

/-- Reflexive-transitive closure `IRSegs` preserves `CursorInv` (proved directly by the mutual
    kernel recursor `IRSegs.rec`, covering nested helper calls, syscalls, and refined jumps). -/
theorem segs_preserves_cursorInv {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program}
    (hProg : checkDataLenBounds cert prog = true)
    (hMin : cert.minSlots ≤ layout.slots.length)
    (hCpi : CpiPreservesHeaders layout)
    {a b : IRCursor} (hSegs : IRSegs prog a b) :
    ∀ {fcert : FuncDataLenCert}, CursorInv cert layout prog fcert a →
      CursorInv cert layout prog fcert b := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  refine @IRSegs.rec prog
    (motive_1 := fun a b _ => ∀ {fcert : FuncDataLenCert},
      CursorInv cert layout prog fcert a → CursorInv cert layout prog fcert b)
    (motive_2 := fun a b _ => ∀ {fcert : FuncDataLenCert},
      CursorInv cert layout prog fcert a → CursorInv cert layout prog fcert b)
    ?_ ?_ ?_ ?_ ?_ ?_ a b hSegs
  · intro c s rest st1 hStmtsEq _ hEval fcert hInv
    rcases hInv with ⟨hFuncOk, blk, env, envEnd, hBlk, hStmts, hTerm, hEnv, hRo, hStkLo, hStkHi⟩
    rw [hStmtsEq] at hStmts
    simp only [checkAndStepStmts] at hStmts
    cases hOne : checkAndStepStmt cert.minSlots fcert.rank prog.helpers.toList cert.helpers
        env s with
    | none =>
      rw [hOne] at hStmts
      cases hStmts
    | some env1 =>
      rw [hOne] at hStmts
      have ⟨_, hEnv1, hSp1, hRo1⟩ := step_preserves_env hMin hEnv hRo hStkLo
        (by omega) hOne hEval
      exact ⟨hFuncOk, blk, env1, envEnd, hBlk, hStmts, hTerm, hEnv1,
        hRo1 ▸ hRo, hSp1 ▸ hStkLo, hSp1 ▸ hStkHi⟩
  · intro c dst? sym args rest rv mem' env' hStmtsEq hCall fcert hInv
    rcases hInv with ⟨hFuncOk, blk, env, envEnd, hBlk, hStmts, hTerm, hEnv, hRo, hStkLo, hStkHi⟩
    rw [hStmtsEq] at hStmts
    simp only [checkAndStepStmts] at hStmts
    cases hOne : checkAndStepStmt cert.minSlots fcert.rank prog.helpers.toList cert.helpers
        env (.syscall dst? sym args) with
    | none =>
      rw [hOne] at hStmts
      cases hStmts
    | some env1 =>
      rw [hOne] at hStmts
      simp only [checkAndStepStmt] at hOne
      have hEnv1 : DataLenEnvHolds layout env1 (hostResult c.st dst? rv mem') := by
        split at hOne
        · rename_i hRoSym
          have hHdr := syscall_preserves_headers hEnv hCpi hCall (Or.inl hRoSym)
          simp only [Option.some.injEq] at hOne
          subst hOne
          unfold hostResult
          split
          · exact dataLenEnv_setReg_sound ⟨hHdr, hEnv.hRegs, hEnv.hMinLen⟩ trivial
          · exact ⟨hHdr, hEnv.hRegs, hEnv.hMinLen⟩
        · split at hOne
          · rename_i hStkSym
            split at hOne
            · rename_i h0
              split at hOne
              · rename_i hStkReg
                have hHdr := syscall_preserves_headers hEnv hCpi hCall
                  (Or.inr (Or.inl ⟨hStkSym, h0, eq_of_beq hStkReg⟩))
                simp only [Option.some.injEq] at hOne
                subst hOne
                unfold hostResult
                split
                · exact dataLenEnv_setReg_sound ⟨hHdr, hEnv.hRegs, hEnv.hMinLen⟩ trivial
                · exact ⟨hHdr, hEnv.hRegs, hEnv.hMinLen⟩
              · cases hOne
            · cases hOne
          · split at hOne
            · rename_i hCpiSym
              have hHdr := syscall_preserves_headers hEnv hCpi hCall (Or.inr (Or.inr hCpiSym))
              have hScrub := scrubDataLen_holds hEnv hHdr
              simp only [Option.some.injEq] at hOne
              subst hOne
              unfold hostResult
              split
              · exact dataLenEnv_setReg_sound hScrub trivial
              · exact hScrub
            · cases hOne
      have hSp : (hostResult c.st dst? rv mem').stackPtr = c.st.stackPtr := by
        unfold hostResult
        split
        all_goals rfl
      have hRo' : (hostResult c.st dst? rv mem').rodataBase = c.st.rodataBase := by
        unfold hostResult
        split
        all_goals rfl
      exact ⟨hFuncOk, blk, env1, envEnd, hBlk, hStmts, hTerm, hEnv1,
        hRo' ▸ hRo, hSp ▸ hStkLo, hSp ▸ hStkHi⟩
  · intro c dst? lbl args rest hf blk0 ce rv mem' env' hStmtsEq hHelper hArSz hBlk0
      _ hRet ihSegs fcert hInv
    rcases hInv with ⟨hFuncOk, blk, env, envEnd, hBlk, hStmts, hTerm, hEnv, hRo, hStkLo, hStkHi⟩
    rw [hStmtsEq] at hStmts
    simp only [checkAndStepStmts] at hStmts
    cases hOne : checkAndStepStmt cert.minSlots fcert.rank prog.helpers.toList cert.helpers
        env (.call dst? lbl args) with
    | none =>
      rw [hOne] at hStmts
      cases hStmts
    | some env1 =>
      rw [hOne] at hStmts
      simp only [checkAndStepStmt] at hOne
      have hFindEq : prog.helpers.toList.find? (fun h => h.labelPrefix == lbl) = some hf := hHelper
      rw [hFindEq] at hOne
      cases hHc : assocGet cert.helpers lbl with
      | none =>
        rw [hHc] at hOne
        cases hOne
      | some hc =>
        rw [hHc] at hOne
        dsimp only at hOne
        cases hSzCond : (decide (hc.rank < fcert.rank) && args.size == hf.params.size &&
            hc.paramKinds.size == hf.params.size) with
        | false =>
          rw [hSzCond] at hOne
          simp only [Bool.false_eq_true, ↓reduceIte] at hOne
          cases hOne
        | true =>
          rw [hSzCond] at hOne
          simp only [↓reduceIte] at hOne
          cases hArgMin : ((List.range args.size).all (fun i =>
              PtrKind.le (env.getReg args[i]!) hc.paramKinds[i]!) &&
              hc.paramMinLens.all (fun p => decide (p.2 ≤ env.getMinLen p.1))) with
          | false =>
            rw [hArgMin] at hOne
            simp only [Bool.false_eq_true, ↓reduceIte] at hOne
            cases hOne
          | true =>
            rw [hArgMin] at hOne
            simp only [↓reduceIte, Option.some.injEq] at hOne
            subst hOne
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSzCond hArgMin
            rcases hSzCond with ⟨⟨hRankLt, hArgsSz⟩, hPkSz⟩
            rcases hArgMin with ⟨hArgsOk, hMinOk⟩
            have ⟨hfMem, hfLbl⟩ := findHelper?_mem hHelper
            have hProg' := hProg
            simp only [checkDataLenBounds, Bool.and_eq_true, List.all_eq_true] at hProg'
            have hfAll := hProg'.2 hf hfMem
            rw [hfLbl, hHc] at hfAll
            simp only [Bool.and_eq_true] at hfAll
            have hcFuncOk := hfAll.2
            have hcFuncOk' := hcFuncOk
            simp only [checkFuncDataLenBounds, Bool.and_eq_true] at hcFuncOk'
            rcases hcFuncOk' with ⟨⟨⟨_, hNoDupP⟩, hBlk0Chk⟩, _⟩
            rw [show findBlockById? hf.blocks.toList 0 = some blk0 from hBlk0] at hBlk0Chk
            cases hEnv0 : assocGet hc.blocks 0 with
            | none => simp [hEnv0] at hBlk0Chk
            | some env0 =>
              rw [hEnv0] at hBlk0Chk
              simp only [Bool.and_eq_true] at hBlk0Chk
              have hInitEnv : DataLenEnvHolds layout
                  (DataLenEnv.ofParams hf.params hc.paramKinds hc.paramMinLens)
                  (initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
                    c.st.rodataBase c.st.rodataBytes) := by
                refine ofParams_sound (by simp [hArgsSz]) hPkSz hNoDupP hEnv.hHeaders ?_ ?_
                · intro i hi
                  have hAll := List.all_eq_true.mp hArgsOk i (List.mem_range.mpr (by omega))
                  have hLe := ptrKindLe_sound hAll (hEnv.hRegs args[i]!)
                  have hiA : i < args.size := by omega
                  have hiK : i < hc.paramKinds.size := by omega
                  simpa [hiA, hiK] using hLe
                · intro p hp s hs
                  have hm := of_decide_eq_true (List.all_eq_true.mp hMinOk p hp)
                  exact Nat.le_trans hm (hEnv.hMinLen p.1 s hs)
              have hSpPlus : (c.st.stackPtr + 4096).toNat = c.st.stackPtr.toNat + 4096 := by
                rw [UInt64.toNat_add, show (4096 : UInt64).toNat = 4096 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hCalleeInv0 : CursorInv cert layout prog hc
                  { func := hf, bid := 0, stmts := blk0.stmts.toList
                    st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem
                      (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes
                    env := c.env } :=
                cursorInv_of_block_entry hcFuncOk hBlk0 rfl hEnv0
                  (dataLenEnv_le_sound hBlk0Chk.2 hInitEnv)
                  (by simp [initFuncIRState, hRo])
                  (by simp only [initFuncIRState, bindParallelVals_stackPtr, hSpPlus]
                      omega)
                  (by simp only [initFuncIRState, bindParallelVals_stackPtr, hSpPlus]
                      have hMul : 4096 * hc.rank + 4096 ≤ 4096 * fcert.rank := by omega
                      omega)
              have hCeInv := ihSegs hCalleeInv0
              rcases hCeInv with ⟨_, blkCe, envCe, envEndCe, hBlkCe, hStCe, hTermCe, hEnvCe, _, _, _⟩
              rcases hRet with ⟨hCeStmts, blkE, hBlkE, hEvalRet, hMemE, _⟩
              have hBlkEq : blkE = blkCe := Option.some.inj (hBlkE.symm.trans hBlkCe)
              subst hBlkEq
              rw [hCeStmts] at hStCe
              have hEndEq : envCe = envEndCe := Option.some.inj hStCe
              have hRetKind : PtrKindHolds layout rv hc.retKind := by
                cases ht : blkE.term with
                | ret v =>
                  rw [ht] at hEvalRet hTermCe
                  simp only [evalIRTerm, IRTermResult.ret.injEq] at hEvalRet
                  subst hEvalRet
                  exact ptrKindLe_sound (hEndEq ▸ hTermCe) (hEnvCe.hRegs v)
                | jmp _ _ | unreach =>
                  rw [ht] at hEvalRet
                  cases hEvalRet
                | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ =>
                  rw [ht] at hEvalRet
                  simp only [evalIRTerm] at hEvalRet
                  split at hEvalRet
                  all_goals cases hEvalRet
              have hHdrPost : layout.HeadersIntact mem' := hMemE ▸ hEnvCe.hHeaders
              cases dst? with
              | none =>
                exact ⟨hFuncOk, blk, env, envEnd, hBlk, hStmts, hTerm,
                  ⟨hHdrPost, hEnv.hRegs, hEnv.hMinLen⟩, hRo, hStkLo, hStkHi⟩
              | some d =>
                exact ⟨hFuncOk, blk, env.setReg d hc.retKind, envEnd, hBlk, hStmts, hTerm,
                  dataLenEnv_setReg_sound ⟨hHdrPost, hEnv.hRegs, hEnv.hMinLen⟩ hRetKind,
                  hRo, hStkLo, hStkHi⟩
  · intro c blkJ tb tgt args hStmtsEq hBlkJ hEval hTb _ fcert hInv
    rcases hInv with ⟨hFuncOk, blk, env, envEnd, hBlk, hStmts, hTerm, hEnv, hRo, hStkLo, hStkHi⟩
    have hBlkEq : blkJ = blk := Option.some.inj (hBlkJ.symm.trans hBlk)
    subst hBlkEq
    rw [hStmtsEq] at hStmts
    have hEndEq : env = envEnd := Option.some.inj hStmts
    obtain ⟨bEnv, hEdge, hBEnv⟩ := refineTerm_jump hEnv (hEndEq ▸ hTerm) hEval
    unfold checkEdge at hEdge
    rw [show findBlockById? c.func.blocks.toList tgt = some tb from hTb] at hEdge
    cases hDst : assocGet fcert.blocks tgt with
    | none => simp [hDst] at hEdge
    | some dstEnv =>
      rw [hDst] at hEdge
      simp only [Bool.and_eq_true, beq_iff_eq] at hEdge
      have hBound := bindParams_sound hEdge.1.1 hEdge.1.2 hBEnv
      exact cursorInv_of_block_entry hFuncOk hTb rfl hDst
        (dataLenEnv_le_sound hEdge.2 hBound)
        (by simp [LowerProofs.bindBlockParams, hRo])
        (by simp [LowerProofs.bindBlockParams, hStkLo])
        (by simp [LowerProofs.bindBlockParams, hStkHi])
  · intro _ _ hInv
    exact hInv
  · intro _ _ _ _ _ ih1 ihRest _ hInv
    exact ihRest (ih1 hInv)

/-- Single `IRStep` preserves `CursorInv`. -/
theorem step_preserves_cursorInv {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program}
    (hProg : checkDataLenBounds cert prog = true)
    (hMin : cert.minSlots ≤ layout.slots.length)
    (hCpi : CpiPreservesHeaders layout)
    {a b : IRCursor} (hStep : IRStep prog a b)
    {fcert : FuncDataLenCert} (hInv : CursorInv cert layout prog fcert a) :
    CursorInv cert layout prog fcert b :=
  segs_preserves_cursorInv hProg hMin hCpi (.single hStep) hInv

/-- Any cursor satisfying `CursorInv` whose next statement is `s` obeys `StmtAccessInBounds`. -/
theorem cursorInv_stmt_in_bounds {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {fcert : FuncDataLenCert} {c : IRCursor} {s : Stmt} {rest : List Stmt}
    (hInv : CursorInv cert layout prog fcert c) (hStmtsEq : c.stmts = s :: rest) :
    StmtAccessInBounds layout.regions c.st s := by
  rcases hInv with ⟨_, _, env, _, _, hStmts, _, hEnv, _, hStkLo, hStkHi⟩
  rw [hStmtsEq] at hStmts
  simp only [checkAndStepStmts] at hStmts
  cases hOne : checkAndStepStmt cert.minSlots fcert.rank prog.helpers.toList cert.helpers
      env s with
  | none => simp [hOne] at hStmts
  | some env1 =>
    have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hStkHi0 : c.st.stackPtr.toNat + 65544 ≤ ACC_MEM_LO.toNat := by omega
    cases s with
    | load sz d base off =>
      simp only [checkAndStepStmt] at hOne
      cases hMa : checkMemAccess env false (env.getReg base) off.toInt (rodataStride sz) with
      | false => simp [hMa] at hOne
      | true => exact checkMemAccess_sound hEnv hMa
    | store sz base off _ | storeImm sz base off _ =>
      simp only [checkAndStepStmt] at hOne
      cases hMa : checkMemAccess env true (env.getReg base) off.toInt (rodataStride sz) with
      | false => simp [hMa] at hOne
      | true => exact checkMemAccess_sound hEnv hMa
    | loadStack sz _ off | storeStack sz off _ | storeStackImm sz off _ =>
      have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
      have hoLe : off.toInt < 32768 := Int16.toInt_lt off
      have hw8 := rodataStride_le_8 sz
      have hAddr := signExt16_add_toNat (a := c.st.stackPtr) (off := off) (by omega) (by omega)
      exact access_in_bounds_below_acc (by omega)
    | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _
    | neg64 _ _ | cmp _ _ _ _ | stackAddr _ _ | syscall _ _ _ | call _ _ _
    | rodataLoad _ _ _ _ _ => trivial

/-! ### 3. Main Soundness Theorem & Certified Artifact Wrapper -/

private theorem fold_unknown_holds {layout : DataLenLayout}
    (zs : List (VReg × PtrKind)) (env : DataLenEnv) (st : IRState)
    (hU : ∀ kv ∈ zs, kv.2 = .unknown) (hE : DataLenEnvHolds layout env st) :
    DataLenEnvHolds layout (zs.foldl (fun acc kv => acc.setReg kv.1 kv.2) env) st := by
  induction zs generalizing env with
  | nil => exact hE
  | cons kv tl ih =>
    have hkv : kv.2 = .unknown := hU kv List.mem_cons_self
    refine ih (env.setReg kv.1 kv.2) (fun p hp => hU p (List.mem_cons_of_mem _ hp)) ?_
    refine ⟨hE.hHeaders, fun r => ?_, fun sl s hs => by
      rw [getMinLen_setReg]
      exact hE.hMinLen sl s hs⟩
    by_cases hr : r = kv.1
    · subst hr
      rw [getReg_setReg_same, hkv]
      trivial
    · rw [getReg_setReg_ne env kv.1 r kv.2 hr]
      exact hE.hRegs r

/-- **Main IR Operational Soundness Theorem (`checkDataLenBounds_sound`)**:
    If `checkDataLenBounds cert prog = true` and `x` is a valid `serializeTx` entry state under
    `layout`, then for EVERY reachable cursor `c` (`IRSegs prog (initCursor prog x b0) c`):
    1. `∃ env, DataLenEnvHolds layout env c.st` (the abstract pointer/length invariant holds), AND
    2. Whenever `c.stmts = s :: rest`, `StmtAccessInBounds layout.regions c.st s` holds
       (equivalently every executed memory access satisfies `Simd0460.StrictState.checkReadRegions`). -/
theorem checkDataLenBounds_sound {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {c : IRCursor}
    (hProg : checkDataLenBounds cert prog = true)
    (hValid : ValidDataLenEntryState cert layout prog x)
    (hCpi : CpiPreservesHeaders layout)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0)
    (hReach : IRSegs prog (initCursor prog x b0) c) :
    (∃ env, DataLenEnvHolds layout env c.st) ∧
    (∀ s rest, c.stmts = s :: rest → StmtAccessInBounds layout.regions c.st s) := by
  have hProg' := hProg
  simp only [checkDataLenBounds, Bool.and_eq_true] at hProg'
  rcases hProg' with ⟨⟨hAbi, hEntryOk⟩, _⟩
  have hEntryOk' := hEntryOk
  simp only [checkFuncDataLenBounds, Bool.and_eq_true] at hEntryOk'
  rcases hEntryOk' with ⟨⟨⟨_, _⟩, hB0Chk⟩, _⟩
  rw [show findBlockById? prog.entry.blocks.toList 0 = some b0 from hBlk0] at hB0Chk
  cases hEnv0 : assocGet cert.entry.blocks 0 with
  | none => simp [hEnv0] at hB0Chk
  | some env0 =>
    rw [hEnv0] at hB0Chk
    simp only [Bool.and_eq_true] at hB0Chk
    simp only [checkEntryAbi, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hAbi
    rcases hAbi with ⟨⟨hPmlEmpty, hPkSz'⟩, hPkAbi⟩
    have hInitEnv : DataLenEnvHolds layout
        (DataLenEnv.ofParams prog.entry.params cert.entry.paramKinds cert.entry.paramMinLens)
        (initFuncIRState prog.entry [x.ptr] x.initMem x.initStackSp x.rodataBase prog.rodata) := by
      unfold DataLenEnv.ofParams initFuncIRState
      rw [hPmlEmpty]
      cases hP : prog.entry.params.toList with
      | nil =>
        refine ⟨hValid.hHeaders, fun _ => by simp [DataLenEnv.getReg, assocGet, PtrKindHolds],
          fun _ _ _ => by simp [DataLenEnv.getMinLen, assocGet]⟩
      | cons p0 rest =>
        have hSzPos : prog.entry.params.size ≠ 0 := by
          intro hz
          have hL : prog.entry.params.toList.length = prog.entry.params.size := Array.length_toList
          rw [hP, hz] at hL
          cases hL
        simp only [hSzPos, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hPkAbi
        have hKLlen : cert.entry.paramKinds.toList.length = cert.entry.paramKinds.size :=
          Array.length_toList
        cases hKL : cert.entry.paramKinds.toList with
        | nil =>
          rw [hKL] at hKLlen
          simp at hKLlen
          omega
        | cons k0 krest =>
          have hk0Eq : k0 = .inputPtr := by
            have hPos : 0 < cert.entry.paramKinds.size := by omega
            have hGet : cert.entry.paramKinds[0]! = k0 := by
              simp [getElem!_pos, hPos, ← Array.getElem_toList, hKL]
            rw [← hGet]
            exact hPkAbi.1
          have hAllUnk : ∀ k ∈ krest, k = .unknown := by
            intro k hk
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
            rw [hKL] at hKLlen
            simp at hKLlen
            have hjLt : j < prog.entry.params.size - 1 := by omega
            have hAll := List.all_eq_true.mp hPkAbi.2 j (List.mem_range.mpr hjLt)
            have hj1 : j + 1 < cert.entry.paramKinds.size := by omega
            have hGet : cert.entry.paramKinds[j + 1]! = krest[j] := by
              simp [getElem!_pos, hj1, ← Array.getElem_toList, hKL]
            rw [← hGet]
            exact eq_of_beq hAll
          simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, bindParallelVals]
          have hStep0 : DataLenEnvHolds layout
              (({ regs := [], minLen := [] } : DataLenEnv).setReg p0 k0)
              (({ vregs := fun _ => 0, mem := x.initMem, stackPtr := x.initStackSp,
                  rodataBase := x.rodataBase, rodataBytes := prog.rodata } : IRState).setVReg p0 x.ptr) := by
            refine dataLenEnv_setReg_sound
              ⟨hValid.hHeaders, fun _ => by simp [DataLenEnv.getReg, assocGet, PtrKindHolds],
               fun _ _ _ => by simp [DataLenEnv.getMinLen, assocGet]⟩ ?_
            rw [hk0Eq]
            exact hValid.hInputPtr
          exact fold_unknown_holds (rest.zip krest) _ _
            (fun kv hkv => hAllUnk kv.2 (List.of_mem_zip hkv).2) hStep0
    have hInv0 : CursorInv cert layout prog cert.entry (initCursor prog x b0) :=
      cursorInv_of_block_entry hEntryOk hBlk0 rfl hEnv0 (dataLenEnv_le_sound hB0Chk.2 hInitEnv)
        (by simp [initCursor, initFuncIRState, hValid.hRodata])
        (by simp [initCursor, initFuncIRState, hValid.hStackLo])
        (by simp [initCursor, initFuncIRState, hValid.hStackHi])
    have hInvC := segs_preserves_cursorInv hProg hValid.hMinSlots hCpi hReach hInv0
    refine ⟨?_, fun s rest hS => cursorInv_stmt_in_bounds hInvC hS⟩
    rcases hInvC with ⟨_, _, envC, _, _, _, _, hEnvC, _, _, _⟩
    exact ⟨envC, hEnvC⟩

/-- Checked compiler artifact bundled with a kernel-verified `DataLenBoundsCert` on `optProg`. -/
structure DataLenCheckedArtifact (expectedSize : Nat) (expectedSha256Hex : String) where
  artifact : CheckedArtifact expectedSize expectedSha256Hex
  cert     : DataLenBoundsCert
  hBounds  : checkDataLenBounds cert artifact.result.optProg = true

/-- Bridge theorem: every memory load/store executed by a `DataLenCheckedArtifact`'s optimized IR
    program starting from a valid serialized input state stays strictly inside SIMD-0460 account
    data bounds (`AccountDataAccessInBounds` / `Simd0460.StrictState.checkReadRegions`). -/
theorem DataLenCheckedArtifact.all_data_accesses_in_bounds {sz hex}
    (art : DataLenCheckedArtifact sz hex) {layout : DataLenLayout} {x : Input} {b0 : Block}
    {c : IRCursor}
    (hValid : ValidDataLenEntryState art.cert layout art.artifact.result.optProg x)
    (hCpi : CpiPreservesHeaders layout)
    (hBlk0 : findBlock? art.artifact.result.optProg.entry.blocks.toList 0 = some b0)
    (hReach : IRSegs art.artifact.result.optProg (initCursor art.artifact.result.optProg x b0) c)
    {s : Stmt} {rest : List Stmt} (hStmts : c.stmts = s :: rest) :
    StmtAccessInBounds layout.regions c.st s :=
  (checkDataLenBounds_sound art.hBounds hValid hCpi hBlk0 hReach).2 s rest hStmts

end LeanSVM.Compiler.DataLenBounds

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.DataLenBounds"
