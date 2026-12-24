/-
  LeanSVM.Compiler.DataLenBoundsSound
  Whole-program operational soundness (`checkDataLenBounds_sound`,
  `checkDataLenBounds_sound_no_cpi`), nested helper-call reachability (`IRReachWithCalls`), and
  certified-artifact wrapper (`DataLenCheckedArtifact`) for `checkDataLenBounds`
  (`aeyakovenko/lean-svm#136`).

  Proves that whenever `checkDataLenBounds cert prog = true` and execution starts from a valid
  serialized-input state (`ValidDataLenEntryState`), `DataLenEnvHolds` is preserved across every
  reachable cursor in BOTH `prog.entry` and every nested helper (`IRReachWithCalls`), under
  dynamic live account lengths (`layout.liveRegions c.st.mem`) — including across real
  length-changing CPIs (`CpiHostBounded layout x.hostState`) or with ZERO CPI premise when
  `funcHasNoCpi prog.entry = true` — and every executed memory load, store, and memory-accessing
  syscall satisfies `StmtAccessInBounds` (equivalently `Simd0460.StrictState.checkReadRegions`).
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

/-! ### 1. Inductive Cursor Invariant & Nested Helper Reachability -/

/-- Inductive execution invariant carried across `IRStep`, `IRSegs`, and `IRReachWithCalls`. -/
def CursorInv (cert : DataLenBoundsCert) (layout : DataLenLayout) (prog : Program)
    (h0 : SvmMeta) (noCpi : Bool) (fcert : FuncDataLenCert) (c : IRCursor) : Prop :=
  checkFuncDataLenBounds cert.minSlots prog.helpers.toList cert.helpers c.func fcert = true ∧
  c.env.cpiHandler = h0.cpiHandler ∧
  (noCpi = true → funcHasNoCpi c.func = true) ∧
  ∃ (blk : Block) (env envEnd : DataLenEnv),
    findBlock? c.func.blocks.toList c.bid = some blk ∧
    (∀ st ∈ c.stmts, st ∈ blk.stmts.toList) ∧
    checkAndStepStmts cert.minSlots fcert.rank prog.helpers.toList cert.helpers c.stmts env =
      some envEnd ∧
    TermEdgesOk c.func.blocks.toList fcert envEnd blk.term ∧
    DataLenEnvHolds layout env c.st ∧
    c.st.rodataBase = layout.rodataBase ∧
    65536 ≤ c.st.stackPtr.toNat ∧
    c.st.stackPtr.toNat + 4096 * fcert.rank + 66560 ≤ ACC_MEM_LO.toNat

/-- Nested IR reachability covering both intra-function `IRSegs` steps AND entry into called
    helper functions (`enterCall`). Unlike `IRSegs` alone (which big-steps `.call` and preserves
    `func`), `IRReachWithCalls` reaches every cursor inside every transitively invoked helper. -/
inductive IRReachWithCalls (p : Program) : IRCursor → IRCursor → Prop
  | refl (c : IRCursor) : IRReachWithCalls p c c
  | seg {a b c : IRCursor} :
      IRReachWithCalls p a b → IRSegs p b c → IRReachWithCalls p a c
  | enterCall {a c : IRCursor} {dst? : Option VReg} {lbl : String}
      {args : Array VReg} {rest : List Stmt} {hf : Func} {blk0 : Block} :
      IRReachWithCalls p a c →
      c.stmts = .call dst? lbl args :: rest →
      findHelper? p.helpers.toList lbl = some hf →
      args.size = hf.params.size →
      findBlock? hf.blocks.toList 0 = some blk0 →
      IRReachWithCalls p a
        { func := hf, bid := 0, stmts := blk0.stmts.toList
          st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem
            (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes
          env := c.env }

theorem irReachWithCalls_of_irSegs {p : Program} {a b : IRCursor} (h : IRSegs p a b) :
    IRReachWithCalls p a b :=
  .seg (.refl a) h

private theorem findBlock?_mem {blocks : List Block} {bid : BlockId} {blk : Block}
    (h : findBlock? blocks bid = some blk) : blk ∈ blocks ∧ blk.id = bid :=
  ⟨List.mem_of_find?_eq_some h, eq_of_beq (by simpa using List.find?_some h)⟩

private theorem findHelper?_mem {helpers : List Func} {lbl : String} {hf : Func}
    (h : findHelper? helpers lbl = some hf) : hf ∈ helpers ∧ hf.labelPrefix = lbl :=
  ⟨List.mem_of_find?_eq_some h, eq_of_beq (by simpa using List.find?_some h)⟩

private theorem funcHasNoCpi_not_cpi {f : Func} {bid : BlockId} {blk : Block}
    {dst? : Option VReg} {sym : String} {args : Array VReg}
    (hNo : funcHasNoCpi f = true)
    (hBlk : findBlock? f.blocks.toList bid = some blk)
    (hMem : .syscall dst? sym args ∈ blk.stmts.toList) :
    isCpiSyscall sym = false := by
  have hBlkMem := (findBlock?_mem hBlk).1
  simp only [funcHasNoCpi, List.all_eq_true] at hNo
  have hStmt := hNo blk hBlkMem (.syscall dst? sym args) hMem
  simpa using hStmt

private theorem cursorInv_of_block_entry {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {noCpi : Bool} {fcert : FuncDataLenCert}
    {c : IRCursor} {blk : Block} {env0 : DataLenEnv}
    (hFuncOk : checkFuncDataLenBounds cert.minSlots prog.helpers.toList cert.helpers c.func fcert = true)
    (hHnd : c.env.cpiHandler = h0.cpiHandler)
    (hNoCpi : noCpi = true → funcHasNoCpi c.func = true)
    (hBlk : findBlock? c.func.blocks.toList c.bid = some blk)
    (hStmtsEq : c.stmts = blk.stmts.toList)
    (hLookup : assocGet fcert.blocks c.bid = some env0)
    (hEnv : DataLenEnvHolds layout env0 c.st)
    (hRo : c.st.rodataBase = layout.rodataBase)
    (hStkLo : 65536 ≤ c.st.stackPtr.toNat)
    (hStkHi : c.st.stackPtr.toNat + 4096 * fcert.rank + 66560 ≤ ACC_MEM_LO.toNat) :
    CursorInv cert layout prog h0 noCpi fcert c := by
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
    refine ⟨hFuncOrig, hHnd, hNoCpi, blk, env0, envEnd, hBlk,
      fun st hst => hStmtsEq ▸ hst, hStmtsEq ▸ hStep, ?_, hEnv, hRo, hStkLo, hStkHi⟩
    cases ht : blk.term with
    | jmp _ _ =>
      rw [ht] at hBlkOk
      exact hBlkOk.2
    | ret _ =>
      rw [ht] at hBlkOk
      have h := hBlkOk.2
      simp only [Bool.and_eq_true] at h
      exact h
    | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ =>
      rw [ht] at hBlkOk
      have h := hBlkOk.2
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      exact ⟨fun hf => h.1.resolve_left fun hc => Bool.noConfusion (hc.symm.trans hf),
        fun hf => h.2.resolve_left fun hc => Bool.noConfusion (hc.symm.trans hf)⟩
    | unreach => trivial

/-- Calls and syscalls gain no walk facts. -/
private theorem checkAndStepStmt_call (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert)) (env : DataLenEnv) (dst? : Option VReg)
    (lbl : String) (args : Array VReg) :
    checkAndStepStmt numSlots curRank helpers helperCerts env (.call dst? lbl args) =
      checkAndStepStmtCore numSlots curRank helpers helperCerts env (.call dst? lbl args) :=
  by
    unfold checkAndStepStmt
    exact (congrArg (Option.map · _) (funext fun _ => rfl)).trans (congrFun Option.map_id _)

private theorem checkAndStepStmt_syscall (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert)) (env : DataLenEnv) (dst? : Option VReg)
    (sym : String) (args : Array VReg) :
    checkAndStepStmt numSlots curRank helpers helperCerts env (.syscall dst? sym args) =
      checkAndStepStmtCore numSlots curRank helpers helperCerts env (.syscall dst? sym args) :=
  by
    unfold checkAndStepStmt
    exact (congrArg (Option.map · _) (funext fun _ => rfl)).trans (congrFun Option.map_id _)

private def optSetReg (env : DataLenEnv) (dst? : Option VReg) (k : PtrKind) : DataLenEnv :=
  match dst? with
  | some d => env.setReg d k
  | none => env

/-- Writing the result of a call keeps the environment true. -/
private theorem callPost_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {dst? : Option VReg} {rv : UInt64} {mem' : UInt64 → UInt8} {k : PtrKind}
    {fact : Option WalkFact}
    (hBase : DataLenEnvHolds layout env { st with mem := mem' })
    (hKind : PtrKindHolds layout mem' rv k)
    (hFact : ∀ d f, dst? = some d → fact = some f → WalkHolds layout st.vregs rv f) :
    DataLenEnvHolds layout (callPost env dst? k fact) (hostResult st dst? rv mem') := by
  unfold callPost hostResult
  cases dst? with
  | none => exact hBase
  | some d =>
    have hSet := dataLenEnv_setReg_sound (d := d) (v := rv) hBase hKind
    cases hf : fact with
    | none => exact hSet
    | some f =>
      refine addWalk_sound hSet fun hne => ?_
      show WalkHolds layout ((st.setMem mem').setVReg d rv).vregs
        (((st.setMem mem').setVReg d rv).vregs d) f
      rw [IRState.setVReg_same]
      exact walkHolds_setVReg hne (hFact d f rfl hf)

/-- What the invariant says at a `ret` of a helper. -/
private theorem ret_facts {cert : DataLenBoundsCert} {layout : DataLenLayout} {prog : Program}
    {h0 : SvmMeta} {noCpi : Bool} {fcert : FuncDataLenCert} {c : IRCursor} {rv : UInt64}
    {mem' : UInt64 → UInt8} {env' : SvmMeta}
    (hInv : CursorInv cert layout prog h0 noCpi fcert c) (hRet : c.Ret rv mem' env') :
    PtrKindHolds layout mem' rv fcert.retKind ∧
    (∀ p, fcert.retAfter = some p → WalkHolds layout c.st.vregs rv (.after p)) ∧
    env'.cpiHandler = h0.cpiHandler := by
  rcases hInv with ⟨_, hHnd, _, blk, env, envEnd, hBlk, _, hStmts, hTerm, hEnv, _, _, _⟩
  rcases hRet with ⟨hNil, blkE, hBlkE, hEval, hMem, hEnvE⟩
  have hBlkEq : blkE = blk := Option.some.inj (hBlkE.symm.trans hBlk)
  subst hBlkEq
  rw [hNil] at hStmts
  have hEndEq : env = envEnd := Option.some.inj hStmts
  subst hEndEq
  cases ht : blkE.term with
  | ret v =>
    rw [ht] at hEval hTerm
    simp only [evalIRTerm, IRTermResult.ret.injEq] at hEval
    subst hEval
    refine ⟨hMem ▸ ptrKindLe_sound hTerm.1 (hEnv.hRegs v), fun p hp => ?_, hEnvE ▸ hHnd⟩
    have h := hTerm.2
    rw [hp] at h
    exact walkGet_sound hEnv.hWalk (by simpa using h)
  | jmp _ _ | unreach =>
    rw [ht] at hEval
    cases hEval
  | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ =>
    rw [ht] at hEval
    simp only [evalIRTerm] at hEval
    split at hEval
    all_goals cases hEval

/-- Any helper contract that a call satisfies holds of the callee's entry cursor, with
    `noCpi := true` (every checked helper is CPI-free). -/
private theorem callee_entry_of_contract {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {curRank : Nat} {c : IRCursor} {env : DataLenEnv}
    {lbl : String} {args : Array VReg} {hf : Func} {blk0 : Block}
    {q : String × FuncDataLenCert}
    (hProg : checkDataLenBounds cert prog = true)
    (hHelper : findHelper? prog.helpers.toList lbl = some hf)
    (hBlk0 : findBlock? hf.blocks.toList 0 = some blk0)
    (hMem : q ∈ cert.helpers)
    (hAcc' : (q.1 == lbl && callAccepts curRank env hf args q.2) = true)
    (hHnd : c.env.cpiHandler = h0.cpiHandler)
    (hEnv : DataLenEnvHolds layout env c.st)
    (hRo : c.st.rodataBase = layout.rodataBase)
    (hStkLo : 65536 ≤ c.st.stackPtr.toNat)
    (hStkHi : c.st.stackPtr.toNat + 4096 * curRank + 66560 ≤ ACC_MEM_LO.toNat) :
    CursorInv cert layout prog h0 true q.2
      { func := hf, bid := 0, stmts := blk0.stmts.toList
        st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem
          (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes
        env := c.env } := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hFindEq : prog.helpers.toList.find? (fun h => h.labelPrefix == lbl) = some hf := hHelper
  have hPred := hAcc'
  simp only [callAccepts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPred
  obtain ⟨hLbl, ⟨⟨⟨⟨⟨hRankLt, hPreOk⟩, hArgsSz⟩, hPkSz⟩, hArgsOk⟩, hMinOk⟩, hWalkOk⟩ := hPred
  have hProg' := hProg
  simp only [checkDataLenBounds, Bool.and_eq_true] at hProg'
  have hfAll := List.all_eq_true.mp hProg'.2 q hMem
  rw [hLbl, hFindEq] at hfAll
  simp only [Bool.and_eq_true] at hfAll
  obtain ⟨lbl', hc⟩ := q
  dsimp only at hRankLt hPreOk hArgsSz hPkSz hArgsOk hMinOk hfAll
  have hcFuncOk' := hfAll.2
  simp only [checkFuncDataLenBounds, Bool.and_eq_true] at hcFuncOk'
  rcases hcFuncOk' with ⟨⟨⟨⟨_, hContract⟩, hNoDupP⟩, hBlk0Chk⟩, _⟩
  rw [show findBlockById? hf.blocks.toList 0 = some blk0 from hBlk0] at hBlk0Chk
  cases hEnv0 : assocGet hc.blocks 0 with
  | none => simp [hEnv0] at hBlk0Chk
  | some env0 =>
    rw [hEnv0] at hBlk0Chk
    simp only [Bool.and_eq_true] at hBlk0Chk
    have hPreCpiH : hc.paramPreCpi = true → layout.InitHeadersIntact c.st.mem := by
      intro hPc
      simp only [hPc, Bool.not_true, Bool.false_or] at hPreOk
      exact hEnv.hPreCpi hPreOk
    have hKinds : DataLenEnvHolds layout
        (DataLenEnv.ofParams hf.params hc.paramKinds hc.paramMinLens hc.paramPreCpi)
        (initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
          c.st.rodataBase c.st.rodataBytes) := by
      have hIxH : hc.paramPreCpi = true → layout.IxHeadersIntact c.st.mem := by
        intro hPc
        simp only [hPc, Bool.not_true, Bool.false_or] at hPreOk
        exact hEnv.hIxPre hPreOk
      refine ofParams_sound (by simp [hArgsSz]) hPkSz hNoDupP hEnv.hLive hPreCpiH hIxH ?_ ?_
      · intro i hi
        have hAll := List.all_eq_true.mp hArgsOk i (List.mem_range.mpr (by omega))
        have hLe := ptrKindLe_sound hAll (hEnv.hRegs args[i]!)
        have hiA : i < args.size := by omega
        have hiK : i < hc.paramKinds.size := by omega
        simpa [hiA, hiK] using hLe
      · intro p hp s hs
        have hm := of_decide_eq_true (List.all_eq_true.mp hMinOk p hp)
        exact Nat.le_trans hm (hEnv.hMinLen p.1 s hs)
    have hInitEnv : DataLenEnvHolds layout (entryEnv hf hc)
        (initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
          c.st.rodataBase c.st.rodataBytes) := by
      refine addWalks_sound hc.paramWalk _ hKinds fun p hp r hr => ?_
      have hA := List.all_eq_true.mp hWalkOk p hp
      cases ha : args[p.1]? with
      | none => simp [ha] at hA
      | some a =>
        rw [ha] at hA
        obtain ⟨g, hF, hSat⟩ := (Option.any_eq_true _ _).mp hA
        have hZip : (r, a) ∈ hf.params.toList.zip args.toList :=
          List.mem_of_getElem? (i := p.1) (List.getElem?_zip_eq_some.mpr
            ⟨(Array.getElem?_toList ..).trans hr, (Array.getElem?_toList ..).trans ha⟩)
        have hVal : (initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem
            (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes).vregs r = c.st.vregs a :=
          bindParallelVals_at c.st.vregs hf.params.toList args.toList _ hNoDupP r a hZip
        rw [hVal]
        exact argFact_sound hEnv hF hSat _ fun q hq =>
          bindParallelVals_at c.st.vregs hf.params.toList args.toList _ hNoDupP q.1 q.2 hq
    have hSpPlus : (c.st.stackPtr + 4096).toNat = c.st.stackPtr.toNat + 4096 := by
      rw [UInt64.toNat_add, show (4096 : UInt64).toNat = 4096 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    exact cursorInv_of_block_entry hfAll.2 hHnd (fun _ => hfAll.1)
      hBlk0 rfl hEnv0 (dataLenEnv_le_sound hBlk0Chk.2 hInitEnv)
      (by simp [initFuncIRState, hRo])
      (by simp only [initFuncIRState, bindParallelVals_stackPtr, hSpPlus]
          omega)
      (by simp only [initFuncIRState, bindParallelVals_stackPtr, hSpPlus]
          have hMul : 4096 * hc.rank + 4096 ≤ 4096 * curRank := by omega
          omega)

/-- An accepted `.call` statement selects a contract `hc` under which the callee's entry cursor
    satisfies `CursorInv`. -/
private theorem callee_entry_of_step {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {curRank : Nat} {c : IRCursor} {env env1 : DataLenEnv}
    {dst? : Option VReg} {lbl : String} {args : Array VReg}
    {hf : Func} {blk0 : Block}
    (hProg : checkDataLenBounds cert prog = true)
    (hHelper : findHelper? prog.helpers.toList lbl = some hf)
    (hBlk0 : findBlock? hf.blocks.toList 0 = some blk0)
    (hOne : checkAndStepStmt cert.minSlots curRank prog.helpers.toList cert.helpers
      env (.call dst? lbl args) = some env1)
    (hHnd : c.env.cpiHandler = h0.cpiHandler)
    (hEnv : DataLenEnvHolds layout env c.st)
    (hRo : c.st.rodataBase = layout.rodataBase)
    (hStkLo : 65536 ≤ c.st.stackPtr.toNat)
    (hStkHi : c.st.stackPtr.toNat + 4096 * curRank + 66560 ≤ ACC_MEM_LO.toNat) :
    ∃ (hc : FuncDataLenCert),
      callPost env dst? hc.retKind (callFact curRank env cert.helpers hf lbl args) = env1 ∧
      CursorInv cert layout prog h0 true hc
        { func := hf, bid := 0, stmts := blk0.stmts.toList
          st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem
            (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes
          env := c.env } := by
  simp only [checkAndStepStmt_call, checkAndStepStmtCore] at hOne
  have hFindEq : prog.helpers.toList.find? (fun h => h.labelPrefix == lbl) = some hf := hHelper
  rw [hFindEq] at hOne
  dsimp only at hOne
  cases hHc : cert.helpers.find?
      (fun p => p.1 == lbl && callAccepts curRank env hf args p.2) with
  | none => simp [hHc] at hOne
  | some q =>
    rw [hHc] at hOne
    exact ⟨q.2, Option.some.inj hOne, callee_entry_of_contract hProg hHelper hBlk0
      (List.mem_of_find?_eq_some hHc) (List.find?_some (p := fun p : String × FuncDataLenCert =>
        p.1 == lbl && callAccepts curRank env hf args p.2) hHc) hHnd hEnv hRo hStkLo hStkHi⟩

/-- `callee_entry_of_step` at a cursor satisfying `CursorInv`, for `IRReachWithCalls`. -/
private theorem callee_entry_cursorInv {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {noCpi : Bool} {fcert : FuncDataLenCert} {c : IRCursor}
    {dst? : Option VReg} {lbl : String} {args : Array VReg} {rest : List Stmt}
    {hf : Func} {blk0 : Block}
    (hProg : checkDataLenBounds cert prog = true)
    (hInv : CursorInv cert layout prog h0 noCpi fcert c)
    (hStmtsEq : c.stmts = .call dst? lbl args :: rest)
    (hHelper : findHelper? prog.helpers.toList lbl = some hf)
    (hBlk0 : findBlock? hf.blocks.toList 0 = some blk0) :
    ∃ (hc : FuncDataLenCert),
      CursorInv cert layout prog h0 true hc
        { func := hf, bid := 0, stmts := blk0.stmts.toList
          st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem
            (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes
          env := c.env } := by
  rcases hInv with ⟨_, hHnd, _, _, env, _, _, _, hStmts, _, hEnv, hRo, hStkLo, hStkHi⟩
  rw [hStmtsEq] at hStmts
  simp only [checkAndStepStmts] at hStmts
  cases hOne : checkAndStepStmt cert.minSlots fcert.rank prog.helpers.toList cert.helpers
      env (.call dst? lbl args) with
  | none => simp [hOne] at hStmts
  | some env1 =>
    obtain ⟨hc, _, h⟩ := callee_entry_of_step hProg hHelper hBlk0 hOne hHnd hEnv hRo hStkLo hStkHi
    exact ⟨hc, h⟩

/-! ### 2. Mutual `IRStep` / `IRSegs` Invariant & Header Preservation -/

private theorem headersAgree_trans {layout : DataLenLayout} {m1 m2 m3 : UInt64 → UInt8}
    (h12 : layout.HeadersAgree m1 m2) (h23 : layout.HeadersAgree m2 m3) :
    layout.HeadersAgree m1 m3 :=
  ⟨fun s hs => ⟨(h23.1 s hs).1.trans (h12.1 s hs).1, (h23.1 s hs).2.trans (h12.1 s hs).2⟩,
    h23.2.1.trans h12.2.1, h23.2.2.trans h12.2.2⟩

private theorem hostResult_envHolds {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {dst? : Option VReg} {rv : UInt64} {mem' : UInt64 → UInt8}
    (hBase : DataLenEnvHolds layout env { st with mem := mem' }) :
    DataLenEnvHolds layout (optSetReg env dst? .unknown) (hostResult st dst? rv mem') := by
  unfold hostResult optSetReg
  cases dst? with
  | none => exact hBase
  | some d => exact dataLenEnv_setReg_sound hBase trivial

/-- Reflexive-transitive closure `IRSegs` preserves `CursorInv` AND (for any CPI-free function,
    including every helper!) preserves `layout.HeadersAgree` across execution. -/
theorem segs_preserves_cursorInv_and_headers {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta}
    (hProg : checkDataLenBounds cert prog = true)
    (hMin : cert.minSlots ≤ layout.slots.length)
    {a b : IRCursor} (hSegs : IRSegs prog a b) :
    ∀ {noCpi : Bool} {fcert : FuncDataLenCert},
      (noCpi = true ∨ CpiHostBounded layout h0) →
      CursorInv cert layout prog h0 noCpi fcert a →
      CursorInv cert layout prog h0 noCpi fcert b ∧
      (noCpi = true → layout.HeadersAgree a.st.mem b.st.mem) := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  refine @IRSegs.rec prog
    (motive_1 := fun a b _ => ∀ {noCpi : Bool} {fcert : FuncDataLenCert},
      (noCpi = true ∨ CpiHostBounded layout h0) →
      CursorInv cert layout prog h0 noCpi fcert a →
      CursorInv cert layout prog h0 noCpi fcert b ∧
      (noCpi = true → layout.HeadersAgree a.st.mem b.st.mem))
    (motive_2 := fun a b _ => ∀ {noCpi : Bool} {fcert : FuncDataLenCert},
      (noCpi = true ∨ CpiHostBounded layout h0) →
      CursorInv cert layout prog h0 noCpi fcert a →
      CursorInv cert layout prog h0 noCpi fcert b ∧
      (noCpi = true → layout.HeadersAgree a.st.mem b.st.mem))
    ?_ ?_ ?_ ?_ ?_ ?_ a b hSegs
  · intro c s rest st1 hStmtsEq _ hEval noCpi fcert _ hInv
    rcases hInv with ⟨hFuncOk, hHnd, hNoCpi, blk, env, envEnd, hBlk, hSub, hStmts, hTerm,
      hEnv, hRo, hStkLo, hStkHi⟩
    rw [hStmtsEq] at hStmts
    simp only [checkAndStepStmts] at hStmts
    cases hOne : checkAndStepStmt cert.minSlots fcert.rank prog.helpers.toList cert.helpers
        env s with
    | none => simp [hOne] at hStmts
    | some env1 =>
      rw [hOne] at hStmts
      have ⟨_, hEnv1, hSp1, hRo1, hHa⟩ := step_preserves_env hMin hEnv hRo hStkLo
        (by omega) hOne hEval
      exact ⟨⟨hFuncOk, hHnd, hNoCpi, blk, env1, envEnd, hBlk,
        fun st hst => hSub st (hStmtsEq ▸ List.mem_cons_of_mem s hst),
        hStmts, hTerm, hEnv1, hRo1 ▸ hRo, hSp1 ▸ hStkLo, hSp1 ▸ hStkHi⟩, fun _ => hHa⟩
  · intro c dst? sym args rest rv mem' env' hStmtsEq hCall noCpi fcert hCpiOrNo hInv
    rcases hInv with ⟨hFuncOk, hHnd, hNoCpi, blk, env, envEnd, hBlk, hSub, hStmts, hTerm,
      hEnv, hRo, hStkLo, hStkHi⟩
    rw [hStmtsEq] at hStmts
    simp only [checkAndStepStmts] at hStmts
    cases hOne : checkAndStepStmt cert.minSlots fcert.rank prog.helpers.toList cert.helpers
        env (.syscall dst? sym args) with
    | none => simp [hOne] at hStmts
    | some env1 =>
      rw [hOne] at hStmts
      simp only [checkAndStepStmt_syscall,
      checkAndStepStmtCore] at hOne
      have hSp : (hostResult c.st dst? rv mem').stackPtr = c.st.stackPtr := by
        cases dst?
        all_goals rfl
      have hRo' : (hostResult c.st dst? rv mem').rodataBase = c.st.rodataBase := by
        cases dst?
        all_goals rfl
      have hMemEq : (hostResult c.st dst? rv mem').mem = mem' := by
        cases dst?
        all_goals rfl
      have hSub' : ∀ st ∈ rest, st ∈ blk.stmts.toList :=
        fun st hst => hSub st (hStmtsEq ▸ List.mem_cons_of_mem _ hst)
      have mkNonCpi : layout.HeadersAgree c.st.mem mem' ∧ env'.cpiHandler = c.env.cpiHandler →
          optSetReg env dst? .unknown = env1 →
          CursorInv cert layout prog h0 noCpi fcert
            { c with stmts := rest, st := hostResult c.st dst? rv mem', env := env' } ∧
          (noCpi = true → layout.HeadersAgree c.st.mem (hostResult c.st dst? rv mem').mem) := by
        intro ⟨hHa, hHnd'⟩ hEq1
        rw [← hEq1] at hStmts
        exact ⟨⟨hFuncOk, hHnd'.trans hHnd, hNoCpi, blk, _, envEnd, hBlk, hSub',
          hStmts, hTerm, hostResult_envHolds (dataLenEnv_setMem_of_headersAgree hEnv hHa),
          hRo' ▸ hRo, hSp ▸ hStkLo, hSp ▸ hStkHi⟩, fun _ => by simpa [hMemEq] using hHa⟩
      split at hOne
      · rename_i hPure
        exact mkNonCpi (syscall_non_cpi_preserves hEnv hCall (Or.inl hPure))
          (Option.some.inj hOne)
      · split at hOne
        · rename_i hMemR
          split at hOne
          · split at hOne
            · split at hOne
              · exact mkNonCpi (syscall_non_cpi_preserves hEnv hCall (Or.inr (Or.inl hMemR)))
                  (Option.some.inj hOne)
              · cases hOne
            · cases hOne
          · cases hOne
        · split at hOne
          · rename_i hStkSym
            split at hOne
            · rename_i h0Arg
              split at hOne
              · rename_i hStkReg
                exact mkNonCpi (syscall_non_cpi_preserves hEnv hCall
                  (Or.inr (Or.inr ⟨hStkSym, h0Arg, eq_of_beq hStkReg⟩))) (Option.some.inj hOne)
              · cases hOne
            · cases hOne
          · split at hOne
            · rename_i hCpiSym
              rcases hCpiOrNo with rfl | hCpi
              · have hNotCpi := funcHasNoCpi_not_cpi (hNoCpi rfl) hBlk
                  (hSub _ (hStmtsEq ▸ List.mem_cons_self))
                rw [hNotCpi] at hCpiSym
                cases hCpiSym
              · have hEq1 : optSetReg env.scrubDataLen dst? .unknown = env1 :=
                  Option.some.inj hOne
                have hSymEq : sym = "sol_invoke_signed_c" := eq_of_beq hCpiSym
                subst hSymEq
                have hLive' := hCpi (evalCallArgs c.st args) c.st.mem c.env rv mem' env'
                  hHnd hCall hEnv.hLive
                have hHnd' := (syscall_cpi_preserves_handler hCall).trans hHnd
                rw [← hEq1] at hStmts
                refine ⟨⟨hFuncOk, hHnd', hNoCpi, blk, _, envEnd, hBlk, hSub', hStmts, hTerm,
                  hostResult_envHolds (scrubDataLen_holds hEnv hLive'),
                  hRo' ▸ hRo, hSp ▸ hStkLo, hSp ▸ hStkHi⟩, fun hNoT => ?_⟩
                have hNotCpi := funcHasNoCpi_not_cpi (hNoCpi hNoT) hBlk
                  (hSub _ (hStmtsEq ▸ List.mem_cons_self))
                rw [hNotCpi] at hCpiSym
                cases hCpiSym
            · cases hOne
  · intro c dst? lbl args rest hf blk0 ce rv mem' env' hStmtsEq hHelper _ hBlk0
      _ hRet ihSegs noCpi fcert _ hInv
    have hInvOrig := hInv
    rcases hInv with ⟨hFuncOk, hHnd, hNoCpi, blk, env, envEnd, hBlk, hSub, hStmts, hTerm,
      hEnv, hRo, hStkLo, hStkHi⟩
    rw [hStmtsEq] at hStmts
    simp only [checkAndStepStmts] at hStmts
    cases hOne : checkAndStepStmt cert.minSlots fcert.rank prog.helpers.toList cert.helpers
        env (.call dst? lbl args) with
    | none => simp [hOne] at hStmts
    | some env1 =>
      rw [hOne] at hStmts
      obtain ⟨hc, hEnv1Eq, hCalleeInv0⟩ :=
        callee_entry_of_step hProg hHelper hBlk0 hOne hHnd hEnv hRo hStkLo hStkHi
      rw [← hEnv1Eq] at hStmts
      have ⟨hCeInv, hCeHa⟩ := ihSegs (noCpi := true) (Or.inl rfl) hCalleeInv0
      have ⟨hRetKind, _, hHndPost⟩ := ret_facts hCeInv hRet
      have hHaMem : layout.HeadersAgree c.st.mem mem' := by
        have h1 := hCeHa rfl
        simpa [initFuncIRState, bindParallelVals_mem, hRet.2.choose_spec.2.2.1] using h1
      have hBase := dataLenEnv_setMem_of_headersAgree hEnv hHaMem
      have hSub' : ∀ st ∈ rest, st ∈ blk.stmts.toList :=
        fun st hst => hSub st (hStmtsEq ▸ List.mem_cons_of_mem _ hst)
      have hFact : ∀ d f, dst? = some d →
          callFact fcert.rank env cert.helpers hf lbl args = some f →
          WalkHolds layout c.st.vregs rv f := by
        intro _ f _ hf'
        unfold callFact at hf'
        split at hf'
        · rename_i hAny
          obtain ⟨q, hMem, hq⟩ := List.any_eq_true.mp hAny
          simp only [Bool.and_eq_true] at hq
          obtain ⟨⟨hLbl, hSome⟩, hAcc'⟩ := hq
          have hEntry := callee_entry_of_contract (c := c) hProg hHelper hBlk0 hMem
            (by
              rw [hLbl, hAcc']
              rfl) hHnd hEnv hRo hStkLo hStkHi
          have ⟨hCe2, _⟩ := ihSegs (noCpi := true) (Or.inl rfl) hEntry
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hSome
          have hChk := hEntry.1
          simp only [checkFuncDataLenBounds, Bool.and_eq_true] at hChk
          obtain ⟨⟨⟨⟨_, hContract⟩, hNoDupP⟩, _⟩, _⟩ := hChk
          obtain ⟨hP0, hNW⟩ := neverWritten_of_contractOk hContract hp
          cases ha : args[0]? with
          | none => simp [ha] at hf'
          | some a =>
            rw [ha] at hf'
            have hZip : (p, a) ∈ hf.params.toList.zip args.toList :=
              List.mem_of_getElem? (i := 0) (List.getElem?_zip_eq_some.mpr
                ⟨(Array.getElem?_toList ..).trans hP0, (Array.getElem?_toList ..).trans ha⟩)
            have hVal : (initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem
                (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes).vregs p =
                c.st.vregs a :=
              bindParallelVals_at c.st.vregs hf.params.toList args.toList _ hNoDupP p a hZip
            have hKeep := segs_keeps (v := c.st.vregs a) hNW ‹IRSegs prog _ ce›
              ⟨rfl, (hNW blk0 (List.mem_of_find?_eq_some hBlk0)).2, hVal⟩
            obtain ⟨i, s, hs, hbase, hB⟩ := (ret_facts hCe2 hRet).2.1 p hp
            exact afterFact_sound hEnv hf' ⟨i, s, hs, hKeep.2.2.symm.trans hbase, hB⟩
        · cases hf'
      exact ⟨⟨hFuncOk, hHndPost, hNoCpi, blk, _, envEnd, hBlk, hSub', hStmts, hTerm,
        callPost_sound hBase hRetKind hFact,
        by
          cases dst?
          all_goals exact hRo,
        by
          cases dst?
          all_goals exact hStkLo,
        by
          cases dst?
          all_goals exact hStkHi⟩, fun _ => by
          cases dst?
          all_goals exact hHaMem⟩
  · intro c blkJ tb tgt args hStmtsEq hBlkJ hEval hTb _ noCpi fcert _ hInv
    rcases hInv with ⟨hFuncOk, hHnd, hNoCpi, blk, env, envEnd, hBlk, _, hStmts, hTerm,
      hEnv, hRo, hStkLo, hStkHi⟩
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
      exact ⟨cursorInv_of_block_entry hFuncOk hHnd hNoCpi hTb rfl hDst
        (dataLenEnv_le_sound hEdge.2 hBound)
        (by simp [LowerProofs.bindBlockParams, hRo])
        (by simp [LowerProofs.bindBlockParams, hStkLo])
        (by simp [LowerProofs.bindBlockParams, hStkHi]),
        fun _ => by
          rw [show (LowerProofs.bindBlockParams tb.params args c.st).mem = c.st.mem by
            simp [LowerProofs.bindBlockParams, bindParallelVals_mem]]
          exact DataLenLayout.HeadersAgree.refl _ _⟩
  · intro _ _ _ _ hInv
    exact ⟨hInv, fun _ => DataLenLayout.HeadersAgree.refl _ _⟩
  · intro _ _ _ _ _ ih1 ihRest _ _ hCpiOrNo hInv
    have ⟨hInv1, hHa1⟩ := ih1 hCpiOrNo hInv
    have ⟨hInv2, hHa2⟩ := ihRest hCpiOrNo hInv1
    exact ⟨hInv2, fun hNo => headersAgree_trans (hHa1 hNo) (hHa2 hNo)⟩

/-- Nested reachability `IRReachWithCalls` (entry + all called helpers) preserves `CursorInv`. -/
theorem reachWithCalls_preserves_cursorInv {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta}
    (hProg : checkDataLenBounds cert prog = true)
    (hMin : cert.minSlots ≤ layout.slots.length)
    {a b : IRCursor} (hReach : IRReachWithCalls prog a b) :
    ∀ {noCpi : Bool} {fcert : FuncDataLenCert},
      (noCpi = true ∨ CpiHostBounded layout h0) →
      CursorInv cert layout prog h0 noCpi fcert a →
      ∃ fcert',
        CursorInv cert layout prog h0 true fcert' b ∨
        (CpiHostBounded layout h0 ∧ CursorInv cert layout prog h0 false fcert' b) := by
  induction hReach with
  | refl =>
    intro noCpi fcert hCpiOrNo hInv
    cases noCpi with
    | true => exact ⟨fcert, Or.inl hInv⟩
    | false =>
      rcases hCpiOrNo with hF | hCpi
      · cases hF
      · exact ⟨fcert, Or.inr ⟨hCpi, hInv⟩⟩
  | seg _ hSeg ih =>
    intro noCpi fcert hCpiOrNo hInv
    obtain ⟨fcert1, h1 | ⟨hCpi, h1⟩⟩ := ih hCpiOrNo hInv
    · exact ⟨fcert1, Or.inl (segs_preserves_cursorInv_and_headers hProg hMin hSeg (Or.inl rfl) h1).1⟩
    · exact ⟨fcert1, Or.inr ⟨hCpi,
        (segs_preserves_cursorInv_and_headers hProg hMin hSeg (Or.inr hCpi) h1).1⟩⟩
  | enterCall _ hStmtsEq hHelper _ hBlk0 ih =>
    intro noCpi fcert hCpiOrNo hInv
    obtain ⟨fcert1, h1 | ⟨_, h1⟩⟩ := ih hCpiOrNo hInv
    · obtain ⟨hc, hCalleeInv⟩ := callee_entry_cursorInv hProg h1 hStmtsEq hHelper hBlk0
      exact ⟨hc, Or.inl hCalleeInv⟩
    · obtain ⟨hc, hCalleeInv⟩ := callee_entry_cursorInv hProg h1 hStmtsEq hHelper hBlk0
      exact ⟨hc, Or.inl hCalleeInv⟩

/-- Any cursor satisfying `CursorInv` whose next statement is `s` obeys `StmtAccessInBounds`
    against the dynamic live account regions `layout.liveRegions c.st.mem`. -/
theorem cursorInv_stmt_in_bounds {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {noCpi : Bool} {fcert : FuncDataLenCert}
    {c : IRCursor} {s : Stmt} {rest : List Stmt}
    (hInv : CursorInv cert layout prog h0 noCpi fcert c) (hStmtsEq : c.stmts = s :: rest) :
    StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s := by
  rcases hInv with ⟨_, _, _, _, env, _, _, _, hStmts, _, hEnv, _, hStkLo, hStkHi⟩
  rw [hStmtsEq] at hStmts
  simp only [checkAndStepStmts] at hStmts
  cases hOne : checkAndStepStmt cert.minSlots fcert.rank prog.helpers.toList cert.helpers
      env s with
  | none => simp [hOne] at hStmts
  | some env1 =>
    obtain ⟨env2, hOne⟩ : ∃ e, checkAndStepStmtCore cert.minSlots fcert.rank prog.helpers.toList
        cert.helpers env s = some e :=
      let ⟨e, he, _⟩ := Option.map_eq_some_iff.mp hOne
      ⟨e, he⟩
    have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hStkHi0 : c.st.stackPtr.toNat + 66560 ≤ ACC_MEM_LO.toNat := by omega
    cases s with
    | load sz d base off =>
      simp only [checkAndStepStmtCore] at hOne
      split at hOne
      · cases hOne
      rename_i hOk
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true] at hOk
      rcases hOk with ⟨hMa, _⟩ | hWalk
      · have ⟨_, hEnv', hMa', _⟩ := checkMemAccess_worst hEnv hMa
        exact checkMemAccess_sound hEnv' hMa'
      · exact walkReadOk_sound hEnv hWalk
    | store sz base off _ | storeImm sz base off _ =>
      simp only [checkAndStepStmtCore] at hOne
      cases hMa : checkMemAccess env true ((env.getReg base).worst off.toInt) off.toInt
          (rodataStride sz) with
      | false => simp [hMa] at hOne
      | true =>
        have ⟨_, hEnv', hMa', _⟩ := checkMemAccess_worst hEnv hMa
        exact checkMemAccess_sound hEnv' hMa'
    | loadStack sz _ off | storeStack sz off _ | storeStackImm sz off _ =>
      have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
      have hoLe : off.toInt < 32768 := Int16.toInt_lt off
      have hw8 := rodataStride_le_8 sz
      have hAddr := signExt16_add_toNat (a := c.st.stackPtr) (off := off) (by omega) (by omega)
      exact access_in_bounds_below_acc (by omega)
    | syscall dst? sym args =>
      simp only [StmtAccessInBounds]
      simp only [checkAndStepStmtCore] at hOne
      by_cases hMemR : isMemReadSyscall sym = true
      · simp only [hMemR, ↓reduceIte]
        have hNotPure : isPureSyscall sym = false := by
          simp only [isMemReadSyscall, Bool.or_eq_true, beq_iff_eq] at hMemR
          rcases hMemR with rfl | rfl
          all_goals rfl
        simp only [hNotPure, Bool.false_eq_true, ↓reduceIte, hMemR] at hOne
        split at hOne
        · rename_i h1
          cases hk1 : env.getReg args[1] with
          | constVal lenVal =>
            rw [hk1] at hOne
            by_cases hChk : (decide (lenVal.toNat ≤ 1024) &&
                checkMemAccess env false (env.getReg args[0]) 0 lenVal.toNat) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
              have hLenEq : c.st.vregs args[1] = lenVal := by
                have hr := hEnv.hRegs args[1]
                rw [hk1] at hr
                exact hr
              have hMa : checkMemAccess env false (env.getReg args[0]) (0 : Int16).toInt
                  lenVal.toNat = true := hChk.2
              have hSound := checkMemAccess_sound_width hChk.1 hEnv hMa
              have hZero : c.st.vregs args[0] + signExt16 (0 : Int16) = c.st.vregs args[0] := by
                rw [show signExt16 (0 : Int16) = 0 from rfl, UInt64.add_zero]
              refine ⟨h1, ?_⟩
              simpa [hLenEq, hZero] using hSound
            · simp only [hChk] at hOne
              cases hOne
          | _ =>
            rw [hk1] at hOne
            cases hOne
        · cases hOne
      · simp only [hMemR]
        by_cases hStkSym : isStackOutSyscall sym = true
        · simp only [hStkSym, ↓reduceIte]
          have hNotPure : isPureSyscall sym = false := by
            simp only [isStackOutSyscall, Bool.or_eq_true, beq_iff_eq] at hStkSym
            rcases hStkSym with rfl | rfl
            all_goals rfl
          simp only [hNotPure, Bool.false_eq_true, ↓reduceIte, hMemR, hStkSym] at hOne
          split at hOne
          · rename_i h0Arg
            split at hOne
            · rename_i hStkReg
              have hReg0 : env.getReg args[0] = .stackPtr := eq_of_beq hStkReg
              have hPtr := hEnv.hRegs args[0]
              rw [hReg0] at hPtr
              rcases hPtr with ⟨_, hPtrHi⟩
              refine ⟨h0Arg, access_in_bounds_below_acc ?_⟩
              split
              all_goals omega
            · cases hOne
          · cases hOne
        · simp only [hStkSym]
          trivial
    | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _
    | neg64 _ _ | cmp _ _ _ _ | stackAddr _ _ | call _ _ _ | rodataLoad _ _ _ _ _ => trivial

/-! ### 3. Main Soundness Theorems & Certified Artifact Wrapper -/

theorem entry_cursorInv_of_env {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {noCpi : Bool} {args : List UInt64}
    (hProg : checkDataLenBounds cert prog = true)
    (hValid : ValidDataLenMemState cert layout prog x)
    (hInit : DataLenEnvHolds layout
      (DataLenEnv.ofParams prog.entry.params cert.entry.paramKinds cert.entry.paramMinLens
        cert.entry.paramPreCpi)
      (initFuncIRState prog.entry args x.initMem x.initStackSp x.rodataBase prog.rodata))
    (hNoCpi : noCpi = true → funcHasNoCpi prog.entry = true)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0) :
    CursorInv cert layout prog x.hostState noCpi cert.entry
      { initCursor prog x b0 with
        st := initFuncIRState prog.entry args x.initMem x.initStackSp x.rodataBase prog.rodata } := by
  have hProg' := hProg
  simp only [checkDataLenBounds, Bool.and_eq_true] at hProg'
  rcases hProg' with ⟨⟨hAbi, hEntryOk⟩, _⟩
  have hPw : cert.entry.paramWalk = [] := by
    simp only [checkEntryAbi, Bool.and_eq_true, List.isEmpty_iff] at hAbi
    exact hAbi.1.1.1.2
  have hEntryEnv : entryEnv prog.entry cert.entry =
      DataLenEnv.ofParams prog.entry.params cert.entry.paramKinds cert.entry.paramMinLens
        cert.entry.paramPreCpi := by
    unfold entryEnv
    rw [hPw]
    rfl
  have hEntryOk' := hEntryOk
  simp only [checkFuncDataLenBounds, Bool.and_eq_true] at hEntryOk'
  rcases hEntryOk' with ⟨⟨⟨_, _⟩, hB0Chk⟩, _⟩
  rw [show findBlockById? prog.entry.blocks.toList 0 = some b0 from hBlk0] at hB0Chk
  cases hEnv0 : assocGet cert.entry.blocks 0 with
  | none => simp [hEnv0] at hB0Chk
  | some env0 =>
    rw [hEnv0] at hB0Chk
    simp only [Bool.and_eq_true] at hB0Chk
    rw [hEntryEnv] at hB0Chk
    exact cursorInv_of_block_entry hEntryOk rfl hNoCpi hBlk0 rfl hEnv0
      (dataLenEnv_le_sound hB0Chk.2 hInit)
      (by simp [initFuncIRState, hValid.hRodata])
      (by simp [initFuncIRState, hValid.hStackLo])
      (by simp [initFuncIRState, hValid.hStackHi])

private theorem entry_cursorInv {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {noCpi : Bool}
    (hProg : checkDataLenBounds cert prog = true)
    (hValid : ValidDataLenEntryState cert layout prog x)
    (hNoCpi : noCpi = true → funcHasNoCpi prog.entry = true)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0) :
    CursorInv cert layout prog x.hostState noCpi cert.entry (initCursor prog x b0) := by
  have hProg' := hProg
  simp only [checkDataLenBounds, Bool.and_eq_true] at hProg'
  exact entry_cursorInv_of_env hProg hValid.toValidDataLenMemState
    (entry_init_env_holds hProg'.1.1 hValid) hNoCpi hBlk0

theorem conclude_sound {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {c : IRCursor} {fcert : FuncDataLenCert}
    (hInvC : CursorInv cert layout prog h0 true fcert c ∨
      (CpiHostBounded layout h0 ∧ CursorInv cert layout prog h0 false fcert c)) :
    (∃ env, DataLenEnvHolds layout env c.st) ∧
    (∀ s rest, c.stmts = s :: rest → StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s) := by
  rcases hInvC with hInv | ⟨_, hInv⟩
  · refine ⟨?_, fun s rest hS => cursorInv_stmt_in_bounds hInv hS⟩
    rcases hInv with ⟨_, _, _, _, envC, _, _, _, _, _, hEnvC, _, _, _⟩
    exact ⟨envC, hEnvC⟩
  · refine ⟨?_, fun s rest hS => cursorInv_stmt_in_bounds hInv hS⟩
    rcases hInv with ⟨_, _, _, _, envC, _, _, _, _, _, hEnvC, _, _, _⟩
    exact ⟨envC, hEnvC⟩

/-- **Main IR Operational Soundness Theorem (`checkDataLenBounds_sound`)**:
    If `checkDataLenBounds cert prog = true`, `x` is a valid `serializeTx` entry state under
    `layout`, and `x.hostState`'s CPI handler keeps every slot's dynamic length `≤ s.reserved`
    (`CpiHostBounded layout x.hostState`, allowing real length-changing CPIs!), then for EVERY
    reachable cursor `c` in `prog.entry` OR any nested helper (`IRReachWithCalls`):
    1. `∃ env, DataLenEnvHolds layout env c.st`, AND
    2. Whenever `c.stmts = s :: rest`, `StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s`
       holds against live runtime account lengths (equivalently `Simd0460.StrictState.checkReadRegions`). -/
theorem checkDataLenBounds_sound {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {c : IRCursor}
    (hProg : checkDataLenBounds cert prog = true)
    (hValid : ValidDataLenEntryState cert layout prog x)
    (hCpi : CpiHostBounded layout x.hostState)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0)
    (hReach : IRReachWithCalls prog (initCursor prog x b0) c) :
    (∃ env, DataLenEnvHolds layout env c.st) ∧
    (∀ s rest, c.stmts = s :: rest → StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s) := by
  have hInv0 := entry_cursorInv (noCpi := false) hProg hValid (fun h => by cases h) hBlk0
  obtain ⟨_, hInvC⟩ :=
    reachWithCalls_preserves_cursorInv hProg hValid.hMinSlots hReach (Or.inr hCpi) hInv0
  exact conclude_sound hInvC

/-- **CPI-Free Operational Soundness Corollary (`checkDataLenBounds_sound_no_cpi`)**:
    When `funcHasNoCpi prog.entry = true`, `checkDataLenBounds` guarantees full SIMD-0460 account
    data bounds safety across `prog.entry` and all helpers with **ZERO CPI host hypothesis**! -/
theorem checkDataLenBounds_sound_no_cpi {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {c : IRCursor}
    (hProg : checkDataLenBounds cert prog = true)
    (hValid : ValidDataLenEntryState cert layout prog x)
    (hNoCpi : funcHasNoCpi prog.entry = true)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0)
    (hReach : IRReachWithCalls prog (initCursor prog x b0) c) :
    (∃ env, DataLenEnvHolds layout env c.st) ∧
    (∀ s rest, c.stmts = s :: rest → StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s) := by
  have hInv0 := entry_cursorInv (noCpi := true) hProg hValid (fun _ => hNoCpi) hBlk0
  obtain ⟨_, hInvC⟩ :=
    reachWithCalls_preserves_cursorInv hProg hValid.hMinSlots hReach (Or.inl rfl) hInv0
  exact conclude_sound hInvC

/-- Checked compiler artifact bundled with a kernel-verified `DataLenBoundsCert` on `optProg`. -/
structure DataLenCheckedArtifact (expectedSize : Nat) (expectedSha256Hex : String) where
  artifact : CheckedArtifact expectedSize expectedSha256Hex
  cert     : DataLenBoundsCert
  hBounds  : checkDataLenBounds cert artifact.result.optProg = true

/-- Bridge theorem: every direct IR load/store, memory-reading syscall (`sol_log_`,
    `sol_set_return_data`), and stack-writing syscall (`sol_get_clock_sysvar`,
    `sol_get_rent_sysvar`) executed by a `DataLenCheckedArtifact`'s optimized IR program
    (entry + helpers) stays strictly inside live SIMD-0460 account data bounds
    (`StmtAccessInBounds`). CPI syscalls (`sol_invoke_signed_c`) are governed by `CpiHostBounded`
    and scrub all cached `dataLen` facts so post-CPI loads/stores must re-validate live lengths.
    All other syscalls except pure logging are conservatively rejected by `checkDataLenBounds`. -/
theorem DataLenCheckedArtifact.all_data_accesses_in_bounds {sz hex}
    (art : DataLenCheckedArtifact sz hex) {layout : DataLenLayout} {x : Input} {b0 : Block}
    {c : IRCursor}
    (hValid : ValidDataLenEntryState art.cert layout art.artifact.result.optProg x)
    (hCpi : CpiHostBounded layout x.hostState)
    (hBlk0 : findBlock? art.artifact.result.optProg.entry.blocks.toList 0 = some b0)
    (hReach : IRReachWithCalls art.artifact.result.optProg
      (initCursor art.artifact.result.optProg x b0) c)
    {s : Stmt} {rest : List Stmt} (hStmts : c.stmts = s :: rest) :
    StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s :=
  (checkDataLenBounds_sound art.hBounds hValid hCpi hBlk0 hReach).2 s rest hStmts

/-- CPI-free bridge theorem requiring ZERO CPI host hypothesis when `funcHasNoCpi = true`. -/
theorem DataLenCheckedArtifact.all_data_accesses_in_bounds_no_cpi {sz hex}
    (art : DataLenCheckedArtifact sz hex) {layout : DataLenLayout} {x : Input} {b0 : Block}
    {c : IRCursor}
    (hValid : ValidDataLenEntryState art.cert layout art.artifact.result.optProg x)
    (hNoCpi : funcHasNoCpi art.artifact.result.optProg.entry = true)
    (hBlk0 : findBlock? art.artifact.result.optProg.entry.blocks.toList 0 = some b0)
    (hReach : IRReachWithCalls art.artifact.result.optProg
      (initCursor art.artifact.result.optProg x b0) c)
    {s : Stmt} {rest : List Stmt} (hStmts : c.stmts = s :: rest) :
    StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s :=
  (checkDataLenBounds_sound_no_cpi art.hBounds hValid hNoCpi hBlk0 hReach).2 s rest hStmts

end LeanSVM.Compiler.DataLenBounds

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.DataLenBounds"
