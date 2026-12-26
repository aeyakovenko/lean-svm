/-
  LeanSVM.Compiler.LowerRefusal (#173):
  the refused case of the lowering. The source run reaches a syscall that refuses; the IR
  run from the matching cursor ends refused (`runIRBlocks`), through the pending callers.
-/
import LeanSVM.Compiler.LowerCursorDisplaced
import LeanSVM.Compiler.RefusalSemantics
import LeanSVM.Compiler.SourceRefuses

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerRefusal

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerCursorDisplaced
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerStackAlloc.Cursor
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerCursorScratch LeanSVM.Compiler.LowerSource

/-! ## The certificate check -/

/-- Every `externCall` node of the certificate is checked as a syscall. -/
def checkExternNodes (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n =>
    match n.srcCode with
    | .letBind _ (.externCall _ _) _ =>
      OrdinaryLift.Effects.checkSyscall ctx n && decide (SafeCode n.srcCode)
    | _ => true

/-- A refusing state only steps to `trapped`. -/
theorem _root_.LeanSVM.Compiler.LowerSemantics.Refusing.step {m : MonoProgram} {ro : MonoRodata}
    {s : MonoState} (h : Refusing m ro s) : MonoStep m ro s .trapped := by
  obtain ⟨_, _, _, _, _, _, _, rfl, htrap⟩ := h
  exact .letTrap htrap

/-- A state that is not `trapped` and is reached from the same start as a refusing state is
    reached no later than it. -/
theorem monoStepN_prefix_refusing {m : MonoProgram} {ro : MonoRodata} {a mid s : MonoState}
    {k1 k : Nat} (h1 : MonoStepN m ro k1 a mid) (h2 : MonoStepN m ro k a s) (hs : Refusing m ro s)
    (hmid : mid ≠ .trapped) : k1 ≤ k ∧ MonoStepN m ro (k - k1) mid s := by
  induction h1 generalizing k with
  | zero => exact ⟨Nat.zero_le k, by simpa using h2⟩
  | @succ n x mid1 mid2 hstep hrest ih =>
    cases h2 with
    | zero =>
      cases monoStep_deterministic hstep hs.step
      cases hrest with
      | zero => exact absurd rfl hmid
      | succ h _ => cases h
    | succ hstep' h2' =>
      cases monoStep_deterministic hstep hstep'
      obtain ⟨hle, hrem⟩ := ih h2' hmid
      refine ⟨Nat.succ_le_succ hle, ?_⟩
      simpa [Nat.succ_sub_succ_eq_sub] using hrem

/-! ## The IR side -/

/-- The rest of a block from a cursor, with endings. -/
def runCursor (p : Program) (fuel : Nat) (c : IRCursor) : IREnd SvmMeta :=
  match runIRBlocks.runIRStmts p solanaSyscallSem fuel c.stmts c.st c.env with
  | .refused => .refused
  | .stuck => .stuck
  | .ok irst1 env1 =>
    match findBlock? c.func.blocks.toList c.bid with
    | none => .stuck
    | some blk =>
      match evalIRTerm blk.term irst1 with
      | .ret v => .halted v irst1.mem env1
      | .retTagWord t w => .haltedTagWord t w irst1.mem env1
      | .trap => .stuck
      | .jump tgt args =>
        match findBlock? c.func.blocks.toList tgt with
        | none => .stuck
        | some tb =>
          if args.size == tb.params.size then
            runIRBlocks p solanaSyscallSem c.func fuel tgt
              (bindBlockParams tb.params args irst1) env1
          else .stuck

/-- The IR run from this cursor ends at a refused syscall. -/
def Refuses (p : Program) (c : IRCursor) : Prop := ∃ n, runCursor p n c = .refused

theorem runBlocks_succ (p : Program) (f : Func) (n : Nat) (bid : BlockId) (st : IRState)
    (env : SvmMeta) (blk : Block) (h : findBlock? f.blocks.toList bid = some blk) :
    runIRBlocks p solanaSyscallSem f (n + 1) bid st env =
      runCursor p n { func := f, bid := bid, stmts := blk.stmts.toList, st := st, env := env } := by
  unfold runCursor
  rw [runIRBlocks.eq_2, h]
  dsimp only
  cases runIRBlocks.runIRStmts p solanaSyscallSem n blk.stmts.toList st env with
  | refused => rfl
  | stuck => rfl
  | ok irst1 env1 =>
    cases evalIRTerm blk.term irst1 with
    | ret v => rfl
    | retTagWord a b => rfl
    | trap => rfl
    | jump tgt args =>
      cases findBlock? f.blocks.toList tgt with
      | none => rfl
      | some tb => rfl

private theorem runCursor_congr (p : Program) (n : Nat) (c c' : IRCursor) (hf : c'.func = c.func)
    (hb : c'.bid = c.bid)
    (h : runIRBlocks.runIRStmts p solanaSyscallSem n c.stmts c.st c.env =
      runIRBlocks.runIRStmts p solanaSyscallSem n c'.stmts c'.st c'.env) :
    runCursor p n c = runCursor p n c' := by
  unfold runCursor
  rw [hf, hb, h]

private theorem runStmts_plain (p : Program) (n : Nat) (s : Stmt) (rest : List Stmt)
    (st st1 : IRState) (env : SvmMeta) (hp : isPlainStmt s = true)
    (hE : evalIRStmt s st = some st1) :
    runIRBlocks.runIRStmts p solanaSyscallSem n (s :: rest) st env =
      runIRBlocks.runIRStmts p solanaSyscallSem n rest st1 env := by
  cases s
  all_goals first
    | (simp [isPlainStmt] at hp; done)
    | simp [runIRBlocks.runIRStmts, hE]

/-- A refusal is kept when the fuel grows. -/
private theorem runCursor_mono (p : Program) {n N : Nat} (hle : n ≤ N) {c : IRCursor}
    (h : runCursor p n c = .refused) : runCursor p N c = .refused := by
  have hMono := runIRBlocks_fuel_mono p solanaSyscallSem n N hle
  unfold runCursor at h ⊢
  cases hS : runIRBlocks.runIRStmts p solanaSyscallSem n c.stmts c.st c.env with
  | stuck =>
    rw [hS] at h
    cases h
  | refused => rw [hMono.2 _ _ _ .refused (by simp) hS]
  | ok irst1 env1 =>
    rw [hS] at h
    rw [hMono.2 _ _ _ (.ok irst1 env1) (by simp) hS]
    dsimp only at h ⊢
    cases hB : findBlock? c.func.blocks.toList c.bid with
    | none =>
      rw [hB] at h
      cases h
    | some blk =>
      rw [hB] at h
      dsimp only at h ⊢
      cases hT : evalIRTerm blk.term irst1 with
      | trap =>
        simp only [hT] at h
        cases h
      | ret v =>
        simp only [hT] at h
        cases h
      | retTagWord a b =>
        simp only [hT] at h
        cases h
      | jump tgt args =>
        simp only [hT] at h ⊢
        cases hF : findBlock? c.func.blocks.toList tgt with
        | none =>
          rw [hF] at h
          cases h
        | some tb =>
          rw [hF] at h
          dsimp only at h ⊢
          by_cases hSz : (args.size == tb.params.size) = true
          · simp only [hSz, ite_true] at h ⊢
            exact hMono.1 _ _ _ _ .refused (by simp) h
          · simp only [hSz] at h
            cases h

/-- One segment back: what refuses after it refused before it. -/
theorem step_refuses {p : Program} {c c' : IRCursor} (h : IRStep p c c') (hc : Refuses p c') :
    Refuses p c := by
  obtain ⟨n, hn⟩ := hc
  cases h with
  | plain hs hp hE =>
    refine ⟨n, Eq.trans ?_ hn⟩
    refine runCursor_congr p n c _ rfl rfl ?_
    rw [hs, runStmts_plain p n _ _ _ _ _ hp hE]
  | syscall hs hC =>
    refine ⟨n, Eq.trans ?_ hn⟩
    refine runCursor_congr p n c _ rfl rfl ?_
    rw [hs]
    simp only [runIRBlocks.runIRStmts, hC]
    rfl
  | @call _ d l a r hf blk0 ce rv mem2 env2 hs hH hSz hB hSeg hRet =>
    obtain ⟨k, hk⟩ := segs_halts hSeg ⟨0, cursor_ret_halts p hRet⟩
    have hBlk := evalBlocks_succ p hf k 0
      (initFuncIRState hf (a.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
        c.st.rodataBase c.st.rodataBytes) c.env blk0 hB
    rw [← hBlk, runIRBlocks_halted_iff] at hk
    have hk2 := (runIRBlocks_fuel_mono p solanaSyscallSem (k + 1) (max (k + 1) n)
      (Nat.le_max_left _ _)).1 hf 0 _ c.env (.halted rv mem2 env2) (by simp) hk
    refine ⟨max (k + 1) n, Eq.trans ?_ (runCursor_mono p (Nat.le_max_right (k + 1) n) hn)⟩
    refine runCursor_congr p (max (k + 1) n) c _ rfl rfl ?_
    rw [hs]
    simp only [runIRBlocks.runIRStmts, hH, hSz, ite_true, hk2]
    cases d
    all_goals rfl
  | @callTagWord _ t w l a r hf blk0 ce ra rb mem2 env2 hs hH hSz hB hSeg hRet =>
    obtain ⟨k, hk⟩ := segs_halts_any hSeg (o := .haltedTagWord ra rb mem2 env2) (by simp)
      ⟨0, cursor_ends_halts p hRet⟩
    have hBlk := evalBlocks_succ p hf k 0
      (initFuncIRState hf (a.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
        c.st.rodataBase c.st.rodataBytes) c.env blk0 hB
    rw [← hBlk, runIRBlocks_haltedTagWord_iff] at hk
    have hk2 := (runIRBlocks_fuel_mono p solanaSyscallSem (k + 1) (max (k + 1) n)
      (Nat.le_max_left _ _)).1 hf 0 _ c.env (.haltedTagWord ra rb mem2 env2) (by simp) hk
    refine ⟨max (k + 1) n, Eq.trans ?_ (runCursor_mono p (Nat.le_max_right (k + 1) n) hn)⟩
    refine runCursor_congr p (max (k + 1) n) c _ rfl rfl ?_
    rw [hs]
    simp only [runIRBlocks.runIRStmts, hH, hSz, ite_true, hk2]
  | jump hs hB hT hF hSz =>
    refine ⟨n + 1, ?_⟩
    unfold runCursor
    rw [hs, runIRStmts_nil]
    simp only [hB, hT, hF, hSz, ite_true]
    exact (runBlocks_succ p _ n _ _ _ _ hF).trans hn

theorem segs_refuses {p : Program} {c c' : IRCursor} (h : IRSegs p c c') (hc : Refuses p c') :
    Refuses p c := by
  match h with
  | .refl _ => exact hc
  | .step s r => exact step_refuses s (segs_refuses r hc)

/-- A refusal in a callee refuses its caller, down to the bottom of the stack. -/
theorem stack_refuses {p : Program} {c : IRCursor} {cs : List IRCursor}
    (hg : StackGood p (c :: cs)) (hc : Refuses p c) : Refuses p (bottom c cs) := by
  induction cs generalizing c with
  | nil => exact hc
  | cons c1 cs ih =>
    obtain ⟨⟨s, rest, lbl, args, hf, blk0, h1, hcl, h2, h3, h4, h5⟩, hg2⟩ := hg
    refine ih hg2 ?_
    obtain ⟨n, hn⟩ := segs_refuses h5 hc
    have hrun : runIRBlocks p solanaSyscallSem hf (n + 1) 0
        (initFuncIRState hf (args.toList.map c1.st.vregs) c1.st.mem (c1.st.stackPtr + 4096)
          c1.st.rodataBase c1.st.rodataBytes) c1.env = .refused :=
      (runBlocks_succ p hf n 0 _ _ blk0 h4).trans hn
    refine ⟨n + 1, ?_⟩
    unfold runCursor
    rw [h1]
    cases s
    all_goals simp only [LowerCertificate.callee?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hcl
    all_goals
      obtain ⟨rfl, rfl⟩ := hcl
      simp only [runIRBlocks.runIRStmts, h2, h3, ite_true, hrun]

/-- A refused entry cursor is a refused run of the program. -/
theorem refuses_entry (p : Program) (x : Input) (blk : Block)
    (hB : findBlock? p.entry.blocks.toList 0 = some blk) (h : Refuses p (initCursor p x blk)) :
    ∃ fuel, runIRProg p solanaSyscallSem fuel x.ptr x.initMem x.initStackSp x.rodataBase
      x.hostState = .refused := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, ?_⟩
  unfold runIRProg
  rw [runBlocks_succ p p.entry n 0 _ _ blk hB]
  exact hn

/-! ## The syscall node -/

/-- At a syscall node whose source call is refused, the IR cursor refuses. -/
theorem checkSyscall_refuses {priv : Input → Ptr → Prop} {ctx n}
    (hc : OrdinaryLift.Effects.checkSyscall ctx n = true) (hsafe : SafeCode n.srcCode)
    (ks : List CallFrameRel) (x : Input) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor)
    (hr : ScratchRel priv ctx n ks x ms ic cs)
    (hresp : RefusalRespectsPrivate { x with privateRegion := priv x } ms)
    (hRef : Refusing ctx.source ctx.rodata ms) : Refuses ctx.target ic := by
  obtain ⟨code, env, k, mc, hms, _, hrC⟩ := hr
  obtain ⟨dst, sym, args, body, env', k', mc', hat, htrap⟩ := hRef
  subst ms
  cases hat
  obtain ⟨_, _, _, _, he, hcode, hk0, hd0, hf0, hb0, hl0, hm0, hh0, hsp0, hro0, hv0, hj0⟩ := hrC
  cases he
  have hrelPlain : StateRelWith abiK ctx n ks { x with privateRegion := priv x }
      (.running (.letBind dst (.externCall sym args) body) env k (rebaseMach ic.env.stackSp mc))
      ic cs :=
    ⟨_, _, _, _, rfl, hcode, hk0.1, hd0, hf0, hb0, hl0, hm0, hh0, hsp0, hro0, hv0, hj0⟩
  have hss : SafeSyscall sym := by
    have hsc : SafeCode (.letBind dst (.externCall sym args) body) := hcode ▸ hsafe
    exact hsc
  obtain ⟨d, rs, rest, hstmts, hcall⟩ := OrdinaryLift.Effects.checkSyscall_refuses_at hc
    _ ks ic cs hrelPlain (by
      intro xs callArgs hev hsys hsame
      have hnone : solanaSyscallSem.call sym callArgs mc.mem mc.host = none := by
        simp only [evalRhs, hev, hsys] at htrap
        cases hcall : solanaSyscallSem.call sym callArgs mc.mem mc.host with
        | none => rfl
        | some res => simp [hcall] at htrap
      have hreb := syscall_rebase sym callArgs mc.mem mc.host ic.env.stackSp hss
      have h1 : solanaSyscallSem.call sym callArgs mc.mem
          (rebaseMach ic.env.stackSp mc).host = none := by
        dsimp only [rebaseMach]
        rw [hreb, hnone]
        rfl
      have h2 := hresp dst sym args body env k mc xs callArgs ic.st.mem rfl hev hsys hsame.1 hnone
      dsimp only [rebaseMach]
      rw [syscall_rebase sym callArgs ic.st.mem mc.host ic.env.stackSp hss, h2]
      rfl)
  refine ⟨0, ?_⟩
  unfold runCursor
  rw [hstmts]
  simp only [runIRBlocks.runIRStmts, hcall]

end LeanSVM.Compiler.LowerRefusal

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerRefusal."
