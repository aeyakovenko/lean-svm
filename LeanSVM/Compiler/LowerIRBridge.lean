/-
  LeanSVM.Compiler.LowerIRBridge
  Step 5 of the compiler-verification chain (`aeyakovenko/lean-svm#69`): a fuel-free, cursor-based
  multi-step IR execution relation `IRRun` and its equivalence with the fuel-indexed whole-program
  evaluator `IRHalts` (`evalIRProg` under `solanaSyscallSem`).

  * `IRCursor`  : current function, block id, remaining statements, `IRState` (register
                  environment, memory, stack pointer, rodata base/bytes) and host `SvmMeta`.
  * `IRStep`    : one segment: a plain statement, a syscall, a helper call (the callee's whole
                  execution is a nested `IRSegs` run to its `ret`, i.e. the call continuation is
                  the rest of the caller cursor), or a block-transition (jump) segment.
  * `IRSegs`    : reflexive-transitive composition of segments (`IRSegs.trans`, `IRSegs.single`).
  * `IRRun`     : initial cursor of `p.entry` block 0 reaches a `ret` cursor with output `y`.
  * `irRun_iff_evalIRProg : IRRun p x y ↔ IRHalts p x y`.
-/
import LeanSVM.Compiler.LowerObservation
import LeanSVM.Compiler.StackHostFree

namespace LeanSVM.Compiler.LowerIRBridge

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation

/-! ## 1. Cursors and segments -/

/-- Execution cursor: function, block id, remaining statements of that block, IR state
    (register environment, memory, stack pointer, rodata base) and host state. -/
structure IRCursor where
  func  : Func
  bid   : BlockId
  stmts : List Stmt
  st    : IRState
  env   : SvmMeta

/-- Statements handled by `evalIRStmt` (everything except host syscalls and helper calls). -/
def isPlainStmt : Stmt → Bool
  | .syscall .. => false
  | .call .. => false
  | .callTagWord .. => false
  | _ => true

/-- State after a host/call result `rv` with memory `mem'` is written back into `st`. -/
def hostResult (st : IRState) (dst? : Option VReg) (rv : UInt64) (mem' : UInt64 → UInt8) :
    IRState :=
  match dst? with
  | some d => (st.setMem mem').setVReg d rv
  | none => st.setMem mem'

/-- The two words of a `callTagWord` leave every other register alone. -/
theorem tagWordResult_vreg_ne (st : IRState) (t w : VReg) (a b : UInt64) (mem : UInt64 → UInt8)
    (r : VReg) (hr : r ∉ [t, w]) :
    (((st.setMem mem).setVReg t a).setVReg w b).vregs r = st.vregs r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [IRState.setVReg_ne _ _ _ _ hr.2, IRState.setVReg_ne _ _ _ _ hr.1]
  rfl

/-- A cursor is at a `ret` of its block with value `v`, memory `m` and host state `e`. -/
def IRCursor.Ret (c : IRCursor) (v : UInt64) (m : UInt64 → UInt8) (e : SvmMeta) : Prop :=
  c.stmts = [] ∧ ∃ blk, findBlock? c.func.blocks.toList c.bid = some blk ∧
    evalIRTerm blk.term c.st = .ret v ∧ c.st.mem = m ∧ c.env = e

/-- A cursor is at a `retTagWord` of its block with words `a`, `b`. -/
def IRCursor.RetTagWord (c : IRCursor) (a b : UInt64) (m : UInt64 → UInt8) (e : SvmMeta) : Prop :=
  c.stmts = [] ∧ ∃ blk, findBlock? c.func.blocks.toList c.bid = some blk ∧
    evalIRTerm blk.term c.st = .retTagWord a b ∧ c.st.mem = m ∧ c.env = e

/-- A cursor is where a run that ends in `o` ends. -/
def IRCursor.Ends (c : IRCursor) : IRProgOutcome SvmMeta → Prop
  | .halted v m e => c.Ret v m e
  | .haltedTagWord a b m e => c.RetTagWord a b m e
  | .stuck => False

mutual
/-- One segment between cursors. -/
inductive IRStep (p : Program) : IRCursor → IRCursor → Prop
  | plain {c : IRCursor} {s : Stmt} {rest : List Stmt} {st1 : IRState} :
      c.stmts = s :: rest → isPlainStmt s = true → evalIRStmt s c.st = some st1 →
      IRStep p c { c with stmts := rest, st := st1 }
  | syscall {c : IRCursor} {dst? : Option VReg} {sym : String} {args : Array VReg}
      {rest : List Stmt} {rv : UInt64} {mem' : UInt64 → UInt8} {env' : SvmMeta} :
      c.stmts = .syscall dst? sym args :: rest →
      solanaSyscallSem.call sym (evalCallArgs c.st args) c.st.mem c.env = some (rv, mem', env') →
      IRStep p c { c with stmts := rest, st := hostResult c.st dst? rv mem', env := env' }
  | call {c : IRCursor} {dst? : Option VReg} {lbl : String} {args : Array VReg}
      {rest : List Stmt} {hf : Func} {blk0 : Block} {ce : IRCursor} {rv : UInt64}
      {mem' : UInt64 → UInt8} {env' : SvmMeta} :
      c.stmts = .call dst? lbl args :: rest →
      findHelper? p.helpers.toList lbl = some hf → (args.size == hf.params.size) = true →
      findBlock? hf.blocks.toList 0 = some blk0 →
      IRSegs p
        { func := hf, bid := 0, stmts := blk0.stmts.toList
          st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
            c.st.rodataBase c.st.rodataBytes
          env := c.env } ce →
      ce.Ret rv mem' env' →
      IRStep p c { c with stmts := rest, st := hostResult c.st dst? rv mem', env := env' }
  | callTagWord {c : IRCursor} {t w : VReg} {lbl : String} {args : Array VReg}
      {rest : List Stmt} {hf : Func} {blk0 : Block} {ce : IRCursor} {a b : UInt64}
      {mem' : UInt64 → UInt8} {env' : SvmMeta} :
      c.stmts = .callTagWord t w lbl args :: rest →
      findHelper? p.helpers.toList lbl = some hf → (args.size == hf.params.size) = true →
      findBlock? hf.blocks.toList 0 = some blk0 →
      IRSegs p
        { func := hf, bid := 0, stmts := blk0.stmts.toList
          st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
            c.st.rodataBase c.st.rodataBytes
          env := c.env } ce →
      ce.RetTagWord a b mem' env' →
      IRStep p c { c with stmts := rest, st := ((c.st.setMem mem').setVReg t a).setVReg w b, env := env' }
  | jump {c : IRCursor} {blk tb : Block} {tgt : BlockId} {args : Array VReg} :
      c.stmts = [] → findBlock? c.func.blocks.toList c.bid = some blk →
      evalIRTerm blk.term c.st = .jump tgt args → findBlock? c.func.blocks.toList tgt = some tb →
      (args.size == tb.params.size) = true →
      IRStep p c { c with bid := tgt, stmts := tb.stmts.toList,
                          st := bindBlockParams tb.params args c.st }

/-- Reflexive-transitive composition of segments. -/
inductive IRSegs (p : Program) : IRCursor → IRCursor → Prop
  | refl (c : IRCursor) : IRSegs p c c
  | step {a b c : IRCursor} : IRStep p a b → IRSegs p b c → IRSegs p a c
end

theorem IRSegs.single {p : Program} {a b : IRCursor} (h : IRStep p a b) : IRSegs p a b :=
  .step h (.refl b)

/-- Sequential composition of segments (chains straight-line and terminator segments). -/
theorem IRSegs.trans {p : Program} {a b c : IRCursor} (h1 : IRSegs p a b) (h2 : IRSegs p b c) :
    IRSegs p a c :=
  match h1 with
  | .refl _ => h2
  | .step s r => .step s (IRSegs.trans r h2)

/-- Initial cursor of `p.entry` at block `0` (given that block's statements). -/
def initCursor (p : Program) (x : Input) (blk : Block) : IRCursor where
  func  := p.entry
  bid   := 0
  stmts := blk.stmts.toList
  st    := initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata
  env   := x.hostState

/-- Fuel-free multi-step execution: the entry cursor reaches a `ret` cursor with output `y`. -/
def IRRun (p : Program) (x : Input) (y : Output) : Prop :=
  ∃ blk, findBlock? p.entry.blocks.toList 0 = some blk ∧
    ∃ c, IRSegs p (initCursor p x blk) c ∧ c.Ret y.retCode y.finalMem y.finalHost

/-! ## 2. Fuel semantics of a cursor -/

/-- The remainder of `evalIRProgBlocks` for a block, started from an arbitrary cursor. -/
def evalCursor (p : Program) (fuel : Nat) (c : IRCursor) : IRProgOutcome SvmMeta :=
  match findBlock? c.func.blocks.toList c.bid with
  | none => .stuck
  | some blk =>
    match evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel c.stmts c.st c.env with
    | none => .stuck
    | some (irst1, env1) =>
      match evalIRTerm blk.term irst1 with
      | .ret v => .halted v irst1.mem env1
      | .retTagWord t w => .haltedTagWord t w irst1.mem env1
      | .trap => .stuck
      | .jump tgt args =>
        match findBlock? c.func.blocks.toList tgt with
        | none => .stuck
        | some tb =>
          if args.size == tb.params.size then
            evalIRProgBlocks p solanaSyscallSem c.func fuel tgt
              (bindBlockParams tb.params args irst1) env1
          else .stuck

theorem evalBlocks_succ (p : Program) (f : Func) (n : Nat) (bid : BlockId) (st : IRState)
    (env : SvmMeta) (blk : Block) (h : findBlock? f.blocks.toList bid = some blk) :
    evalIRProgBlocks p solanaSyscallSem f (n + 1) bid st env =
      evalCursor p n { func := f, bid := bid, stmts := blk.stmts.toList, st := st, env := env } := by
  unfold evalCursor
  rw [evalIRProgBlocks, h]
  dsimp only
  cases evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n blk.stmts.toList st env with
  | none => rfl
  | some r =>
    rcases r with ⟨irst1, env1⟩
    cases evalIRTerm blk.term irst1 with
    | ret v => rfl
    | retTagWord t w => rfl
    | trap => rfl
    | jump tgt args =>
      cases findBlock? f.blocks.toList tgt with
      | none => rfl
      | some tb => rfl

theorem evalCursor_congr (p : Program) (n : Nat) (c c' : IRCursor) (hf : c'.func = c.func)
    (hb : c'.bid = c.bid)
    (h : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n c.stmts c.st c.env =
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n c'.stmts c'.st c'.env) :
    evalCursor p n c = evalCursor p n c' := by
  unfold evalCursor
  rw [hf, hb, h]

theorem evalCursor_mono_any (p : Program) {n N : Nat} (hle : n ≤ N) {c : IRCursor}
    {o : IRProgOutcome SvmMeta} (ho : o ≠ .stuck) (h : evalCursor p n c = o) :
    evalCursor p N c = o := by
  have hMono := evalIRProgBlocks_fuel_mono_any p solanaSyscallSem n N hle
  unfold evalCursor at h ⊢
  cases hB : findBlock? c.func.blocks.toList c.bid with
  | none =>
    rw [hB] at h
    exact absurd h.symm ho
  | some blk =>
    rw [hB] at h
    cases hS : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n c.stmts c.st c.env with
    | none =>
      rw [hS] at h
      exact absurd h.symm ho
    | some r =>
      rw [hS] at h
      rw [hMono.2 _ _ _ _ _ hS]
      rcases r with ⟨irst1, env1⟩
      cases hT : evalIRTerm blk.term irst1 with
      | trap =>
        simp only [hT] at h
        exact absurd h.symm ho
      | ret v' => simpa only [hT] using h
      | retTagWord a b => simpa only [hT] using h
      | jump tgt args =>
        simp only [hT] at h ⊢
        cases hF : findBlock? c.func.blocks.toList tgt with
        | none =>
          rw [hF] at h
          exact absurd h.symm ho
        | some tb =>
          rw [hF] at h
          by_cases hSz : (args.size == tb.params.size) = true
          · simp only [hSz, ite_true] at h ⊢
            exact hMono.1 _ _ _ _ _ ho h
          · simp only [hSz] at h
            exact absurd h.symm ho

theorem evalCursor_mono (p : Program) {n N : Nat} (hle : n ≤ N) {c : IRCursor} {v : UInt64}
    {m : UInt64 → UInt8} {e : SvmMeta} (h : evalCursor p n c = .halted v m e) :
    evalCursor p N c = .halted v m e :=
  evalCursor_mono_any p hle (by simp) h

theorem stmts_plain_eq (p : Program) (n : Nat) (s : Stmt) (rest : List Stmt) (st : IRState)
    (env : SvmMeta) (hp : isPlainStmt s = true) :
    evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n (s :: rest) st env =
      match evalIRStmt s st with
      | none => none
      | some st1 => evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n rest st1 env := by
  cases s
  all_goals first
    | (simp [isPlainStmt] at hp
       done)
    | (rw [evalIRProgStmts_cons_eq]
       all_goals rfl)

theorem stmts_plain (p : Program) (n : Nat) (s : Stmt) (rest : List Stmt) (st st1 : IRState)
    (env : SvmMeta) (hp : isPlainStmt s = true) (hE : evalIRStmt s st = some st1) :
    evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n (s :: rest) st env =
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n rest st1 env := by
  rw [stmts_plain_eq p n s rest st env hp, hE]

theorem not_plain {s : Stmt} (hp : isPlainStmt s = false) :
    (∃ d y a, s = .syscall d y a) ∨ (∃ d l a, s = .call d l a) ∨
      (∃ t w l a, s = .callTagWord t w l a) := by
  cases s
  all_goals first
    | exact Or.inl ⟨_, _, _, rfl⟩
    | exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
    | exact Or.inr (Or.inr ⟨_, _, _, _, rfl⟩)
    | simp [isPlainStmt] at hp

theorem stmts_syscall (p : Program) (n : Nat) (dst? : Option VReg) (sym : String)
    (args : Array VReg) (rest : List Stmt) (st : IRState) (env env' : SvmMeta) (rv : UInt64)
    (mem' : UInt64 → UInt8)
    (hC : solanaSyscallSem.call sym (evalCallArgs st args) st.mem env = some (rv, mem', env')) :
    evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n (.syscall dst? sym args :: rest) st env =
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n rest (hostResult st dst? rv mem')
        env' := by
  rw [evalIRProgStmts_cons_eq]
  simp only [hC]
  cases dst? with
  | none => rfl
  | some d => rfl

theorem stmts_call (p : Program) (n : Nat) (dst? : Option VReg) (lbl : String)
    (args : Array VReg) (rest : List Stmt) (st : IRState) (env env' : SvmMeta) (rv : UInt64)
    (mem' : UInt64 → UInt8) (hf : Func) (hH : findHelper? p.helpers.toList lbl = some hf)
    (hSz : (args.size == hf.params.size) = true)
    (hB : evalIRProgBlocks p solanaSyscallSem hf n 0
      (initFuncIRState hf (args.toList.map st.vregs) st.mem (st.stackPtr + 4096)
        st.rodataBase st.rodataBytes) env = .halted rv mem' env') :
    evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n (.call dst? lbl args :: rest) st env =
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n rest (hostResult st dst? rv mem')
        env' := by
  rw [evalIRProgStmts_cons_eq]
  simp only [hH, hSz, ite_true, hB]
  cases dst? with
  | none => rfl
  | some d => rfl

theorem stmts_callTagWord (p : Program) (n : Nat) (t w : VReg) (lbl : String)
    (args : Array VReg) (rest : List Stmt) (st : IRState) (env env' : SvmMeta) (a b : UInt64)
    (mem' : UInt64 → UInt8) (hf : Func) (hH : findHelper? p.helpers.toList lbl = some hf)
    (hSz : (args.size == hf.params.size) = true)
    (hB : evalIRProgBlocks p solanaSyscallSem hf n 0
      (initFuncIRState hf (args.toList.map st.vregs) st.mem (st.stackPtr + 4096)
        st.rodataBase st.rodataBytes) env = .haltedTagWord a b mem' env') :
    evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n (.callTagWord t w lbl args :: rest) st env =
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n rest
        (((st.setMem mem').setVReg t a).setVReg w b) env' := by
  rw [evalIRProgStmts_cons_eq]
  simp only [hH, hSz, ite_true, hB]

theorem cursor_ends_halts (p : Program) {c : IRCursor} {o : IRProgOutcome SvmMeta}
    (h : c.Ends o) : evalCursor p 0 c = o := by
  cases o with
  | stuck => exact h.elim
  | halted v m e =>
    rcases h with ⟨hs, blk, hB, hT, hM, hE⟩
    unfold evalCursor
    rw [hB, hs, evalIRProgStmts_nil]
    simp only [hT, hM, hE]
  | haltedTagWord a b m e =>
    rcases h with ⟨hs, blk, hB, hT, hM, hE⟩
    unfold evalCursor
    rw [hB, hs, evalIRProgStmts_nil]
    simp only [hT, hM, hE]

theorem cursor_ret_halts (p : Program) {c : IRCursor} {v : UInt64} {m : UInt64 → UInt8}
    {e : SvmMeta} (h : c.Ret v m e) : evalCursor p 0 c = .halted v m e := by
  rcases h with ⟨hs, blk, hB, hT, hM, hE⟩
  unfold evalCursor
  rw [hB, hs, evalIRProgStmts_nil]
  simp only [hT, hM, hE]

/-! ## The evaluator does not read the host's stack pointer -/

/-- The host state with another stack pointer. -/
def hostSp (sp : UInt64) (env : SvmMeta) : SvmMeta := { env with stackSp := sp }

/-- A run's outcome with another stack pointer in its host state. -/
def outcomeSp (sp : UInt64) : IRProgOutcome SvmMeta → IRProgOutcome SvmMeta
  | .halted v m e => .halted v m (hostSp sp e)
  | .haltedTagWord a b m e => .haltedTagWord a b m (hostSp sp e)
  | .stuck => .stuck

theorem call_hostSp (sym : String) (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (mem : UInt64 → UInt8)
    (env : SvmMeta) (sp : UInt64) :
    solanaSyscallSem.call sym args mem (hostSp sp env) =
      (solanaSyscallSem.call sym args mem env).map fun r => (r.1, r.2.1, hostSp sp r.2.2) :=
  StackHostFree.call sym args mem env sp

theorem eval_hostSp (p : Program) (sp : UInt64) : ∀ fuel,
    (∀ f bid st env, evalIRProgBlocks p solanaSyscallSem f fuel bid st (hostSp sp env) =
      outcomeSp sp (evalIRProgBlocks p solanaSyscallSem f fuel bid st env)) ∧
    (∀ ss st env, evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss st (hostSp sp env) =
      (evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss st env).map
        fun r => (r.1, hostSp sp r.2)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    have blocks : ∀ f bid st env, evalIRProgBlocks p solanaSyscallSem f fuel bid st (hostSp sp env) =
        outcomeSp sp (evalIRProgBlocks p solanaSyscallSem f fuel bid st env) := by
      intro f bid st env
      cases fuel with
      | zero => simp only [evalIRProgBlocks, outcomeSp]
      | succ n =>
        rw [evalIRProgBlocks, evalIRProgBlocks]
        cases findBlock? f.blocks.toList bid with
        | none => rfl
        | some blk =>
          dsimp only
          rw [(ih n (Nat.lt_succ_self n)).2]
          cases evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n blk.stmts.toList st env with
          | none => rfl
          | some r =>
            obtain ⟨st1, env1⟩ := r
            simp only [Option.map_some]
            cases evalIRTerm blk.term st1 with
            | ret v => rfl
            | retTagWord t w => rfl
            | trap => rfl
            | jump tgt args =>
              dsimp only
              cases findBlock? f.blocks.toList tgt with
              | none => rfl
              | some tb =>
                dsimp only
                split
                · exact (ih n (Nat.lt_succ_self n)).1 _ _ _ _
                · rfl
    refine ⟨blocks, fun ss => ?_⟩
    induction ss with
    | nil => intro st env; simp only [evalIRProgStmts_nil, Option.map_some]
    | cons s rest ihs =>
      intro st env
      rw [evalIRProgStmts_cons_eq, evalIRProgStmts_cons_eq]
      cases s
      case syscall dst sym args =>
        dsimp only
        rw [call_hostSp]
        cases solanaSyscallSem.call sym (evalCallArgs st args) st.mem env with
        | none => rfl
        | some r => exact ihs _ _
      case call dst name args =>
        dsimp only
        cases findHelper? p.helpers.toList name with
        | none => rfl
        | some hf =>
          dsimp only
          split
          · rw [blocks]
            cases evalIRProgBlocks p solanaSyscallSem hf fuel 0 _ env with
            | stuck => rfl
            | halted v m e => exact ihs _ _
            | haltedTagWord a b m e => rfl
          · rfl
      case callTagWord t w name args =>
        dsimp only
        cases findHelper? p.helpers.toList name with
        | none => rfl
        | some hf =>
          dsimp only
          split
          · rw [blocks]
            cases evalIRProgBlocks p solanaSyscallSem hf fuel 0 _ env with
            | stuck => rfl
            | halted v m e => rfl
            | haltedTagWord a b m e => exact ihs _ _
          · rfl
      all_goals
        dsimp only
        cases evalIRStmt _ st with
        | none => rfl
        | some st1 => exact ihs _ _

/-! ## 3. `IRRun` implies fuel-indexed halting -/

mutual
theorem step_halts_any {p : Program} {c c' : IRCursor} (h : IRStep p c c')
    {o : IRProgOutcome SvmMeta} (ho : o ≠ .stuck) (hc : ∃ n, evalCursor p n c' = o) :
    ∃ n, evalCursor p n c = o :=
  match h with
  | .plain hs hp hE => by
    rcases hc with ⟨n, hn⟩
    refine ⟨n, Eq.trans ?_ hn⟩
    refine evalCursor_congr p n c _ rfl rfl ?_
    rw [hs, stmts_plain p n _ _ _ _ _ hp hE]
  | .syscall hs hC => by
    rcases hc with ⟨n, hn⟩
    refine ⟨n, Eq.trans ?_ hn⟩
    refine evalCursor_congr p n c _ rfl rfl ?_
    rw [hs, stmts_syscall p n _ _ _ _ _ _ _ _ _ hC]
  | .call (dst? := d) (lbl := l) (args := a) (rest := r) (hf := hf) (blk0 := blk0) (rv := rv)
      (mem' := mem2) (env' := env2) hs hH hSz hB hSeg hRet => by
    rcases hc with ⟨n, hn⟩
    rcases segs_halts_any hSeg (by simp) ⟨0, cursor_ret_halts p hRet⟩ with ⟨k, hk⟩
    have hBlk := evalBlocks_succ p hf k 0
      (initFuncIRState hf (a.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
        c.st.rodataBase c.st.rodataBytes) c.env blk0 hB
    rw [← hBlk] at hk
    have hk2 := (evalIRProgBlocks_fuel_mono p solanaSyscallSem (k + 1) (max (k + 1) n)
      (Nat.le_max_left _ _)).1 hf 0 _ c.env rv mem2 env2 hk
    refine ⟨max (k + 1) n, ?_⟩
    refine Eq.trans ?_ (evalCursor_mono_any p (Nat.le_max_right (k + 1) n) ho hn)
    refine evalCursor_congr p (max (k + 1) n) c _ rfl rfl ?_
    rw [hs, stmts_call p _ d l a r _ c.env env2 rv mem2 hf hH hSz hk2]
  | .callTagWord (t := t) (w := w) (lbl := l) (args := g) (rest := r) (hf := hf) (blk0 := blk0)
      (a := a) (b := b) (mem' := mem2) (env' := env2) hs hH hSz hB hSeg hRet => by
    rcases hc with ⟨n, hn⟩
    rcases segs_halts_any hSeg (o := .haltedTagWord a b mem2 env2) (by simp)
      ⟨0, cursor_ends_halts p hRet⟩ with ⟨k, hk⟩
    have hBlk := evalBlocks_succ p hf k 0
      (initFuncIRState hf (g.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
        c.st.rodataBase c.st.rodataBytes) c.env blk0 hB
    rw [← hBlk] at hk
    have hk2 := (evalIRProgBlocks_fuel_mono_any p solanaSyscallSem (k + 1) (max (k + 1) n)
      (Nat.le_max_left _ _)).1 hf 0 _ c.env (.haltedTagWord a b mem2 env2) (by simp) hk
    refine ⟨max (k + 1) n, ?_⟩
    refine Eq.trans ?_ (evalCursor_mono_any p (Nat.le_max_right (k + 1) n) ho hn)
    refine evalCursor_congr p (max (k + 1) n) c _ rfl rfl ?_
    rw [hs, stmts_callTagWord p _ t w l g r _ c.env env2 a b mem2 hf hH hSz hk2]
  | .jump hs hB hT hF hSz => by
    rcases hc with ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    unfold evalCursor
    rw [hB, hs, evalIRProgStmts_nil]
    simp only [hT, hF, hSz, ite_true]
    exact (evalBlocks_succ p _ n _ _ _ _ hF).trans hn

theorem segs_halts_any {p : Program} {c c' : IRCursor} (h : IRSegs p c c')
    {o : IRProgOutcome SvmMeta} (ho : o ≠ .stuck) (hc : ∃ n, evalCursor p n c' = o) :
    ∃ n, evalCursor p n c = o :=
  match h with
  | .refl _ => hc
  | .step s r => step_halts_any s ho (segs_halts_any r ho hc)
end

theorem step_halts {p : Program} {c c' : IRCursor} (h : IRStep p c c') {v : UInt64}
    {m : UInt64 → UInt8} {e : SvmMeta} (hc : ∃ n, evalCursor p n c' = .halted v m e) :
    ∃ n, evalCursor p n c = .halted v m e :=
  step_halts_any h (by simp) hc

theorem segs_halts {p : Program} {c c' : IRCursor} (h : IRSegs p c c') {v : UInt64}
    {m : UInt64 → UInt8} {e : SvmMeta} (hc : ∃ n, evalCursor p n c' = .halted v m e) :
    ∃ n, evalCursor p n c = .halted v m e :=
  segs_halts_any h (by simp) hc

theorem irRun_to_halts {p : Program} {x : Input} {y : Output} (h : IRRun p x y) :
    IRHalts p x y := by
  rcases h with ⟨blk, hB, c, hSeg, hRet⟩
  rcases segs_halts hSeg ⟨0, cursor_ret_halts p hRet⟩ with ⟨n, hn⟩
  refine ⟨n + 1, ?_⟩
  unfold IRHaltsWithFuel evalIRProg
  rw [evalBlocks_succ p p.entry n 0 _ _ blk hB]
  exact hn

/-! ## 4. Fuel-indexed halting implies `IRRun` -/

/-- Every fuel-`n` cursor evaluation that does not end in `stuck` is realised by a segment chain
    ending in the matching return. -/
def CursorSound (p : Program) (n : Nat) : Prop :=
  ∀ (c : IRCursor) (o : IRProgOutcome SvmMeta), o ≠ .stuck →
    evalCursor p n c = o → ∃ c', IRSegs p c c' ∧ c'.Ends o

theorem stmts_sound (p : Program) (n : Nat) (hA : ∀ k, k < n → CursorSound p k)
    (ss : List Stmt) :
    ∀ (st : IRState) (env : SvmMeta) (st1 : IRState) (env1 : SvmMeta) (f : Func) (b : BlockId),
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n ss st env = some (st1, env1) →
      IRSegs p { func := f, bid := b, stmts := ss, st := st, env := env }
        { func := f, bid := b, stmts := [], st := st1, env := env1 } := by
  induction ss with
  | nil =>
    intro st env st1 env1 f b h
    rw [evalIRProgStmts_nil] at h
    cases h
    exact .refl _
  | cons s rest ih =>
    intro st env st1 env1 f b h
    by_cases hp : isPlainStmt s = true
    · rw [stmts_plain_eq p n s rest st env hp] at h
      cases hE : evalIRStmt s st with
      | none =>
        rw [hE] at h
        cases h
      | some st2 =>
        rw [hE] at h
        exact .step (IRStep.plain (c := ⟨f, b, s :: rest, st, env⟩) rfl hp hE) (ih _ _ _ _ f b h)
    · have hp' : isPlainStmt s = false := by simpa using hp
      rcases not_plain hp' with ⟨d, y, a, rfl⟩ | ⟨d, l, a, rfl⟩ | ⟨t, w, l, a, rfl⟩
      · rw [evalIRProgStmts_cons_eq] at h
        dsimp only at h
        cases hC : solanaSyscallSem.call y (evalCallArgs st a) st.mem env with
        | none =>
          rw [hC] at h
          cases h
        | some r =>
          rcases r with ⟨rv, mem', env'⟩
          rw [hC] at h
          exact .step (IRStep.syscall (c := ⟨f, b, .syscall d y a :: rest, st, env⟩) rfl hC) (ih _ _ _ _ f b h)
      · rw [evalIRProgStmts_cons_eq] at h
        dsimp only at h
        cases hH : findHelper? p.helpers.toList l with
        | none =>
          rw [hH] at h
          cases h
        | some hf =>
          rw [hH] at h
          by_cases hSz : (a.size == hf.params.size) = true
          · simp only [hSz, ite_true] at h
            cases hB : evalIRProgBlocks p solanaSyscallSem hf n 0
                (initFuncIRState hf (a.toList.map st.vregs) st.mem (st.stackPtr + 4096)
                  st.rodataBase st.rodataBytes) env with
            | stuck =>
              rw [hB] at h
              cases h
            | halted rv mem' env' =>
              rw [hB] at h
              cases n with
              | zero =>
                simp only [evalIRProgBlocks] at hB
                cases hB
              | succ k =>
                cases hF : findBlock? hf.blocks.toList 0 with
                | none =>
                  simp only [evalIRProgBlocks, hF] at hB
                  cases hB
                | some blk0 =>
                  rw [evalBlocks_succ p hf k 0 _ env blk0 hF] at hB
                  rcases hA k (Nat.lt_succ_self k) _ _ (by simp) hB with ⟨ce, hSeg, hRet⟩
                  exact .step (IRStep.call (c := ⟨f, b, .call d l a :: rest, st, env⟩) rfl hH hSz hF hSeg hRet)
                    (ih _ _ _ _ f b h)
            | haltedTagWord a' b' mem' env' =>
              rw [hB] at h
              cases h
          · simp only [hSz] at h
            cases h
      · rw [evalIRProgStmts_cons_eq] at h
        dsimp only at h
        cases hH : findHelper? p.helpers.toList l with
        | none =>
          rw [hH] at h
          cases h
        | some hf =>
          rw [hH] at h
          by_cases hSz : (a.size == hf.params.size) = true
          · simp only [hSz, ite_true] at h
            cases hB : evalIRProgBlocks p solanaSyscallSem hf n 0
                (initFuncIRState hf (a.toList.map st.vregs) st.mem (st.stackPtr + 4096)
                  st.rodataBase st.rodataBytes) env with
            | stuck =>
              rw [hB] at h
              cases h
            | halted rv mem' env' =>
              rw [hB] at h
              cases h
            | haltedTagWord a' b' mem' env' =>
              rw [hB] at h
              cases n with
              | zero =>
                simp only [evalIRProgBlocks] at hB
                cases hB
              | succ k =>
                cases hF : findBlock? hf.blocks.toList 0 with
                | none =>
                  simp only [evalIRProgBlocks, hF] at hB
                  cases hB
                | some blk0 =>
                  rw [evalBlocks_succ p hf k 0 _ env blk0 hF] at hB
                  rcases hA k (Nat.lt_succ_self k) _ _ (by simp) hB with ⟨ce, hSeg, hRet⟩
                  exact .step (IRStep.callTagWord (c := ⟨f, b, .callTagWord t w l a :: rest, st, env⟩)
                    rfl hH hSz hF hSeg hRet) (ih _ _ _ _ f b h)
          · simp only [hSz] at h
            cases h

theorem cursor_sound (p : Program) (n : Nat) : CursorSound p n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c o ho h
    unfold evalCursor at h
    cases hB : findBlock? c.func.blocks.toList c.bid with
    | none =>
      rw [hB] at h
      exact absurd h.symm ho
    | some blk =>
      rw [hB] at h
      cases hS : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n c.stmts c.st c.env with
      | none =>
        rw [hS] at h
        exact absurd h.symm ho
      | some r =>
        rcases r with ⟨irst1, env1⟩
        rw [hS] at h
        have hseg := stmts_sound p n ih c.stmts c.st c.env irst1 env1 c.func c.bid hS
        cases hT : evalIRTerm blk.term irst1 with
        | trap =>
          simp only [hT] at h
          exact absurd h.symm ho
        | ret v' =>
          simp only [hT] at h
          subst h
          exact ⟨_, hseg, rfl, blk, hB, hT, rfl, rfl⟩
        | retTagWord a b =>
          simp only [hT] at h
          subst h
          exact ⟨_, hseg, rfl, blk, hB, hT, rfl, rfl⟩
        | jump tgt args =>
          simp only [hT] at h
          cases hF : findBlock? c.func.blocks.toList tgt with
          | none =>
            rw [hF] at h
            exact absurd h.symm ho
          | some tb =>
            rw [hF] at h
            by_cases hSz : (args.size == tb.params.size) = true
            · simp only [hSz, ite_true] at h
              cases n with
              | zero =>
                simp only [evalIRProgBlocks] at h
                exact absurd h.symm ho
              | succ k =>
                have hF' : findBlock? c.func.blocks.toList tgt = some tb := hF
                rw [evalBlocks_succ p c.func k tgt _ env1 tb hF'] at h
                rcases ih k (Nat.lt_succ_self k) _ _ ho h with ⟨c2, hSeg2, hRet2⟩
                refine ⟨c2, hseg.trans (.step ?_ hSeg2), hRet2⟩
                exact IRStep.jump (c := ⟨c.func, c.bid, [], irst1, env1⟩) rfl hB hT hF hSz
            · simp only [hSz] at h
              exact absurd h.symm ho

theorem halts_to_irRun {p : Program} {x : Input} {y : Output} (h : IRHalts p x y) :
    IRRun p x y := by
  rcases h with ⟨fuel, hf⟩
  unfold IRHaltsWithFuel evalIRProg at hf
  cases fuel with
  | zero =>
    simp only [evalIRProgBlocks] at hf
    cases hf
  | succ n =>
    cases hB : findBlock? p.entry.blocks.toList 0 with
    | none =>
      simp only [evalIRProgBlocks, hB] at hf
      cases hf
    | some blk =>
      rw [evalBlocks_succ p p.entry n 0 _ _ blk hB] at hf
      rcases cursor_sound p n _ _ (by simp) hf with ⟨c', hSeg, hRet⟩
      exact ⟨blk, hB, c', hSeg, hRet⟩

/-- Fuel-free cursor execution coincides with fuel-indexed `evalIRProg` halting. -/
theorem irRun_iff_evalIRProg (p : Program) (x : Input) (y : Output) :
    IRRun p x y ↔ IRHalts p x y :=
  ⟨irRun_to_halts, halts_to_irRun⟩

/-! ## 5. Concrete non-vacuity witness -/

/-- Block `0`: compute `42` into `r1`, then jump to block `1` passing `r1` as its block parameter. -/
def bridgeBlk0 : Block :=
  { id := 0, stmts := #[.constImm 1 42], term := .jmp 1 #[1] }

/-- Block `1`: receive the block parameter in `r2` and return it. -/
def bridgeBlk1 : Block :=
  { id := 1, params := #[2], term := .ret 2 }

/-- Two-block program: block 0 jumps to block 1 carrying `42` as a block parameter. -/
def bridgeProg : Program :=
  { entry := { name := "bridge_two_block", params := #[0], blocks := #[bridgeBlk0, bridgeBlk1] }
    rodata := ByteArray.empty }

/-- Expected output: return code `42`, untouched memory and host. -/
def bridgeOut : Output :=
  { retCode := 42, finalMem := witnessInput.initMem, finalHost := {} }

/-- Entry cursor of `bridgeProg`. -/
def bridgeC0 : IRCursor := initCursor bridgeProg witnessInput bridgeBlk0

/-- Cursor after the straight-line segment (`r1 := 42`). -/
def bridgeC1 : IRCursor := ⟨bridgeProg.entry, 0, [], bridgeC0.st.setVReg 1 42, bridgeC0.env⟩

/-- Witness 1: `bridgeProg` runs to `ret 42` through `IRRun`
    (one straight-line segment and one block-transition segment). -/
theorem bridgeProg_irRun : IRRun bridgeProg witnessInput bridgeOut := by
  refine ⟨bridgeBlk0, rfl, ?_⟩
  have s1 : IRStep bridgeProg bridgeC0 bridgeC1 :=
    IRStep.plain (s := .constImm 1 42) (rest := []) rfl rfl rfl
  have s2 := IRStep.jump (p := bridgeProg) (blk := bridgeBlk0) (tb := bridgeBlk1) (tgt := 1)
    (args := #[1]) (c := bridgeC1) rfl rfl rfl rfl rfl
  exact ⟨_, .step s1 (.step s2 (.refl _)), rfl, bridgeBlk1, rfl, rfl, rfl, rfl⟩

/-- Witness 2: transported to the fuel-indexed whole-program evaluator via the bridge. -/
theorem bridgeProg_irHalts : IRHalts bridgeProg witnessInput bridgeOut :=
  (irRun_iff_evalIRProg bridgeProg witnessInput bridgeOut).mp bridgeProg_irRun

/-- Non-vacuity: the witness returns `42` in both formulations. -/
theorem bridge_witness :
    ∃ y : Output, y.retCode = 42 ∧ IRRun bridgeProg witnessInput y ∧
      IRHalts bridgeProg witnessInput y :=
  ⟨bridgeOut, rfl, bridgeProg_irRun, bridgeProg_irHalts⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerIRBridge."

end LeanSVM.Compiler.LowerIRBridge
