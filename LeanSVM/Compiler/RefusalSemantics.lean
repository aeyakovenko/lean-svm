/-
  LeanSVM.Compiler.RefusalSemantics (#173):
  the IR evaluator with a third ending. `evalIRProgBlocks` answers `.stuck` when a syscall
  refuses (a failing CPI, a null slice), when the IR traps and when the fuel runs out.
  `runIRBlocks` keeps the refusal apart, so a theorem can say that a transformed program
  refuses when the original one does. It agrees with `evalIRProgBlocks` otherwise
  (`runIRBlocks_outcome`), so a statement about endings contains the one about halting runs.
-/
import LeanSVM.Compiler.ProgramRefinement

namespace LeanSVM.Compiler.ProgramRefinement

open LeanSVM.Compiler LeanSVM.Compiler.LowerProofs

/-- The host call that refused: its name and arguments, and the memory and environment it was made in. An
    optimizer keeps it, so a theorem about a transformed program can say which call refused. -/
structure RefusedCall (σ : Type) where
  sym : String
  args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64
  mem : UInt64 → UInt8
  env : σ

/-- How a run of an IR function ends. `stuck` is every other failure, fuel included. -/
inductive IREnd (σ : Type) where
  | halted (retVal : UInt64) (mem : UInt64 → UInt8) (env : σ)
  | refused (call : RefusedCall σ)
  | stuck
  | haltedTagWord (tag word : UInt64) (mem : UInt64 → UInt8) (env : σ)

/-- How a statement list ends. -/
inductive IRStmtsEnd (σ : Type) where
  | ok (irst : IRState) (env : σ)
  | refused (call : RefusedCall σ)
  | stuck

def runIRBlocks {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (f : Func) :
    Nat → BlockId → IRState → σ → IREnd σ
  | 0, _, _, _ => .stuck
  | fuel + 1, bid, irst, env =>
    match findBlock? f.blocks.toList bid with
    | none => .stuck
    | some blk =>
      match runIRStmts prog sys fuel blk.stmts.toList irst env with
      | .refused c => .refused c
      | .stuck => .stuck
      | .ok irst1 env1 =>
        match evalIRTerm blk.term irst1 with
        | .ret v => .halted v irst1.mem env1
        | .retTagWord t w => .haltedTagWord t w irst1.mem env1
        | .trap => .stuck
        | .jump tgt args =>
          match findBlock? f.blocks.toList tgt with
          | none => .stuck
          | some tb =>
            if args.size == tb.params.size then
              runIRBlocks prog sys f fuel tgt (bindBlockParams tb.params args irst1) env1
            else .stuck
where
  runIRStmts {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (fuel : Nat) :
      List Stmt → IRState → σ → IRStmtsEnd σ
    | [], irst, env => .ok irst env
    | s :: rest, irst, env =>
      match s with
      | .syscall dst? sym args =>
        match sys.call sym (evalCallArgs irst args) irst.mem env with
        | none => .refused ⟨sym, evalCallArgs irst args, irst.mem, env⟩
        | some (rv, mem', env') =>
          let irst1 := irst.setMem mem'
          let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
          runIRStmts prog sys fuel rest irst2 env'
      | .call dst? fnLabel args =>
        match findHelper? prog.helpers.toList fnLabel with
        | none => .stuck
        | some hf =>
          if args.size == hf.params.size then
            let calleeSt := initFuncIRState hf (args.toList.map irst.vregs)
              irst.mem (irst.stackPtr + 4096) irst.rodataBase irst.rodataBytes
            match runIRBlocks prog sys hf fuel 0 calleeSt env with
            | .refused c => .refused c
            | .stuck => .stuck
            | .haltedTagWord .. => .stuck
            | .halted rv mem' env' =>
              let irst1 := irst.setMem mem'
              let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
              runIRStmts prog sys fuel rest irst2 env'
          else .stuck
      | .callTagWord t w fnLabel args =>
        match findHelper? prog.helpers.toList fnLabel with
        | none => .stuck
        | some hf =>
          if args.size == hf.params.size then
            let calleeSt := initFuncIRState hf (args.toList.map irst.vregs)
              irst.mem (irst.stackPtr + 4096) irst.rodataBase irst.rodataBytes
            match runIRBlocks prog sys hf fuel 0 calleeSt env with
            | .refused c => .refused c
            | .stuck => .stuck
            | .halted .. => .stuck
            | .haltedTagWord a b mem' env' =>
              runIRStmts prog sys fuel rest (((irst.setMem mem').setVReg t a).setVReg w b) env'
          else .stuck
      | _ =>
        match evalIRStmt s irst with
        | none => .stuck
        | some irst1 => runIRStmts prog sys fuel rest irst1 env

/-- `evalIRProg` with endings. -/
def runIRProg {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (fuel : Nat)
    (inputPtr : UInt64) (mem : UInt64 → UInt8) (stackPtr rodataBase : UInt64) (env : σ) :
    IREnd σ :=
  runIRBlocks prog sys prog.entry fuel 0
    (initFuncIRState prog.entry [inputPtr] mem stackPtr rodataBase prog.rodata) env

def IREnd.outcome {σ : Type} : IREnd σ → IRProgOutcome σ
  | .halted rv mem env => .halted rv mem env
  | .haltedTagWord t w mem env => .haltedTagWord t w mem env
  | .refused _ => .stuck
  | .stuck => .stuck

def IRStmtsEnd.toOption {σ : Type} : IRStmtsEnd σ → Option (IRState × σ)
  | .ok st env => some (st, env)
  | .refused _ => none
  | .stuck => none

theorem runIRStmts_nil {σ : Type} (prog : Program) (sys : IRSyscallSem σ)
    (fuel : Nat) (irst : IRState) (env : σ) :
    runIRBlocks.runIRStmts prog sys fuel [] irst env = .ok irst env := by
  unfold runIRBlocks.runIRStmts
  rfl

/-- The statement run agrees with `evalIRProgStmts` once the block runs do. -/
private theorem runIRStmts_outcome_of {σ : Type} (prog : Program) (sys : IRSyscallSem σ)
    (fuel : Nat)
    (ih : ∀ (f : Func) (bid : BlockId) (irst : IRState) (env : σ),
      (runIRBlocks prog sys f fuel bid irst env).outcome =
        evalIRProgBlocks prog sys f fuel bid irst env) :
    ∀ (ss : List Stmt) (irst : IRState) (env : σ),
      (runIRBlocks.runIRStmts prog sys fuel ss irst env).toOption =
        evalIRProgBlocks.evalIRProgStmts prog sys fuel ss irst env := by
  intro ss
  induction ss with
  | nil => intro irst env; rw [runIRStmts_nil, evalIRProgStmts_nil]; rfl
  | cons s rest ihs =>
    intro irst env
    rw [evalIRProgStmts_cons_eq]
    cases s with
    | syscall dst? sym args =>
      simp only [runIRBlocks.runIRStmts]
      cases sys.call sym (evalCallArgs irst args) irst.mem env with
      | none => rfl
      | some res => exact ihs _ _
    | call dst? fnLabel args =>
      simp only [runIRBlocks.runIRStmts]
      cases findHelper? prog.helpers.toList fnLabel with
      | none => rfl
      | some hf =>
        dsimp only
        split
        · rw [← ih]
          cases runIRBlocks prog sys hf fuel 0 _ env with
          | refused => rfl
          | stuck => rfl
          | halted rv mem' env' => exact ihs _ _
          | haltedTagWord => rfl
        · rfl
    | callTagWord t w fnLabel args =>
      simp only [runIRBlocks.runIRStmts]
      cases findHelper? prog.helpers.toList fnLabel with
      | none => rfl
      | some hf =>
        dsimp only
        split
        · rw [← ih]
          cases runIRBlocks prog sys hf fuel 0 _ env with
          | refused => rfl
          | stuck => rfl
          | halted => rfl
          | haltedTagWord a b mem' env' => exact ihs _ _
        · rfl
    | _ =>
      simp only [runIRBlocks.runIRStmts]
      cases evalIRStmt _ irst with
      | none => rfl
      | some irst1 => exact ihs irst1 env

theorem runIRBlocks_outcome {σ : Type} (prog : Program) (sys : IRSyscallSem σ) :
    ∀ (fuel : Nat) (f : Func) (bid : BlockId) (irst : IRState) (env : σ),
      (runIRBlocks prog sys f fuel bid irst env).outcome =
        evalIRProgBlocks prog sys f fuel bid irst env := by
  intro fuel
  induction fuel with
  | zero => intro f bid irst env; simp [runIRBlocks, evalIRProgBlocks, IREnd.outcome]
  | succ fuel ih =>
    intro f bid irst env
    rw [runIRBlocks.eq_2, evalIRProgBlocks.eq_2]
    cases findBlock? f.blocks.toList bid with
    | none => rfl
    | some blk =>
      dsimp only
      rw [← runIRStmts_outcome_of prog sys fuel ih]
      cases runIRBlocks.runIRStmts prog sys fuel blk.stmts.toList irst env with
      | refused => rfl
      | stuck => rfl
      | ok irst1 env1 =>
        dsimp only [IRStmtsEnd.toOption]
        cases evalIRTerm blk.term irst1 with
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
            · exact ih f tgt _ env1
            · rfl

theorem runIRStmts_outcome {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (fuel : Nat)
    (ss : List Stmt) (irst : IRState) (env : σ) :
    (runIRBlocks.runIRStmts prog sys fuel ss irst env).toOption =
      evalIRProgBlocks.evalIRProgStmts prog sys fuel ss irst env :=
  runIRStmts_outcome_of prog sys fuel (runIRBlocks_outcome prog sys fuel) ss irst env

/-- A halting run is the same run in both evaluators. -/
theorem runIRBlocks_halted_iff {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (f : Func)
    (fuel : Nat) (bid : BlockId) (irst : IRState) (env : σ)
    (rv : UInt64) (mem : UInt64 → UInt8) (env' : σ) :
    evalIRProgBlocks prog sys f fuel bid irst env = .halted rv mem env' ↔
      runIRBlocks prog sys f fuel bid irst env = .halted rv mem env' := by
  rw [← runIRBlocks_outcome]
  cases runIRBlocks prog sys f fuel bid irst env <;> simp [IREnd.outcome]

theorem runIRBlocks_haltedTagWord_iff {σ : Type} (prog : Program) (sys : IRSyscallSem σ)
    (f : Func) (fuel : Nat) (bid : BlockId) (irst : IRState) (env : σ)
    (t w : UInt64) (mem : UInt64 → UInt8) (env' : σ) :
    evalIRProgBlocks prog sys f fuel bid irst env = .haltedTagWord t w mem env' ↔
      runIRBlocks prog sys f fuel bid irst env = .haltedTagWord t w mem env' := by
  rw [← runIRBlocks_outcome]
  cases runIRBlocks prog sys f fuel bid irst env <;> simp [IREnd.outcome]

theorem runIRProg_halted_iff {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (fuel : Nat)
    (inputPtr : UInt64) (mem : UInt64 → UInt8) (stackPtr rodataBase : UInt64) (env : σ)
    (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ) :
    evalIRProg prog sys fuel inputPtr mem stackPtr rodataBase env = .halted rv mem' env' ↔
      runIRProg prog sys fuel inputPtr mem stackPtr rodataBase env = .halted rv mem' env' :=
  runIRBlocks_halted_iff ..

/-- More fuel does not change an ending other than `stuck`. -/
theorem runIRBlocks_fuel_mono {σ : Type} (prog : Program) (sys : IRSyscallSem σ) :
    ∀ (n m : Nat), n ≤ m →
      (∀ f bid irst env o, o ≠ .stuck →
        runIRBlocks prog sys f n bid irst env = o → runIRBlocks prog sys f m bid irst env = o) ∧
      (∀ ss irst env o, o ≠ .stuck →
        runIRBlocks.runIRStmts prog sys n ss irst env = o →
          runIRBlocks.runIRStmts prog sys m ss irst env = o) := by
  intro n
  induction n with
  | zero =>
    intro m _
    have hBlocks : ∀ (f : Func) (bid : BlockId) (irst : IRState) (env : σ) (o : IREnd σ),
        o ≠ .stuck → runIRBlocks prog sys f 0 bid irst env = o →
          runIRBlocks prog sys f m bid irst env = o := by
      intro f bid irst env o ho h
      unfold runIRBlocks at h
      exact absurd h.symm ho
    refine ⟨hBlocks, ?_⟩
    intro ss
    induction ss with
    | nil => intro irst env o _ h; rw [runIRStmts_nil] at h ⊢; exact h
    | cons s rest ihs =>
      intro irst env o ho h
      unfold runIRBlocks.runIRStmts at h ⊢
      cases s with
      | syscall dst? sym args =>
        dsimp only at h ⊢
        cases hC : sys.call sym (evalCallArgs irst args) irst.mem env with
        | none => rw [hC] at h; exact h
        | some res => rw [hC] at h; exact ihs _ _ o ho h
      | call dst? lbl args =>
        dsimp only at h ⊢
        cases hF : findHelper? prog.helpers.toList lbl with
        | none => rw [hF] at h; exact h
        | some hf =>
          rw [hF] at h; dsimp only at h ⊢
          split at h
          · rename_i hAr
            rw [ite_eq_left hAr]
            unfold runIRBlocks at h
            exact absurd h.symm ho
          · rename_i hAr
            rw [ite_eq_right hAr]; exact h
      | callTagWord t w lbl args =>
        dsimp only at h ⊢
        cases hF : findHelper? prog.helpers.toList lbl with
        | none => rw [hF] at h; exact h
        | some hf =>
          rw [hF] at h; dsimp only at h ⊢
          split at h
          · rename_i hAr
            rw [ite_eq_left hAr]
            unfold runIRBlocks at h
            exact absurd h.symm ho
          · rename_i hAr
            rw [ite_eq_right hAr]; exact h
      | _ =>
        dsimp only at h ⊢
        cases hS : evalIRStmt _ irst with
        | none => rw [hS] at h; exact h
        | some irst1 => rw [hS] at h; exact ihs _ _ o ho h
  | succ n ih =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hm' : n ≤ m' := by omega
    have hBlocks : ∀ (f : Func) (bid : BlockId) (irst : IRState) (env : σ) (o : IREnd σ),
        o ≠ .stuck → runIRBlocks prog sys f (n + 1) bid irst env = o →
          runIRBlocks prog sys f (m' + 1) bid irst env = o := by
      intro f bid irst env o ho h
      rw [runIRBlocks.eq_2] at h ⊢
      cases hF : findBlock? f.blocks.toList bid with
      | none => rw [hF] at h; exact h
      | some blk =>
        rw [hF] at h; dsimp only at h ⊢
        cases hS : runIRBlocks.runIRStmts prog sys n blk.stmts.toList irst env with
        | stuck => rw [hS] at h; exact absurd h.symm ho
        | refused c =>
          rw [hS] at h
          rw [(ih m' hm').2 _ _ _ (.refused c) (by simp) hS]; exact h
        | ok irst1 env1 =>
          rw [hS] at h
          rw [(ih m' hm').2 _ _ _ (.ok irst1 env1) (by simp) hS]
          dsimp only at h ⊢
          cases hT : evalIRTerm blk.term irst1 with
          | ret v => rw [hT] at h; exact h
          | retTagWord t w => rw [hT] at h; exact h
          | trap => rw [hT] at h; exact h
          | jump tgt args =>
            rw [hT] at h; dsimp only at h ⊢
            cases hB : findBlock? f.blocks.toList tgt with
            | none => rw [hB] at h; exact h
            | some tb =>
              rw [hB] at h; dsimp only at h ⊢
              split at h
              · rename_i hAr
                rw [ite_eq_left hAr]; exact (ih m' hm').1 _ _ _ _ o ho h
              · rename_i hAr
                rw [ite_eq_right hAr]; exact h
    refine ⟨hBlocks, ?_⟩
    intro ss
    induction ss with
    | nil => intro irst env o _ h; rw [runIRStmts_nil] at h ⊢; exact h
    | cons s rest ihs =>
      intro irst env o ho h
      unfold runIRBlocks.runIRStmts at h ⊢
      cases s with
      | syscall dst? sym args =>
        dsimp only at h ⊢
        cases hC : sys.call sym (evalCallArgs irst args) irst.mem env with
        | none => rw [hC] at h; exact h
        | some res => rw [hC] at h; exact ihs _ _ o ho h
      | call dst? lbl args =>
        dsimp only at h ⊢
        cases hF : findHelper? prog.helpers.toList lbl with
        | none => rw [hF] at h; exact h
        | some hf =>
          rw [hF] at h; dsimp only at h ⊢
          split at h
          · rename_i hAr
            rw [ite_eq_left hAr]
            cases hRun : runIRBlocks prog sys hf (n + 1) 0
                (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                  irst.rodataBase irst.rodataBytes) env with
            | stuck => rw [hRun] at h; exact absurd h.symm ho
            | refused c =>
              rw [hRun] at h
              rw [hBlocks _ _ _ _ (.refused c) (by simp) hRun]; exact h
            | halted rv mem' env' =>
              rw [hRun] at h
              rw [hBlocks _ _ _ _ (.halted rv mem' env') (by simp) hRun]
              exact ihs _ _ o ho h
            | haltedTagWord a b mem' env' =>
              rw [hRun] at h
              rw [hBlocks _ _ _ _ (.haltedTagWord a b mem' env') (by simp) hRun]; exact h
          · rename_i hAr
            rw [ite_eq_right hAr]; exact h
      | callTagWord t w lbl args =>
        dsimp only at h ⊢
        cases hF : findHelper? prog.helpers.toList lbl with
        | none => rw [hF] at h; exact h
        | some hf =>
          rw [hF] at h; dsimp only at h ⊢
          split at h
          · rename_i hAr
            rw [ite_eq_left hAr]
            cases hRun : runIRBlocks prog sys hf (n + 1) 0
                (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                  irst.rodataBase irst.rodataBytes) env with
            | stuck => rw [hRun] at h; exact absurd h.symm ho
            | refused c =>
              rw [hRun] at h
              rw [hBlocks _ _ _ _ (.refused c) (by simp) hRun]; exact h
            | halted rv mem' env' =>
              rw [hRun] at h
              rw [hBlocks _ _ _ _ (.halted rv mem' env') (by simp) hRun]; exact h
            | haltedTagWord a b mem' env' =>
              rw [hRun] at h
              rw [hBlocks _ _ _ _ (.haltedTagWord a b mem' env') (by simp) hRun]
              exact ihs _ _ o ho h
          · rename_i hAr
            rw [ite_eq_right hAr]; exact h
      | _ =>
        dsimp only at h ⊢
        cases hS : evalIRStmt _ irst with
        | none => rw [hS] at h; exact h
        | some irst1 => rw [hS] at h; exact ihs _ _ o ho h

end LeanSVM.Compiler.ProgramRefinement
