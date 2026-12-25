/-
  LeanSVM.Compiler.AllocBound (lean-svm#173): soundness of `checkAllocBound` (`AllocCheck`).
  `alloc_stays_above_frames` says that a program which passes never takes the count in `stackCell` down into the
  frames of the deepest call.
-/
import LeanSVM.Compiler.AllocCheck
import LeanSVM.Compiler.RuntimeFrameSafety
import LeanSVM.Compiler.DataLenBoundsMem

set_option autoImplicit false

namespace LeanSVM.Compiler.AllocBound

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open Proofs LowerObservation LowerProofs ProgramRefinement ProgramMachine
open ProgramBlockRefinement ProgramCallRefinement CertifiedAdmissibility RuntimeFrameSafety CompileProofs DataLenBounds

/-! ## Soundness -/

/-- The count of bytes taken. -/
def taken (mem : UInt64 → UInt8) : Nat := (loadBytes mem stackCell .b8).toNat

/-- Nothing but `alloc` changes the count: the premise of the bound. It is about every reachable statement and
syscall; a call changes memory only through the statements of the callee, which are reachable themselves. -/
def CellKept (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  (∀ f fc d saved s ss ir env ir', Reach p ec hs x f fc d saved (.stmts (s :: ss)) ir env →
    (∀ dst n, s ≠ .alloc dst n) → evalIRStmt s ir = some ir' →
    loadBytes ir'.mem stackCell .b8 = loadBytes ir.mem stackCell .b8) ∧
  (∀ f fc d saved dst sym args ss ir env rv mem' env',
    Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
    solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
    loadBytes mem' stackCell .b8 = loadBytes ir.mem stackCell .b8)

/-- The table of the function `f` satisfies the inequalities. -/
def Table (p : Program) (cert : AllocCert) (f : Func) (need : Array Nat) : Prop :=
  checkFunc p cert need f = true

theorem table_block {p cert f need bid b} (h : Table p cert f need)
    (find : findBlock? f.blocks.toList bid = some b) :
    b.stmts.toList.all (stmtOk p) = true ∧ blockNeed cert need b ≤ need.getD bid 0 := by
  have mem : b ∈ f.blocks.toList := List.mem_of_find?_eq_some find
  have id : b.id = bid := by
    have := List.find?_some find
    simpa using this
  have := List.all_eq_true.mp h b mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact id ▸ this

theorem after_target {need ts t} (h : t ∈ ts) : need.getD t 0 ≤ after need ts := by
  induction ts with
  | nil => exact nomatch h
  | cons u us ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem jump_target {t st tgt args} (h : evalIRTerm t st = .jump tgt args) : tgt ∈ targets t := by
  cases t with
  | ret v => cases h
  | retTagWord t w => cases h
  | unreach => cases h
  | jmp u a => cases h; exact List.mem_singleton_self _
  | br c u a e b =>
    simp only [evalIRTerm] at h
    split at h <;> cases h <;> simp [targets]
  | brCmp op l r u a e b =>
    simp only [evalIRTerm] at h
    split at h <;> cases h <;> simp [targets]
  | brCmpImm op l i u a e b =>
    simp only [evalIRTerm] at h
    split at h <;> cases h <;> simp [targets]

/-- One statement that is neither a call nor a syscall takes at most its bytes. -/
theorem plain_taken {p s ir ir' cert} {bound : Nat}
    (same : (∀ dst n, s ≠ .alloc dst n) → evalIRStmt s ir = some ir' →
      loadBytes ir'.mem stackCell .b8 = loadBytes ir.mem stackCell .b8)
    (ok : stmtOk p s = true) (run : evalIRStmt s ir = some ir')
    (small : taken ir.mem + stmtBytes cert s ≤ bound) (fits : bound < 2 ^ 64) :
    taken ir'.mem ≤ taken ir.mem + stmtBytes cert s := by
  by_cases alloc : ∃ dst n, s = .alloc dst n
  · obtain ⟨dst, n, rfl⟩ := alloc
    have nonneg : 0 ≤ n.toInt := by simpa [stmtOk] using ok
    simp only [evalIRStmt, Option.some.injEq] at run
    subst run
    simp only [taken, IRState.setVReg, IRState.setMem, loadBytes_storeBytes_b8_same, evalBinImm]
    simp only [stmtBytes, taken] at small ⊢
    have := signExt32_add_toNat (a := loadBytes ir.mem stackCell .b8) (imm := n) (by omega) (by omega)
    have add : evalBinImm .add64 (loadBytes ir.mem stackCell .b8) n =
        loadBytes ir.mem stackCell .b8 + signExt32 n := rfl
    simp only [evalBinImm] at add ⊢
    rw [add]
    omega
  · have kept := same (fun dst n h => alloc ⟨dst, n, h⟩) run
    simp only [taken, kept]
    omega

/-- The helpers have certificates, so that the states inside a call are `Reach` states. -/
def HelpersCovered (p : Program) (hs : List FuncCert) : Prop :=
  ∀ hf ∈ p.helpers.toList, ∃ hc ∈ hs, hc.func.name = hf.name

theorem helper_of_find {p : Program} {lbl hf} (h : findHelper? p.helpers.toList lbl = some hf) :
    hf ∈ p.helpers.toList ∧ hf.labelPrefix = lbl := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem verify_parts {p maxDepth cert} (h : verifyAllocCert p maxDepth cert = true) :
    frameTop maxDepth ≤ 0x20003FFF8 ∧ Table p cert p.entry cert.entry ∧ cert.entry.getD 0 0 ≤ room maxDepth ∧
      ∀ hf ∈ p.helpers.toList, Table p cert hf (cert.helper hf.labelPrefix) := by
  simp only [verifyAllocCert, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun hf mem => List.all_eq_true.mp h.2 hf mem⟩

theorem init_taken (g : Func) (args : List UInt64) (m : UInt64 → UInt8) (sp rb : UInt64) (rd : ByteArray) :
    taken (initFuncIRState g args m sp rb rd).mem = taken m :=
  congrArg (fun m => taken m) (bindParallelVals_mem _ _)

theorem bound_taken (ps args : Array VReg) (st : IRState) :
    taken (LowerProofs.bindBlockParams ps args st).mem = taken st.mem :=
  congrArg (fun m => taken m) (bindParallelVals_mem _ _)

/-- The memory a run of blocks ends in. -/
private def outMem {σ : Type} : IRProgOutcome σ → Option (UInt64 → UInt8)
  | .halted _ m _ => some m
  | .haltedTagWord _ _ m _ => some m
  | .stuck => none

section
variable {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input} {cert : AllocCert} {bound : Nat}

/-- What a run of the statements and of the blocks of a reachable state takes. -/
private theorem run_taken (kept : CellKept p ec hs x) (covered : HelpersCovered p hs)
    (tables : ∀ hf ∈ p.helpers.toList, Table p cert hf (cert.helper hf.labelPrefix)) (fits : bound < 2 ^ 64) :
    ∀ fuel,
      (∀ ss f fc d saved ir env ir' env', Reach p ec hs x f fc d saved (.stmts ss) ir env →
        ss.all (stmtOk p) = true → taken ir.mem + stmtsBytes cert ss ≤ bound →
        evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', env') →
        taken ir'.mem ≤ taken ir.mem + stmtsBytes cert ss) ∧
      (∀ f need fc d saved bid ir env mem', Table p cert f need →
        Reach p ec hs x f fc d saved (.block bid) ir env → taken ir.mem + need.getD bid 0 ≤ bound →
        outMem (evalIRProgBlocks p solanaSyscallSem f fuel bid ir env) = some mem' →
        taken mem' ≤ taken ir.mem + need.getD bid 0) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    have blocks : ∀ f need fc d saved bid ir env mem', Table p cert f need →
        Reach p ec hs x f fc d saved (.block bid) ir env → taken ir.mem + need.getD bid 0 ≤ bound →
        outMem (evalIRProgBlocks p solanaSyscallSem f fuel bid ir env) = some mem' →
        taken mem' ≤ taken ir.mem + need.getD bid 0 := by
      intro f need fc d saved bid ir env mem' table reach small run
      cases fuel with
      | zero => simp [evalIRProgBlocks, outMem] at run
      | succ n =>
        obtain ⟨stmtsN, blocksN⟩ := ih n (Nat.lt_succ_self n)
        rw [evalIRProgBlocks] at run
        split at run
        · cases run
        rename_i blk find
        split at run
        · cases run
        rename_i ir1 env1 body
        obtain ⟨ok, fit⟩ := table_block table find
        unfold blockNeed at fit
        have entered := Reach.body reach find
        have first := stmtsN _ f fc d saved ir env ir1 env1 entered ok (by omega) body
        split at run
        · cases run
          have : taken ir1.mem ≤ taken ir.mem + need.getD bid 0 := by omega
          exact this
        · cases run
          have : taken ir1.mem ≤ taken ir.mem + need.getD bid 0 := by omega
          exact this
        · cases run
        rename_i tgt args jump
        split at run
        · cases run
        rename_i tb findT
        split at run
        rotate_left
        · cases run
        rename_i arity
        simp only [beq_iff_eq] at arity
        have next := Reach.jump reach find body jump findT arity
        have le := after_target (need := need) (jump_target jump)
        have same : taken (LowerProofs.bindBlockParams tb.params args ir1).mem = taken ir1.mem := by
          exact congrArg (fun m => taken m) (bindParallelVals_mem _ _)
        have rest := blocksN f need fc d saved tgt _ env1 mem' table next (by rw [same]; omega) run
        rw [same] at rest
        omega
    have stmts : ∀ ss f fc d saved ir env ir' env', Reach p ec hs x f fc d saved (.stmts ss) ir env →
        ss.all (stmtOk p) = true → taken ir.mem + stmtsBytes cert ss ≤ bound →
        evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', env') →
        taken ir'.mem ≤ taken ir.mem + stmtsBytes cert ss := by
      intro ss
      induction ss with
      | nil =>
        intro f fc d saved ir env ir' env' _ _ _ run
        rw [evalIRProgStmts_nil] at run
        cases run
        exact Nat.le_add_right _ _
      | cons s ss tail =>
        intro f fc d saved ir env ir' env' reach ok small run
        rw [List.all_cons, Bool.and_eq_true] at ok
        simp only [stmtsBytes] at small ⊢
        cases s with
        | syscall dst sym args =>
          simp only [evalIRProgBlocks.evalIRProgStmts] at run
          split at run
          · cases run
          · rename_i rv mem' env1 call
            have same := kept.2 f fc d saved dst sym args ss ir env rv mem' env1 reach call
            have next := Reach.syscall reach call
            have at_ : taken (retState ir dst rv mem').mem = taken ir.mem := by
              cases dst
              all_goals exact congrArg UInt64.toNat same
            have := tail f fc d saved (retState ir dst rv mem') env1 ir' env' next ok.2
              (by rw [at_]; simp only [stmtBytes] at small; omega) (by cases dst <;> exact run)
            rw [at_] at this
            simp only [stmtBytes]
            omega
        | call dst name args =>
          simp only [evalIRProgBlocks.evalIRProgStmts] at run
          split at run
          · cases run
          · rename_i hf find
            split at run
            rotate_left
            · cases run
            rename_i arity
            simp only [beq_iff_eq] at arity
            split at run
            · cases run
            · cases run
            rename_i rv mem' env1 halted
            obtain ⟨mem, label⟩ := helper_of_find find
            obtain ⟨hc, hcMem, hcName⟩ := covered hf mem
            have inside := Reach.callee reach find arity hcMem hcName
            have whole : (cert.helper hf.labelPrefix).getD 0 0 = stmtBytes cert (.call dst name args) := by
              rw [label]
              rfl
            have le : (cert.helper hf.labelPrefix).getD 0 0 = cert.whole name := by
              rw [whole]
              rfl
            simp only [stmtBytes] at small ⊢
            have callee := blocks hf _ hc (d + 1) _ 0 _ env mem' (tables hf mem) inside
              (by
                rw [init_taken, le]
                omega) (congrArg outMem halted)
            have back : taken (retState ir dst rv mem').mem = taken mem' := by
              cases dst
              all_goals rfl
            have next := Reach.resume reach find arity halted
            have mine : taken mem' ≤ taken ir.mem + cert.whole name := by
              have start : taken (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                  ir.rodataBase ir.rodataBytes).mem = taken ir.mem :=
                congrArg (fun m => taken m) (bindParallelVals_mem _ _)
              rw [start, le] at callee
              exact callee
            have := tail f fc d saved (retState ir dst rv mem') env1 ir' env' next ok.2
              (by rw [back]; omega) (by cases dst <;> exact run)
            rw [back] at this
            omega
        | callTagWord t w name args =>
          simp only [evalIRProgBlocks.evalIRProgStmts] at run
          split at run
          · cases run
          · rename_i hf find
            split at run
            rotate_left
            · cases run
            rename_i arity
            simp only [beq_iff_eq] at arity
            split at run
            · cases run
            · cases run
            rename_i a b mem' env1 halted
            obtain ⟨mem, label⟩ := helper_of_find find
            obtain ⟨hc, hcMem, hcName⟩ := covered hf mem
            have inside := Reach.calleeTagWord reach find arity hcMem hcName
            have whole : (cert.helper hf.labelPrefix).getD 0 0 = stmtBytes cert (.callTagWord t w name args) := by
              rw [label]
              rfl
            have le : (cert.helper hf.labelPrefix).getD 0 0 = cert.whole name := by
              rw [whole]
              rfl
            simp only [stmtBytes] at small ⊢
            have callee := blocks hf _ hc (d + 1) _ 0 _ env mem' (tables hf mem) inside
              (by
                rw [init_taken, le]
                omega) (congrArg outMem halted)
            have back : taken (((ir.setMem mem').setVReg t a).setVReg w b).mem = taken mem' := rfl
            have next := Reach.resumeTagWord reach find arity halted
            have mine : taken mem' ≤ taken ir.mem + cert.whole name := by
              have start : taken (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                  ir.rodataBase ir.rodataBytes).mem = taken ir.mem :=
                congrArg (fun m => taken m) (bindParallelVals_mem _ _)
              rw [start, le] at callee
              exact callee
            have := tail f fc d saved (((ir.setMem mem').setVReg t a).setVReg w b) env1 ir' env' next ok.2
              (by rw [back]; omega) run
            rw [back] at this
            omega
        | _ =>
          have step : ∀ ir1, evalIRStmt _ ir = some ir1 → _ := fun ir1 h => And.intro
            (plain_taken (cert := cert) (bound := bound) (kept.1 _ _ _ _ _ _ _ _ _ reach) ok.1 h (by omega) fits) (Reach.plain reach h)
          simp only [evalIRProgBlocks.evalIRProgStmts] at run
          split at run
          · cases run
          rename_i ir1 one
          obtain ⟨le, next⟩ := step ir1 one
          have := tail f fc d saved ir1 env ir' env' next ok.2 (by omega) run
          omega
    exact ⟨stmts, blocks⟩

end

/-- The invariant of a run: what is taken so far and what the current function may still take fit. -/
private def Within (p : Program) (cert : AllocCert) (bound : Nat) (f : Func) (loc : Location) (ir : IRState) : Prop :=
  ∃ need, Table p cert f need ∧
    match loc with
    | .block bid => taken ir.mem + need.getD bid 0 ≤ bound
    | .stmts ss => ss.all (stmtOk p) = true ∧ taken ir.mem + stmtsBytes cert ss ≤ bound

private theorem reach_within {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input} {cert : AllocCert}
    {maxDepth : Nat} (checked : verifyAllocCert p maxDepth cert = true)
    (zero : loadBytes x.initMem stackCell .b8 = 0)
    (covered : HelpersCovered p hs) (kept : CellKept p ec hs x)
    {f fc d saved loc ir env} (reach : Reach p ec hs x f fc d saved loc ir env) :
    Within p cert (room maxDepth) f loc ir := by
  obtain ⟨_, entryTable, entryFits, tables⟩ := verify_parts checked
  have fits : room maxDepth < 2 ^ 64 := by
    unfold room
    omega
  induction reach with
  | entry =>
    refine ⟨cert.entry, entryTable, ?_⟩
    have none : taken (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata).mem = 0 :=
      (congrArg (fun m => taken m) (bindParallelVals_mem _ _)).trans (by rw [taken, zero]; rfl)
    simp only [none]
    omega
  | body _ find ih =>
    obtain ⟨need, table, within⟩ := ih
    obtain ⟨ok, fit⟩ := table_block table find
    unfold blockNeed at fit
    exact ⟨need, table, ok, by simp only at within; omega⟩
  | plain reach run ih =>
    obtain ⟨need, table, ok, small⟩ := ih
    rw [List.all_cons, Bool.and_eq_true] at ok
    simp only [stmtsBytes] at small
    have := plain_taken (cert := cert) (bound := room maxDepth) (kept.1 _ _ _ _ _ _ _ _ _ reach) ok.1 run (by omega) fits
    exact ⟨need, table, ok.2, by omega⟩
  | syscall reach call ih =>
    obtain ⟨need, table, ok, small⟩ := ih
    rw [List.all_cons, Bool.and_eq_true] at ok
    simp only [stmtsBytes] at small
    have same := kept.2 _ _ _ _ _ _ _ _ _ _ _ _ _ reach call
    refine ⟨need, table, ok.2, ?_⟩
    have : ∀ (dst : Option VReg) (ir : IRState) rv mem', taken (retState ir dst rv mem').mem = taken mem' :=
      fun dst _ _ _ => by cases dst <;> rfl
    rw [this, show taken _ = taken _ from congrArg UInt64.toNat same]
    omega
  | callee _ find _ _ _ ih =>
    obtain ⟨_, _, _, small⟩ := ih
    simp only [stmtsBytes, stmtBytes] at small
    obtain ⟨mem, label⟩ := helper_of_find find
    refine ⟨cert.helper _, tables _ mem, ?_⟩
    rw [init_taken, label]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) small
  | resume reach find arity halted ih =>
    obtain ⟨need, table, ok, small⟩ := ih
    rw [List.all_cons, Bool.and_eq_true] at ok
    simp only [stmtsBytes, stmtBytes] at small
    obtain ⟨mem, label⟩ := helper_of_find find
    obtain ⟨hc, hcMem, hcName⟩ := covered _ mem
    have inside := Reach.callee reach find arity hcMem hcName
    refine ⟨need, table, ok.2, ?_⟩
    have enough : ∀ n, n = cert.whole _ → taken _ + n ≤ room maxDepth := fun _ h =>
      h ▸ Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) small
    have mine := (run_taken (bound := room maxDepth) kept covered tables fits _).2 _ _ _ _ _ _ _ _ _
      (tables _ mem) inside (by rw [init_taken]; exact enough _ (congrArg cert.whole label)) (congrArg outMem halted)
    rw [init_taken, label] at mine
    have back : ∀ (dst : Option VReg) (ir : IRState) rv mem', taken (retState ir dst rv mem').mem = taken mem' :=
      fun dst _ _ _ => by cases dst <;> rfl
    rw [back]
    unfold AllocCert.whole at small
    omega
  | calleeTagWord _ find _ _ _ ih =>
    obtain ⟨_, _, _, small⟩ := ih
    simp only [stmtsBytes, stmtBytes] at small
    obtain ⟨mem, label⟩ := helper_of_find find
    refine ⟨cert.helper _, tables _ mem, ?_⟩
    rw [init_taken, label]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) small
  | resumeTagWord reach find arity halted ih =>
    obtain ⟨need, table, ok, small⟩ := ih
    rw [List.all_cons, Bool.and_eq_true] at ok
    simp only [stmtsBytes, stmtBytes] at small
    obtain ⟨mem, label⟩ := helper_of_find find
    obtain ⟨hc, hcMem, hcName⟩ := covered _ mem
    have inside := Reach.calleeTagWord reach find arity hcMem hcName
    refine ⟨need, table, ok.2, ?_⟩
    have enough : ∀ n, n = cert.whole _ → taken _ + n ≤ room maxDepth := fun _ h =>
      h ▸ Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) small
    have mine := (run_taken (bound := room maxDepth) kept covered tables fits _).2 _ _ _ _ _ _ _ _ _
      (tables _ mem) inside (by rw [init_taken]; exact enough _ (congrArg cert.whole label)) (congrArg outMem halted)
    rw [init_taken, label] at mine
    have back : ∀ (ir : IRState) (t w : VReg) (a b : UInt64) (mem' : UInt64 → UInt8),
        taken (((ir.setMem mem').setVReg t a).setVReg w b).mem = taken mem' := fun _ _ _ _ _ _ => rfl
    rw [back]
    unfold AllocCert.whole at small
    omega
  | jump reach find body jump findT arity ih =>
    obtain ⟨need, table, within⟩ := ih
    obtain ⟨ok, fit⟩ := table_block table find
    unfold blockNeed at fit
    simp only at within
    have first := (run_taken (bound := room maxDepth) kept covered tables fits _).1 _ _ _ _ _ _ _ _ _
      (Reach.body reach find) ok (by omega) body
    have le := after_target (need := need) (jump_target jump)
    refine ⟨need, table, ?_⟩
    rw [bound_taken]
    omega

/-- **The bound** (lean-svm#173). A program that passes `checkAllocBound` never takes the count down into the frames:
in every reachable state the address `stackCell - count`, below which `alloc` has given out nothing, is at or above the
frames of the deepest call. -/
theorem alloc_stays_above_frames {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    {layout : FrameLayoutCert} (frames : checkFrameLayout layout p = true)
    (checked : checkAllocBound p layout.maxDepth = true)
    (zero : loadBytes x.initMem stackCell .b8 = 0)
    (covered : HelpersCovered p hs) (kept : CellKept p ec hs x)
    {f fc d saved loc ir env} (reach : Reach p ec hs x f fc d saved loc ir env) :
    d ≤ layout.maxDepth ∧ frameTop layout.maxDepth ≤ stackCell.toNat - taken ir.mem := by
  refine ⟨reach_depth_bound frames reach, ?_⟩
  obtain ⟨top, _⟩ := verify_parts checked
  have small : taken ir.mem ≤ room layout.maxDepth := by
    obtain ⟨need, _, within⟩ := reach_within checked zero covered kept reach
    cases loc with
    | block bid => exact Nat.le_trans (Nat.le_add_right _ _) within
    | stmts ss => exact Nat.le_trans (Nat.le_add_right _ _) within.2
  have cell : stackCell.toNat = 0x20003FFF8 := by decide
  unfold room at small
  omega

/-- The certificate's own check of the program covers every helper. -/
theorem helpersCovered_of_validate {p : Program} {ec : FuncCert} {hs : List FuncCert}
    (valid : validateProgramRefinement p ec hs = true) : HelpersCovered p hs := by
  simp only [validateProgramRefinement, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨_, length⟩, same⟩, _⟩, _⟩ := valid
  intro hf mem
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
  have hi' : i < hs.length := by rw [length]; simpa using hi
  have pair : (hs[i], hf) ∈ List.zip hs p.helpers.toList :=
    List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip]; omega, by simp only [List.getElem_zip, eq]⟩
  exact ⟨hs[i], List.getElem_mem hi', (same _ pair).1.1.1.1⟩

/-- `alloc_stays_above_frames` for the certificates that `certify` has checked. -/
theorem alloc_stays_above_frames_of_validated {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    {layout : FrameLayoutCert} (frames : checkFrameLayout layout p = true)
    (checked : checkAllocBound p layout.maxDepth = true)
    (zero : loadBytes x.initMem stackCell .b8 = 0)
    (valid : validateProgramRefinement p ec hs = true) (kept : CellKept p ec hs x)
    {f fc d saved loc ir env} (reach : Reach p ec hs x f fc d saved loc ir env) :
    d ≤ layout.maxDepth ∧ frameTop layout.maxDepth ≤ stackCell.toNat - taken ir.mem :=
  alloc_stays_above_frames frames checked zero (helpersCovered_of_validate valid) kept reach

end LeanSVM.Compiler.AllocBound


open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.AllocBound."
