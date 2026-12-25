/-
  LeanSVM.Compiler.AllocBound (lean-svm#173): the static bound on the bytes `stackAlloc` takes.

  `checkAllocBound p maxDepth` computes, for every block of every function, the most bytes taken from that block to
  the function's return, callees included, and checks one inequality per block. An `alloc` on a loop or behind a
  recursion has no solution, so the same inequalities refuse it. `alloc_stays_above_frames` then says that a program
  which passes never takes the count in `stackCell` down into the frames of the deepest call.
-/
import LeanSVM.Compiler.RuntimeFrameSafety
import LeanSVM.Compiler.DataLenBoundsMem

set_option autoImplicit false

namespace LeanSVM.Compiler.AllocBound

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open Proofs LowerObservation LowerProofs ProgramRefinement ProgramMachine
open ProgramBlockRefinement ProgramCallRefinement CertifiedAdmissibility RuntimeFrameSafety CompileProofs DataLenBounds

/-! ## The check -/

/-- `need[b]`: the most bytes taken from block `b` to the return of its function, callees included. -/
structure AllocCert where
  entry : Array Nat
  helpers : List (String × Array Nat)

def AllocCert.helper (cert : AllocCert) (lbl : String) : Array Nat :=
  (cert.helpers.lookup lbl).getD #[]

/-- The bytes a whole call of the helper `lbl` takes. -/
def AllocCert.whole (cert : AllocCert) (lbl : String) : Nat :=
  (cert.helper lbl).getD 0 0

def stmtBytes (cert : AllocCert) : Stmt → Nat
  | .alloc _ size => size.toInt.toNat
  | .call _ lbl _ => cert.whole lbl
  | _ => 0

def stmtsBytes (cert : AllocCert) : List Stmt → Nat
  | [] => 0
  | s :: ss => stmtBytes cert s + stmtsBytes cert ss

def targets : Term → List BlockId
  | .jmp t _ => [t]
  | .br _ t _ e _ => [t, e]
  | .brCmp _ _ _ t _ e _ => [t, e]
  | .brCmpImm _ _ _ t _ e _ => [t, e]
  | .ret _ => []
  | .unreach => []

/-- The largest need among the successors of a block. -/
def after (need : Array Nat) : List BlockId → Nat
  | [] => 0
  | t :: ts => max (need.getD t 0) (after need ts)

def blockNeed (cert : AllocCert) (need : Array Nat) (b : Block) : Nat :=
  stmtsBytes cert b.stmts.toList + after need (targets b.term)

def stmtOk (p : Program) : Stmt → Bool
  | .alloc _ size => decide (0 ≤ size.toInt)
  | .call _ lbl _ => (findHelper? p.helpers.toList lbl).isSome
  | _ => true

def checkFunc (p : Program) (cert : AllocCert) (need : Array Nat) (f : Func) : Bool :=
  f.blocks.toList.all fun b =>
    b.stmts.toList.all (stmtOk p) && decide (blockNeed cert need b ≤ need.getD b.id 0)

/-- The frames of calls of depth up to `maxDepth` end here. -/
def frameTop (maxDepth : Nat) : Nat := 0x200000000 + 4096 * (maxDepth + 1)

/-- The bytes between the deepest frame and the cell. -/
def room (maxDepth : Nat) : Nat := 0x20003FFF8 - frameTop maxDepth

/-- The inequalities, and nothing else: the theorem below depends only on them. -/
def verifyAllocCert (p : Program) (maxDepth : Nat) (cert : AllocCert) : Bool :=
  decide (frameTop maxDepth ≤ 0x20003FFF8) &&
  checkFunc p cert cert.entry p.entry &&
  decide (cert.entry.getD 0 0 ≤ room maxDepth) &&
  p.helpers.toList.all fun h => checkFunc p cert (cert.helper h.labelPrefix) h

/-! ### Computing the certificate -/

private def roundFunc (cert : AllocCert) (cap : Nat) (f : Func) (need : Array Nat) : Array Nat :=
  f.blocks.foldl (init := need) fun need b =>
    let need := need ++ Array.replicate (b.id + 1 - need.size) 0
    need.setIfInBounds b.id (min cap (max (need.getD b.id 0) (blockNeed cert need b)))

private def round (p : Program) (cap : Nat) (cert : AllocCert) : AllocCert :=
  { entry := roundFunc cert cap p.entry cert.entry
    helpers := p.helpers.toList.map fun h =>
      (h.labelPrefix, roundFunc cert cap h (cert.helper h.labelPrefix)) }

private def rounds (p : Program) (cap : Nat) : Nat → AllocCert → AllocCert
  | 0, cert => cert
  | n + 1, cert => rounds p cap n (round p cap cert)

private def blockCount (p : Program) : Nat :=
  p.helpers.foldl (init := p.entry.blocks.size) fun n h => n + h.blocks.size

/-- Without a loop or a recursion that allocates, a longest path visits each block at most once. -/
def computeAllocCert (p : Program) (maxDepth : Nat) : AllocCert :=
  rounds p (room maxDepth + 1) (blockCount p + 1) ⟨#[], []⟩

def checkAllocBound (p : Program) (maxDepth : Nat) : Bool :=
  verifyAllocCert p maxDepth (computeAllocCert p maxDepth)

/-- Why `checkAllocBound` refused. -/
def explainAllocBound (p : Program) (maxDepth : Nat) : Option String :=
  if checkAllocBound p maxDepth then none else
  let cert := computeAllocCert p maxDepth
  let next := round p (room maxDepth + 1) cert
  let funcs := (p.entry.name, cert.entry, next.entry) ::
    p.helpers.toList.map fun h => (h.name, cert.helper h.labelPrefix, next.helper h.labelPrefix)
  match funcs.find? (fun f => f.2.1 != f.2.2) with
  | some f => some s!"`{f.1}` allocates on a loop (lean-svm#258)"
  | none =>
    if frameTop maxDepth ≤ 0x20003FFF8 ∧ room maxDepth < cert.entry.getD 0 0 then
      some s!"`{p.entry.name}` may take {cert.entry.getD 0 0} bytes of stack buffers or more; {room maxDepth} are free"
    else some "an `alloc` of a negative size, a call of a missing function, or calls too deep for a buffer region"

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
private def Table (p : Program) (cert : AllocCert) (f : Func) (need : Array Nat) : Prop :=
  checkFunc p cert need f = true

private theorem table_block {p cert f need bid b} (h : Table p cert f need)
    (find : findBlock? f.blocks.toList bid = some b) :
    b.stmts.toList.all (stmtOk p) = true ∧ blockNeed cert need b ≤ need.getD bid 0 := by
  have mem : b ∈ f.blocks.toList := List.mem_of_find?_eq_some find
  have id : b.id = bid := by
    have := List.find?_some find
    simpa using this
  have := List.all_eq_true.mp h b mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact id ▸ this

private theorem after_target {need ts t} (h : t ∈ ts) : need.getD t 0 ≤ after need ts := by
  induction ts with
  | nil => exact nomatch h
  | cons u us ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem jump_target {t st tgt args} (h : evalIRTerm t st = .jump tgt args) : tgt ∈ targets t := by
  cases t with
  | ret v => cases h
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
private theorem plain_taken {p ec hs x f fc d saved s ss ir env ir' cert} {bound : Nat}
    (kept : CellKept p ec hs x) (reach : Reach p ec hs x f fc d saved (.stmts (s :: ss)) ir env)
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
  · have same := kept.1 f fc d saved s ss ir env ir' reach (fun dst n h => alloc ⟨dst, n, h⟩) run
    simp only [taken, same]
    omega

/-- The helpers have certificates, so that the states inside a call are `Reach` states. -/
def HelpersCovered (p : Program) (hs : List FuncCert) : Prop :=
  ∀ hf ∈ p.helpers.toList, ∃ hc ∈ hs, hc.func.name = hf.name

private theorem helper_of_find {p : Program} {lbl hf} (h : findHelper? p.helpers.toList lbl = some hf) :
    hf ∈ p.helpers.toList ∧ hf.labelPrefix = lbl := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

private theorem verify_parts {p maxDepth cert} (h : verifyAllocCert p maxDepth cert = true) :
    frameTop maxDepth ≤ 0x20003FFF8 ∧ Table p cert p.entry cert.entry ∧ cert.entry.getD 0 0 ≤ room maxDepth ∧
      ∀ hf ∈ p.helpers.toList, Table p cert hf (cert.helper hf.labelPrefix) := by
  simp only [verifyAllocCert, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun hf mem => List.all_eq_true.mp h.2 hf mem⟩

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
      (∀ f need fc d saved bid ir env rv mem' env', Table p cert f need →
        Reach p ec hs x f fc d saved (.block bid) ir env → taken ir.mem + need.getD bid 0 ≤ bound →
        evalIRProgBlocks p solanaSyscallSem f fuel bid ir env = .halted rv mem' env' →
        taken mem' ≤ taken ir.mem + need.getD bid 0) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    have blocks : ∀ f need fc d saved bid ir env rv mem' env', Table p cert f need →
        Reach p ec hs x f fc d saved (.block bid) ir env → taken ir.mem + need.getD bid 0 ≤ bound →
        evalIRProgBlocks p solanaSyscallSem f fuel bid ir env = .halted rv mem' env' →
        taken mem' ≤ taken ir.mem + need.getD bid 0 := by
      intro f need fc d saved bid ir env rv mem' env' table reach small run
      cases fuel with
      | zero => simp [evalIRProgBlocks] at run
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
        have rest := blocksN f need fc d saved tgt _ env1 rv mem' env' table next (by rw [same]; omega) run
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
            have callee := blocks hf _ hc (d + 1) _ 0 _ env rv mem' env1 (tables hf mem) inside
              (by
                have : taken (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                    ir.rodataBase ir.rodataBytes).mem = taken ir.mem := by exact congrArg (fun m => taken m) (bindParallelVals_mem _ _)
                rw [this, le]
                omega) halted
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
        | _ =>
          have step : ∀ ir1, evalIRStmt _ ir = some ir1 → _ := fun ir1 h => And.intro
            (plain_taken (cert := cert) (bound := bound) kept reach ok.1 h (by omega) fits) (Reach.plain reach h)
          simp only [evalIRProgBlocks.evalIRProgStmts] at run
          split at run
          · cases run
          rename_i ir1 one
          obtain ⟨le, next⟩ := step ir1 one
          have := tail f fc d saved ir1 env ir' env' next ok.2 (by omega) run
          omega
    exact ⟨stmts, blocks⟩

end

private theorem taken_zero {x : Input}
    (zero : ∀ a : UInt64, 0x200000000 ≤ a.toNat → a.toNat < 0x200040000 → x.initMem a = 0) :
    taken x.initMem = 0 := by
  have byte : ∀ i : UInt64, i.toNat < 8 → x.initMem (stackCell + i) = 0 := fun i small => by
    have at_ : (stackCell + i).toNat = 0x20003FFF8 + i.toNat := by
      rw [UInt64.toNat_add, show stackCell.toNat = 0x20003FFF8 from by decide, Nat.mod_eq_of_lt (by omega)]
    exact zero _ (by omega) (by omega)
  have first : x.initMem stackCell = 0 := by simpa using byte 0 (by decide)
  simp [taken, loadBytes, first, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide),
    byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]

private theorem init_taken (g : Func) (args : List UInt64) (m : UInt64 → UInt8) (sp rb : UInt64) (rd : ByteArray) :
    taken (initFuncIRState g args m sp rb rd).mem = taken m :=
  congrArg (fun m => taken m) (bindParallelVals_mem _ _)

private theorem bound_taken (ps args : Array VReg) (st : IRState) :
    taken (LowerProofs.bindBlockParams ps args st).mem = taken st.mem :=
  congrArg (fun m => taken m) (bindParallelVals_mem _ _)

/-- The invariant of a run: what is taken so far and what the current function may still take fit. -/
private def Within (p : Program) (cert : AllocCert) (bound : Nat) (f : Func) (loc : Location) (ir : IRState) : Prop :=
  ∃ need, Table p cert f need ∧
    match loc with
    | .block bid => taken ir.mem + need.getD bid 0 ≤ bound
    | .stmts ss => ss.all (stmtOk p) = true ∧ taken ir.mem + stmtsBytes cert ss ≤ bound

private theorem reach_within {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input} {cert : AllocCert}
    {maxDepth : Nat} (checked : verifyAllocCert p maxDepth cert = true)
    (zero : ∀ a : UInt64, 0x200000000 ≤ a.toNat → a.toNat < 0x200040000 → x.initMem a = 0)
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
      (congrArg (fun m => taken m) (bindParallelVals_mem _ _)).trans (taken_zero zero)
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
    have := plain_taken (cert := cert) (bound := room maxDepth) kept reach ok.1 run (by omega) fits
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
    have mine := (run_taken (bound := room maxDepth) kept covered tables fits _).2 _ _ _ _ _ _ _ _ _ _ _
      (tables _ mem) inside (by rw [init_taken]; exact enough _ (congrArg cert.whole label)) halted
    rw [init_taken, label] at mine
    have back : ∀ (dst : Option VReg) (ir : IRState) rv mem', taken (retState ir dst rv mem').mem = taken mem' :=
      fun dst _ _ _ => by cases dst <;> rfl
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
    (zero : ∀ a : UInt64, 0x200000000 ≤ a.toNat → a.toNat < 0x200040000 → x.initMem a = 0)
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

end LeanSVM.Compiler.AllocBound

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.AllocBound."
