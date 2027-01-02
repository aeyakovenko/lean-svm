/-
  LeanSVM.Compiler.MemWitness (`lean-svm#329`): discharges `HostSyscallExtraWitness` for
  programs without `stackAlloc` whose syscalls are `sol_memcpy_`, `sol_memset_`, `sol_memcmp_`
  (optionally alongside `sol_log_64_` and `sol_log_compute_units_`) on pointers at constant
  offsets from the input and bounded constant lengths.
-/
import LeanSVM.Compiler.WitnessCommon
import LeanSVM.Compiler.LowerReachBoundary

set_option autoImplicit false

namespace LeanSVM.Compiler.MemWitness

open LeanSVM SBPF Compiler Proofs CompileProofs LowerProofs ProgramRefinement
open SpillReachability CertifiedAdmissibility HostSafeCert LowerSyscallFraming RuntimeFrameSafety
open LowerObservation ExecutionContract ProgramCallRefinement ProgramMachine LowerReachEndToEnd
open LeanSVM.Compiler.WitnessCommon

/-- Value tracked for a register inside one block: `input + k` or a small constant `n`. -/
inductive Fact where
  | inp (k : Nat)
  | num (n : Nat)
  | numLe (n : Nat)
  deriving DecidableEq

abbrev Facts := List (VReg × Fact)

def isInp : Option Fact → Bool
  | some (.inp _) => true
  | _ => false

def isNum : Option Fact → Bool
  | some (.num _) => true
  | some (.numLe _) => true
  | _ => false

def stepFacts (m : Facts) : Stmt → Facts
  | .constImm d n =>
    if n.toNat ≤ maxOff then (d, .num n.toNat) :: killReg m d else killReg m d
  | .mov d src =>
    match m.lookup src with
    | some f => (d, f) :: killReg m d
    | none => killReg m d
  | .binImm .add64 d src imm =>
    match m.lookup src with
    | some (.inp k) =>
      let i := (signExt32 imm).toNat
      if i ≤ maxStep ∧ k + i ≤ maxOff then (d, .inp (k + i)) :: killReg m d else killReg m d
    | some (.num n) =>
      let i := (signExt32 imm).toNat
      if i ≤ maxStep ∧ n + i ≤ maxOff then (d, .num (n + i)) :: killReg m d else killReg m d
    | some (.numLe _) => killReg m d
    | none => killReg m d
  | s =>
    match stmtWriteVReg? s with
    | some d => killReg m d
    | none => m

def checkMemCall (m : Facts) (sym : String) (args : Array VReg) : Bool :=
  match sym with
  | "sol_log_64_" | "sol_log_compute_units_" => true
  | "sol_memcpy_" =>
    match args[0]?, args[1]?, args[2]? with
    | some r0, some r1, some r2 =>
      isInp (m.lookup r0) && isInp (m.lookup r1) && isNum (m.lookup r2)
    | _, _, _ => false
  | "sol_memset_" =>
    match args[0]?, args[2]? with
    | some r0, some r2 => isInp (m.lookup r0) && isNum (m.lookup r2)
    | _, _ => false
  | "sol_memcmp_" =>
    match args[0]?, args[1]?, args[2]?, args[3]? with
    | some r0, some r1, some r2, some r3 =>
      isInp (m.lookup r0) && isInp (m.lookup r1) && isNum (m.lookup r2) && isInp (m.lookup r3)
    | _, _, _, _ => false
  | _ => false

def checkStmts (q : VReg) : Facts → List Stmt → Bool
  | _, [] => true
  | m, s :: rest =>
    let ok := match s with
      | .syscall _ sym args => checkMemCall m sym args
      | .call .. => false
      | .callTagWord .. => false
      | _ => true
    ok && (stmtWriteVReg? s != some q) && checkStmts q (stepFacts m s) rest

/-- True when `r` is never a parameter or block parameter and every write to `r` in `f` is `constImm r v`. -/
def isSafeConst (f : Func) (q r : VReg) (v : UInt64) : Bool :=
  r != q && v.toNat ≤ maxOff &&
    f.blocks.toList.all fun b =>
      !b.params.toList.contains r &&
      b.stmts.toList.all fun s =>
        stmtWriteVReg? s != some r ||
        match s with
        | .constImm d w => d == r && w == v
        | _ => false

/-- Function-wide constant upper bounds that hold at every reachable point of `f`. -/
def constFacts (f : Func) (q : VReg) : Facts :=
  f.blocks.toList.flatMap fun b =>
    b.stmts.toList.filterMap fun s =>
      match s with
      | .constImm d v => if isSafeConst f q d v then some (d, .numLe v.toNat) else none
      | _ => none

def initFacts (f : Func) (q : VReg) : Facts :=
  (q, .inp 0) :: constFacts f q

def checkMemArgs (p : Program) : Bool :=
  match p.entry.params.toList with
  | [q] =>
    let init := initFacts p.entry q
    p.helpers.toList.isEmpty && p.rodata.size == 0 &&
      p.entry.blocks.toList.all fun b => !b.params.toList.contains q && checkStmts q init b.stmts.toList
  | _ => false

private def FactsOk (ptr : UInt64) (m : Facts) (ir : IRState) : Prop :=
  ∀ r f, m.lookup r = some f →
    match f with
    | .inp k => k ≤ maxOff ∧ ir.vregs r = ptr + UInt64.ofNat k
    | .num n => n ≤ maxOff ∧ ir.vregs r = UInt64.ofNat n
    | .numLe n => n ≤ maxOff ∧ (ir.vregs r).toNat ≤ n

private theorem factsOk_setVReg {ptr : UInt64} {m : Facts} {ir : IRState} {d : VReg} {v : UInt64}
    (hOk : FactsOk ptr m ir) : FactsOk ptr (killReg m d) (ir.setVReg d v) := by
  intro r f hr
  obtain ⟨hne, hOld⟩ := lookup_killReg hr
  have hEq : (ir.setVReg d v).vregs r = ir.vregs r := by
    simp only [IRState.setVReg, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have h := hOk r f hOld
  cases f with
  | inp k => exact ⟨h.1, hEq.trans h.2⟩
  | num n => exact ⟨h.1, hEq.trans h.2⟩
  | numLe n => exact ⟨h.1, hEq ▸ h.2⟩

private theorem factsOk_cons {ptr : UInt64} {m : Facts} {ir : IRState} {d : VReg} {f : Fact}
    (hOk : FactsOk ptr m ir)
    (hd : match f with
      | .inp k => k ≤ maxOff ∧ ir.vregs d = ptr + UInt64.ofNat k
      | .num n => n ≤ maxOff ∧ ir.vregs d = UInt64.ofNat n
      | .numLe n => n ≤ maxOff ∧ (ir.vregs d).toNat ≤ n) :
    FactsOk ptr ((d, f) :: m) ir := by
  intro r f' hr
  simp only [List.lookup] at hr
  split at hr
  · rename_i heq
    have hrd : r = d := beq_iff_eq.mp heq
    subst hrd
    cases hr
    exact hd
  · exact hOk r f' hr

private theorem factsOk_mem {ptr : UInt64} {m : Facts} {ir : IRState} {mem' : Memory}
    (hOk : FactsOk ptr m ir) : FactsOk ptr m { ir with mem := mem' } := hOk

private theorem factsOk_retState {ptr : UInt64} {m : Facts} {ir : IRState}
    {dst : Option VReg} {sym : String} {args : Array VReg} {rv : UInt64} {mem' : Memory}
    (hOk : FactsOk ptr m ir) :
    FactsOk ptr (stepFacts m (.syscall dst sym args)) (retState ir dst rv mem') := by
  cases dst with
  | none => exact fun r f hr => hOk r f hr
  | some d =>
    intro r f hr
    change (killReg m d).lookup r = some f at hr
    obtain ⟨hne, hOld⟩ := lookup_killReg hr
    have hEq := retState_keeps (ir := ir) (dst := some d) (rv := rv) (mem' := mem')
      (fun e => hne (Option.some.inj e).symm)
    have h := hOk r f hOld
    cases f with
    | inp k => exact ⟨h.1, hEq.trans h.2⟩
    | num n => exact ⟨h.1, hEq.trans h.2⟩
    | numLe n => exact ⟨h.1, hEq ▸ h.2⟩

private theorem factsOk_evalIRStmt {ptr : UInt64} {m : Facts} {s : Stmt} {ir ir' : IRState}
    (hOk : FactsOk ptr m ir) (hEval : evalIRStmt s ir = some ir') :
    FactsOk ptr (stepFacts m s) ir' := by
  cases s with
  | constImm d n =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp only [stepFacts]
    split
    · rename_i hle
      refine factsOk_cons (factsOk_setVReg hOk) ⟨hle, ?_⟩
      simp [IRState.setVReg, UInt64.ofNat_toNat]
    · exact factsOk_setVReg hOk
  | mov d src =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp only [stepFacts]
    cases hL : m.lookup src with
    | none => exact factsOk_setVReg hOk
    | some f =>
      have hf := hOk src f hL
      refine factsOk_cons (factsOk_setVReg hOk) ?_
      cases f with
      | inp k => exact ⟨hf.1, by simp [IRState.setVReg, hf.2]⟩
      | num n => exact ⟨hf.1, by simp [IRState.setVReg, hf.2]⟩
      | numLe n => exact ⟨hf.1, by simp [IRState.setVReg, hf.2]⟩
  | binImm op d src imm =>
    simp only [evalIRStmt] at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · cases hEval
        cases op with
    | add64 =>
      cases hL : m.lookup src with
      | none => simp only [stepFacts, hL]; exact factsOk_setVReg hOk
      | some f =>
        cases f with
        | inp k =>
          simp only [stepFacts, hL]
          split
          · rename_i hB
            have hf := hOk src (.inp k) hL
            refine factsOk_cons (factsOk_setVReg hOk) ⟨hB.2, ?_⟩
            simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, evalBinImm, BinOp.is32,
              BinOp.toAluOp, evalAlu64, Bool.false_eq_true, hf.2]
            rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
          · exact factsOk_setVReg hOk
        | numLe _ => simp only [stepFacts, hL]; exact factsOk_setVReg hOk
        | num n =>
          simp only [stepFacts, hL]
          split
          · rename_i hB
            have hf := hOk src (.num n) hL
            refine factsOk_cons (factsOk_setVReg hOk) ⟨hB.2, ?_⟩
            simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, evalBinImm, BinOp.is32,
              BinOp.toAluOp, evalAlu64, Bool.false_eq_true, hf.2]
            rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
          · exact factsOk_setVReg hOk
    | _ =>
      simp only [stepFacts, stmtWriteVReg?]
      exact factsOk_setVReg hOk
  | constRodata d _ | neg64 d _ | cmp _ d _ _ | load _ d _ _
  | loadStack _ d _ | stackAddr d _ | rodataLoad _ d _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp only [stepFacts, stmtWriteVReg?]
    exact factsOk_setVReg hOk
  | binOp _ d _ _ =>
    simp only [stepFacts, stmtWriteVReg?]
    simp only [evalIRStmt] at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · cases hEval
        exact factsOk_setVReg hOk
  | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp only [stepFacts, stmtWriteVReg?]
    exact factsOk_mem hOk
  | alloc d _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp only [stepFacts, stmtWriteVReg?]
    exact factsOk_setVReg (factsOk_mem hOk)
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
    simp only [evalIRStmt] at hEval
    cases hEval

private theorem checkStmts_append {q : VReg} (pre suf : List Stmt) (m : Facts)
    (h : checkStmts q m (pre ++ suf) = true) :
    checkStmts q (pre.foldl stepFacts m) suf = true := by
  induction pre generalizing m with
  | nil => exact h
  | cons s pre ih =>
    simp only [List.cons_append, checkStmts, Bool.and_eq_true] at h
    exact ih (stepFacts m s) h.2

private theorem checkStmts_writes {q : VReg} (ss : List Stmt) (m : Facts)
    (h : checkStmts q m ss = true) :
    ∀ s ∈ ss, stmtWriteVReg? s ≠ some q := by
  induction ss generalizing m with
  | nil => intro _ hm; cases hm
  | cons s ss ih =>
    simp only [checkStmts, Bool.and_eq_true, bne_iff_ne] at h
    intro s' hs'
    rcases List.mem_cons.mp hs' with rfl | hm
    · exact h.1.2
    · exact ih (stepFacts m s) h.2 s' hm

private theorem check_parts {p : Program} (hC : checkMemArgs p = true) :
    ∃ q, p.entry.params.toList = [q] ∧ p.helpers.toList = [] ∧ p.rodata.size = 0 ∧
      ∀ b ∈ p.entry.blocks.toList, q ∉ b.params.toList ∧
        checkStmts q (initFacts p.entry q) b.stmts.toList = true := by
  unfold checkMemArgs at hC
  cases hp : p.entry.params.toList with
  | nil => simp [hp] at hC
  | cons q rest =>
    cases rest with
    | cons _ _ => simp [hp] at hC
    | nil =>
      simp only [hp, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.all_eq_true] at hC
      refine ⟨q, rfl, hC.1.1, hC.1.2, fun b hb => ?_⟩
      have hb' := hC.2 b hb
      exact ⟨by simpa [List.contains_iff_mem] using hb'.1, hb'.2⟩

private theorem bindBlockParams_keeps {ps args : Array VReg} {ir : IRState} {q : VReg}
    (hq : q ∉ ps.toList) : (bindBlockParams ps args ir).vregs q = ir.vregs q :=
  bindParallelVals_vregs_not_mem ir _ q (fun _ _ h e => hq (e ▸ (List.of_mem_zip h).1))

private theorem mem_constFacts {f : Func} {q r : VReg} {fa : Fact}
    (h : (r, fa) ∈ constFacts f q) :
    ∃ v : UInt64, fa = .numLe v.toNat ∧ isSafeConst f q r v = true := by
  unfold constFacts at h
  simp only [List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨_, _, s, _, hs⟩ := h
  cases s with
  | constImm d v =>
    dsimp only at hs
    split at hs
    · rename_i hSafe
      cases hs
      exact ⟨v, rfl, hSafe⟩
    · cases hs
  | _ => cases hs

private theorem safeConst_parts {f : Func} {q r : VReg} {v : UInt64} (h : isSafeConst f q r v = true) :
    r ≠ q ∧ v.toNat ≤ maxOff ∧
      ∀ b ∈ f.blocks.toList, r ∉ b.params.toList ∧
        ∀ s ∈ b.stmts.toList, stmtWriteVReg? s ≠ some r ∨ s = .constImm r v := by
  unfold isSafeConst at h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2, fun b hb => ?_⟩
  have hb' := h.2 b hb
  refine ⟨by simpa [List.contains_iff_mem] using hb'.1, fun s hs => ?_⟩
  have hs' := hb'.2 s hs
  rcases Bool.or_eq_true _ _ |>.mp hs' with hNe | hEq
  · exact .inl (bne_iff_ne.mp hNe)
  · cases s with
    | constImm d w =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hEq
      exact .inr (by rw [hEq.1, hEq.2])
    | _ => simp at hEq

private theorem safeConst_evalIRStmt {f : Func} {q r : VReg} {v : UInt64}
    (hSafe : isSafeConst f q r v = true) {b : Block} (hb : b ∈ f.blocks.toList)
    {s : Stmt} (hs : s ∈ b.stmts.toList) {ir ir' : IRState}
    (hEval : evalIRStmt s ir = some ir') (hPrev : (ir.vregs r).toNat ≤ v.toNat) :
    (ir'.vregs r).toNat ≤ v.toNat := by
  rcases ((safeConst_parts hSafe).2.2 b hb).2 s hs with hNe | rfl
  · rw [evalIRStmt_keeps hEval hNe]; exact hPrev
  · simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp [IRState.setVReg]

private theorem safeConst_progStmts {p : Program} {fuel : Nat} {q r : VReg} {v : UInt64}
    (hH : p.helpers.toList = []) (hSafe : isSafeConst p.entry q r v = true)
    {b : Block} (hb : b ∈ p.entry.blocks.toList)
    (ss : List Stmt) (hSub : ∀ s ∈ ss, s ∈ b.stmts.toList)
    (ir ir' : IRState) (env env' : Host)
    (h : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', env'))
    (hPrev : (ir.vregs r).toNat ≤ v.toNat) :
    (ir'.vregs r).toNat ≤ v.toNat := by
  induction ss generalizing ir env with
  | nil =>
    simp only [evalIRProgBlocks.evalIRProgStmts, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact hPrev
  | cons s rest ih =>
    have hsMem : s ∈ b.stmts.toList := hSub s (List.mem_cons_self ..)
    have hRest : ∀ s' ∈ rest, s' ∈ b.stmts.toList := fun s' h' => hSub s' (List.mem_cons_of_mem _ h')
    cases s with
    | syscall dst sym args =>
      simp only [evalIRProgBlocks.evalIRProgStmts] at h
      cases hc : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env with
      | none => simp [hc] at h
      | some res =>
        rcases res with ⟨rv, mem', env1⟩
        simp only [hc] at h
        have hNe : stmtWriteVReg? (.syscall dst sym args) ≠ some r := by
          rcases ((safeConst_parts hSafe).2.2 b hb).2 _ hsMem with h1 | h1
          · exact h1
          · cases h1
        have hEq : (retState ir dst rv mem').vregs r = ir.vregs r := retState_keeps (dst := dst) hNe
        exact ih hRest _ _ h (by simpa [retState] using hEq ▸ hPrev)
    | call dst name args =>
      simp only [evalIRProgBlocks.evalIRProgStmts, hH, List.find?_nil] at h
      cases h
    | callTagWord dst tag word args =>
      simp only [evalIRProgBlocks.evalIRProgStmts, hH, List.find?_nil] at h
      cases h
    | _ =>
      simp only [evalIRProgBlocks.evalIRProgStmts] at h
      cases he : evalIRStmt _ ir with
      | none => rw [he] at h; cases h
      | some ir1 =>
        rw [he] at h
        exact ih hRest _ _ h (safeConst_evalIRStmt hSafe hb hsMem he hPrev)

private theorem lookup_mem : ∀ {l : Facts} {r : VReg} {fa : Fact}, l.lookup r = some fa → (r, fa) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: tl, r, fa, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i heq
      have hrk : r = k := beq_iff_eq.mp heq
      subst hrk; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

private theorem lookup_initFacts_ok {f : Func} {q : VReg} {ptr : UInt64} {ir : IRState}
    (hQ : ir.vregs q = ptr)
    (hC : ∀ r v, isSafeConst f q r v = true → (ir.vregs r).toNat ≤ v.toNat) :
    FactsOk ptr (initFacts f q) ir := by
  intro r fa hr
  unfold initFacts at hr
  simp only [List.lookup_cons] at hr
  split at hr
  · rename_i heq
    have hrq : r = q := beq_iff_eq.mp heq
    subst hrq
    cases hr
    exact ⟨Nat.zero_le _, by simp [hQ]⟩
  · have hMem : (r, fa) ∈ constFacts f q := lookup_mem hr
    obtain ⟨v, rfl, hSafe⟩ := mem_constFacts hMem
    exact ⟨(safeConst_parts hSafe).2.1, hC r v hSafe⟩

private theorem irReach_inv {p : Program} {x : Input} {q : VReg}
    (hq : p.entry.params.toList = [q]) (hH : p.helpers.toList = [])
    (hB : ∀ b ∈ p.entry.blocks.toList, q ∉ b.params.toList ∧
      checkStmts q (initFacts p.entry q) b.stmts.toList = true)
    {f : Func} {loc : Location} {ir : IRState} {env : Host}
    (hr : IRReach p x f loc ir env) :
    f = p.entry ∧ ir.vregs q = x.ptr ∧
      (∀ r v, isSafeConst p.entry q r v = true → (ir.vregs r).toNat ≤ v.toNat) ∧
      match loc with
      | .block _ => True
      | .stmts ss => ∃ b ∈ p.entry.blocks.toList, ∃ pre, b.stmts.toList = pre ++ ss ∧
          FactsOk x.ptr (pre.foldl stepFacts (initFacts p.entry q)) ir := by
  induction hr with
  | entry =>
    refine ⟨rfl, ?_, ?_, trivial⟩
    · simp only [initFuncIRState, hq, List.zip_cons_cons, List.zip_nil_left, bindParallelVals,
        IRState.setVReg, beq_self_eq_true, ↓reduceIte]
    · intro r v hSafe
      have hNe : r ≠ q := (safeConst_parts hSafe).1
      simp only [initFuncIRState, hq, List.zip_cons_cons, List.zip_nil_left, bindParallelVals,
        IRState.setVReg, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero]
      exact Nat.zero_le _
  | body _ hFind ih =>
    obtain ⟨rfl, hP, hC, _⟩ := ih
    have hb := List.mem_of_find?_eq_some hFind
    exact ⟨rfl, hP, hC, _, hb, [], rfl, lookup_initFacts_ok hP hC⟩
  | @plain _ s _ _ _ _ _ hEval ih =>
    obtain ⟨rfl, hP, hC, b, hb, pre, hEq, hOk⟩ := ih
    have hsMem : s ∈ b.stmts.toList := by rw [hEq]; simp
    have hW := checkStmts_writes _ _ (hB b hb).2 s hsMem
    refine ⟨rfl, (evalIRStmt_keeps hEval hW).trans hP,
      fun r v hSafe => safeConst_evalIRStmt hSafe hb hsMem hEval (hC r v hSafe),
      b, hb, pre ++ [s], by simp [hEq], ?_⟩
    rw [List.foldl_append]
    exact factsOk_evalIRStmt hOk hEval
  | @syscall _ dst sym args _ _ _ _ _ _ _ _ ih =>
    obtain ⟨rfl, hP, hC, b, hb, pre, hEq, hOk⟩ := ih
    have hsMem : Stmt.syscall dst sym args ∈ b.stmts.toList := by rw [hEq]; simp
    have hW := checkStmts_writes _ _ (hB b hb).2 (.syscall dst sym args) hsMem
    refine ⟨rfl, (retState_keeps hW).trans hP, fun r v hSafe => ?_,
      b, hb, pre ++ [.syscall dst sym args], by simp [hEq], ?_⟩
    · have hNe : stmtWriteVReg? (.syscall dst sym args) ≠ some r := by
        rcases ((safeConst_parts hSafe).2.2 b hb).2 _ hsMem with h | h
        · exact h
        · cases h
      rw [retState_keeps (dst := dst) hNe]; exact hC r v hSafe
    · rw [List.foldl_append]
      exact factsOk_retState hOk
  | callee _ hFind _ _ => rw [hH] at hFind; cases hFind
  | resume _ hFind _ _ _ => rw [hH] at hFind; cases hFind
  | calleeTagWord _ hFind _ _ => rw [hH] at hFind; cases hFind
  | resumeTagWord _ hFind _ _ _ => rw [hH] at hFind; cases hFind
  | jump _ hFind hStmts _ hTb _ ih =>
    obtain ⟨rfl, hP, hC, _⟩ := ih
    have hb := List.mem_of_find?_eq_some hFind
    have hKeep := progStmts_keeps hH _ (checkStmts_writes _ _ (hB _ hb).2) _ _ _ _ hStmts
    have hTbMem := List.mem_of_find?_eq_some hTb
    refine ⟨rfl, (bindBlockParams_keeps (hB _ hTbMem).1).trans (hKeep.trans hP), fun r v hSafe => ?_, trivial⟩
    rw [bindBlockParams_keeps ((safeConst_parts hSafe).2.2 _ hTbMem).1]
    exact safeConst_progStmts hH hSafe hb _ (fun _ hs => hs) _ _ _ _ hStmts (hC r v hSafe)

private theorem lookup_inp {ptr : UInt64} {m : Facts} {ir : IRState} {r : VReg}
    (hOk : FactsOk ptr m ir) (h : isInp (m.lookup r) = true) :
    ∃ k ≤ maxOff, ir.vregs r = ptr + UInt64.ofNat k := by
  cases hL : m.lookup r with
  | none => simp [hL, isInp] at h
  | some f =>
    cases f with
    | inp k => exact ⟨k, (hOk r (.inp k) hL).1, (hOk r (.inp k) hL).2⟩
    | num _ => simp [hL, isInp] at h
    | numLe _ => simp [hL, isInp] at h

private theorem lookup_num {ptr : UInt64} {m : Facts} {ir : IRState} {r : VReg}
    (hOk : FactsOk ptr m ir) (h : isNum (m.lookup r) = true) :
    ∃ n ≤ maxOff, ir.vregs r = UInt64.ofNat n := by
  cases hL : m.lookup r with
  | none => simp [hL, isNum] at h
  | some f =>
    cases f with
    | num n => exact ⟨n, (hOk r (.num n) hL).1, (hOk r (.num n) hL).2⟩
    | numLe n =>
      have ⟨hle, hle2⟩ := hOk r (.numLe n) hL
      exact ⟨(ir.vregs r).toNat, Nat.le_trans hle2 hle, UInt64.ofNat_toNat.symm⟩
    | inp _ => simp [hL, isNum] at h

private theorem inp_toNat {k : Nat} (hk : k ≤ maxOff) :
    (ACC_MEM_LO + UInt64.ofNat k).toNat = ACC_MEM_LO.toNat + k := by
  have hM : maxOff = 2 ^ 20 := rfl
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := by decide
  exact add_toNat (by omega)

private theorem num_toNat {n : Nat} (hn : n ≤ maxOff) :
    (UInt64.ofNat n).toNat = n := by
  have hM : maxOff = 2 ^ 20 := rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- `HostSyscallExtraWitness` from `checkMemArgs`, for inputs serialized at `ACC_MEM_LO`. -/
theorem hostSyscallExtraWitness_of_check {p : Program} {ec : FuncCert} {hs : List FuncCert}
    {priv : Ptr → Prop} {x : Input} (hC : checkMemArgs p = true)
    (hPtr : x.ptr = ACC_MEM_LO) (hPriv : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) :
    HostSyscallExtraWitness p ec hs priv x := by
  obtain ⟨q, hq, hH, hRo, hB⟩ := check_parts hC
  have hNo : ∀ sym, sym ≠ "sol_log_64_" → sym ≠ "sol_log_compute_units_" →
      sym ≠ "sol_memcpy_" → sym ≠ "sol_memset_" → sym ≠ "sol_memcmp_" →
      programUsesSyscall p sym = true → False := by
    intro sym h1 h2 h3 h4 h5 hUse
    simp only [programUsesSyscall, hH, List.any_cons, List.any_nil, Bool.or_false,
      List.any_eq_true] at hUse
    obtain ⟨b, hb, s, hs, hSym⟩ := hUse
    obtain ⟨pre, suf, hSplit⟩ := List.append_of_mem hs
    have hBlk := checkStmts_append pre _ _ (hSplit ▸ (hB b hb).2)
    cases s with
    | syscall _ sName args =>
      simp only [checkStmts, Bool.and_eq_true] at hBlk
      have hEq : sName = sym := beq_iff_eq.mp hSym
      subst hEq
      have hCall := hBlk.1.1
      unfold checkMemCall at hCall
      split at hCall
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl
      · exact h4 rfl
      · exact h5 rfl
      · cases hCall
    | _ => cases hSym
  have hM : maxOff = 2 ^ 20 := rfl
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := by decide
  have visOf : ∀ (D : Ptr → Prop), (∀ a, D a → priv a) →
      ∀ (a : Ptr) (n : Nat), ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + n ≤ 2 ^ 64 →
      BytesVisible D a n := fun D hD a n hLo hHi =>
    bytesVisible_of_bounds hHi (fun i hi hDa => by
      have := hPriv _ (hD _ hDa)
      rw [addr_add_toNat_bound hHi hi] at this
      omega)
  refine
    { sha256Rodata := fun h => (hNo _ (by decide) (by decide) (by decide) (by decide) (by decide) h).elim
      sha256Host := fun h => (hNo _ (by decide) (by decide) (by decide) (by decide) (by decide) h).elim
      setReturnDataHost := fun h => (hNo _ (by decide) (by decide) (by decide) (by decide) (by decide) h).elim
      cpiRodata := fun h => (hNo _ (by decide) (by decide) (by decide) (by decide) (by decide) h).elim
      cpiHost := fun h => (hNo _ (by decide) (by decide) (by decide) (by decide) (by decide) h).elim
      memcpyRodata := fun _ _ _ _ _ _ _ _ _ _ _ _ _ k hk => by omega
      memcpyHost := ?_
      memsetRodata := fun _ _ _ _ _ _ _ _ _ _ _ _ _ k hk => by omega
      memsetHost := ?_
      memcmpRodata := fun _ _ _ _ _ _ _ _ _ _ _ _ _ k hk => by omega
      memcmpHost := ?_ }
  · -- sol_memcpy_
    intro _ f fc d saved dst args ss D ir env hr hAct hD _ _ _
    obtain ⟨_, _, _, b, hb, pre, hEq, hOk⟩ := irReach_inv hq hH hB (reach_to_irReach hr.toReach)
    have hBlk := checkStmts_append pre _ _ (hEq ▸ (hB b hb).2)
    simp only [checkStmts, checkMemCall, Bool.and_eq_true] at hBlk
    have hCall := hBlk.1.1
    cases hA0 : args[0]? with
    | none => simp [hA0] at hCall
    | some r0 =>
      cases hA1 : args[1]? with
      | none => simp [hA0, hA1] at hCall
      | some r1 =>
        cases hA2 : args[2]? with
        | none => simp [hA0, hA1, hA2] at hCall
        | some r2 =>
          simp only [hA0, hA1, hA2, Bool.and_eq_true] at hCall
          obtain ⟨k0, hk0, hv0⟩ := lookup_inp hOk hCall.1.1
          obtain ⟨k1, hk1, hv1⟩ := lookup_inp hOk hCall.1.2
          obtain ⟨n, hn, hv2⟩ := lookup_num hOk hCall.2
          have hLt0 : 0 < args.size := (Array.getElem?_eq_some_iff.mp hA0).1
          have hLt1 : 1 < args.size := (Array.getElem?_eq_some_iff.mp hA1).1
          have hLt2 : 2 < args.size := (Array.getElem?_eq_some_iff.mp hA2).1
          have hR0 : args[0] = r0 := (Array.getElem?_eq_some_iff.mp hA0).2
          have hR1 : args[1] = r1 := (Array.getElem?_eq_some_iff.mp hA1).2
          have hR2 : args[2] = r2 := (Array.getElem?_eq_some_iff.mp hA2).2
          have he0 : (evalCallArgs ir args).1 = ACC_MEM_LO + UInt64.ofNat k0 := by
            simp [evalCallArgs, hLt0, hR0, hv0, hPtr]
          have he1 : (evalCallArgs ir args).2.1 = ACC_MEM_LO + UInt64.ofNat k1 := by
            simp [evalCallArgs, hLt1, hR1, hv1, hPtr]
          have he2 : (evalCallArgs ir args).2.2.1 = UInt64.ofNat n := by
            simp [evalCallArgs, hLt2, hR2, hv2]
          have ht0 := inp_toNat hk0
          have ht1 := inp_toNat hk1
          have ht2 := num_toNat hn
          intro _ _
          refine ⟨?_, ?_, ?_⟩
          · rw [he1, he2, ht2]
            exact visOf D hD _ n (by omega) (by omega)
          · rw [he0, he2, ht0, ht2]; omega
          · intro a ⟨hLo, _⟩ hProt
            rw [he0, ht0] at hLo
            have := hPriv _ (hD _ (hAct a hProt))
            omega
  · -- sol_memset_
    intro _ f fc d saved dst args ss D ir env hr hAct hD _ _ _
    obtain ⟨_, _, _, b, hb, pre, hEq, hOk⟩ := irReach_inv hq hH hB (reach_to_irReach hr.toReach)
    have hBlk := checkStmts_append pre _ _ (hEq ▸ (hB b hb).2)
    simp only [checkStmts, checkMemCall, Bool.and_eq_true] at hBlk
    have hCall := hBlk.1.1
    cases hA0 : args[0]? with
    | none => simp [hA0] at hCall
    | some r0 =>
      cases hA2 : args[2]? with
      | none => simp [hA0, hA2] at hCall
      | some r2 =>
        simp only [hA0, hA2, Bool.and_eq_true] at hCall
        obtain ⟨k0, hk0, hv0⟩ := lookup_inp hOk hCall.1
        obtain ⟨n, hn, hv2⟩ := lookup_num hOk hCall.2
        have hLt0 : 0 < args.size := (Array.getElem?_eq_some_iff.mp hA0).1
        have hLt2 : 2 < args.size := (Array.getElem?_eq_some_iff.mp hA2).1
        have hR0 : args[0] = r0 := (Array.getElem?_eq_some_iff.mp hA0).2
        have hR2 : args[2] = r2 := (Array.getElem?_eq_some_iff.mp hA2).2
        have he0 : (evalCallArgs ir args).1 = ACC_MEM_LO + UInt64.ofNat k0 := by
          simp [evalCallArgs, hLt0, hR0, hv0, hPtr]
        have he2 : (evalCallArgs ir args).2.2.1 = UInt64.ofNat n := by          simp [evalCallArgs, hLt2, hR2, hv2]
        have ht0 := inp_toNat hk0
        have ht2 := num_toNat hn
        intro addr hProt ⟨j, hj, hEqA⟩
        rw [he2, ht2] at hj
        rw [he0] at hEqA
        have hjNat : (j.toUInt64).toNat = j := by
          rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hAddr : addr.toNat = ACC_MEM_LO.toNat + k0 + j := by
          rw [hEqA, UInt64.toNat_add, ht0, hjNat, Nat.mod_eq_of_lt (by omega)]
        have := hPriv _ (hD _ (hAct addr hProt))
        omega
  · -- sol_memcmp_
    intro _ f fc d saved dst args ss D ir env hr hAct hD _ _ _
    obtain ⟨_, _, _, b, hb, pre, hEq, hOk⟩ := irReach_inv hq hH hB (reach_to_irReach hr.toReach)
    have hBlk := checkStmts_append pre _ _ (hEq ▸ (hB b hb).2)
    simp only [checkStmts, checkMemCall, Bool.and_eq_true] at hBlk
    have hCall := hBlk.1.1
    cases hA0 : args[0]? with
    | none => simp [hA0] at hCall
    | some r0 =>
      cases hA1 : args[1]? with
      | none => simp [hA0, hA1] at hCall
      | some r1 =>
        cases hA2 : args[2]? with
        | none => simp [hA0, hA1, hA2] at hCall
        | some r2 =>
          cases hA3 : args[3]? with
          | none => simp [hA0, hA1, hA2, hA3] at hCall
          | some r3 =>
            simp only [hA0, hA1, hA2, hA3, Bool.and_eq_true] at hCall
            obtain ⟨k0, hk0, hv0⟩ := lookup_inp hOk hCall.1.1.1
            obtain ⟨k1, hk1, hv1⟩ := lookup_inp hOk hCall.1.1.2
            obtain ⟨n, hn, hv2⟩ := lookup_num hOk hCall.1.2
            obtain ⟨k3, hk3, hv3⟩ := lookup_inp hOk hCall.2
            have hLt0 : 0 < args.size := (Array.getElem?_eq_some_iff.mp hA0).1
            have hLt1 : 1 < args.size := (Array.getElem?_eq_some_iff.mp hA1).1
            have hLt2 : 2 < args.size := (Array.getElem?_eq_some_iff.mp hA2).1
            have hLt3 : 3 < args.size := (Array.getElem?_eq_some_iff.mp hA3).1
            have hR0 : args[0] = r0 := (Array.getElem?_eq_some_iff.mp hA0).2
            have hR1 : args[1] = r1 := (Array.getElem?_eq_some_iff.mp hA1).2
            have hR2 : args[2] = r2 := (Array.getElem?_eq_some_iff.mp hA2).2
            have hR3 : args[3] = r3 := (Array.getElem?_eq_some_iff.mp hA3).2
            have he0 : (evalCallArgs ir args).1 = ACC_MEM_LO + UInt64.ofNat k0 := by
              simp [evalCallArgs, hLt0, hR0, hv0, hPtr]
            have he1 : (evalCallArgs ir args).2.1 = ACC_MEM_LO + UInt64.ofNat k1 := by
              simp [evalCallArgs, hLt1, hR1, hv1, hPtr]
            have he2 : (evalCallArgs ir args).2.2.1 = UInt64.ofNat n := by
              simp [evalCallArgs, hLt2, hR2, hv2]
            have he3 : (evalCallArgs ir args).2.2.2.1 = ACC_MEM_LO + UInt64.ofNat k3 := by
              simp [evalCallArgs, hLt3, hR3, hv3, hPtr]
            have ht0 := inp_toNat hk0
            have ht1 := inp_toNat hk1
            have ht2 := num_toNat hn
            have ht3 := inp_toNat hk3
            intro _
            refine ⟨?_, ?_, ?_⟩
            · rw [he0, he2, ht2]
              exact visOf D hD _ n (by omega) (by omega)
            · rw [he1, he2, ht2]
              exact visOf D hD _ n (by omega) (by omega)
            · intro a ⟨hLo, _⟩ hProt
              rw [he3, ht3] at hLo
              have := hPriv _ (hD _ (hAct a hProt))
              omega

private def probe (stmts : Array Stmt) : Program :=
  { entry :=
      { name := "probe", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 0,
        nextVReg := 10, blocks := #[{ id := 0, stmts := stmts, term := .ret 9 }] }
    helpers := #[], rodata := ByteArray.empty }

example : checkMemArgs (probe #[
    .binImm .add64 1 0 96, .binImm .add64 2 0 128, .constImm 3 16,
    .syscall none "sol_memcpy_" #[1, 2, 3]]) = true := by decide +kernel
example : checkMemArgs (probe #[
    .binImm .add64 1 0 96, .constImm 2 7, .constImm 3 16,
    .syscall none "sol_memset_" #[1, 2, 3]]) = true := by decide +kernel
example : checkMemArgs (probe #[
    .binImm .add64 1 0 96, .binImm .add64 2 0 128, .constImm 3 16, .binImm .add64 4 0 160,
    .syscall none "sol_memcmp_" #[1, 2, 3, 4]]) = true := by decide +kernel
/-- A memcpy with a non-constant length is refused. -/
example : checkMemArgs (probe #[
    .binImm .add64 1 0 96, .binImm .add64 2 0 128, .load .b8 3 0 0,
    .syscall none "sol_memcpy_" #[1, 2, 3]]) = false := by decide +kernel
/-- A memcpy from an untracked pointer is refused. -/
example : checkMemArgs (probe #[
    .binImm .add64 1 0 96, .load .b8 2 0 0, .constImm 3 16,
    .syscall none "sol_memcpy_" #[1, 2, 3]]) = false := by decide +kernel
/-- A memset to an untracked pointer is refused. -/
example : checkMemArgs (probe #[
    .load .b8 1 0 0, .constImm 2 0, .constImm 3 16,
    .syscall none "sol_memset_" #[1, 2, 3]]) = false := by decide +kernel
/-- A memcmp with an untracked result pointer is refused. -/
example : checkMemArgs (probe #[
    .binImm .add64 1 0 96, .binImm .add64 2 0 128, .constImm 3 16, .load .b8 4 0 0,
    .syscall none "sol_memcmp_" #[1, 2, 3, 4]]) = false := by decide +kernel

end LeanSVM.Compiler.MemWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.MemWitness."
