/-
  LeanSVM.Compiler.ReturnDataWitness (`lean-svm#173`): discharges `HostSyscallExtraWitness` for
  programs whose only dynamic-pointer syscall is `sol_set_return_data` on a pointer at a constant
  offset from the input.

  `checkReturnDataArgs` is a decidable scan of a helper-free program. The entry parameter is never
  redefined, so it holds the input pointer in every reachable state. Inside each block the scan
  tracks registers holding `input + k` through `mov` and `add64` with a small immediate.
-/
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Compiler.LowerReachBoundary

set_option autoImplicit false

namespace LeanSVM.Compiler.ReturnDataWitness

open LeanSVM SBPF Compiler Proofs CompileProofs LowerProofs ProgramRefinement
open SpillReachability CertifiedAdmissibility HostSafeCert LowerSyscallFraming RuntimeFrameSafety
open LowerObservation ExecutionContract ProgramCallRefinement ProgramMachine LowerReachEndToEnd

/-- Registers known to hold `input + k`. -/
abbrev Offs := List (VReg × Nat)

private def maxImm : Nat := 4096
private def maxOff : Nat := 2 ^ 20

def killOff (m : Offs) (d : VReg) : Offs := m.filter (fun kv => kv.1 != d)

def stepOffs (m : Offs) : Stmt → Offs
  | .mov d src =>
    match m.lookup src with
    | some k => (d, k) :: killOff m d
    | none => killOff m d
  | .binImm .add64 d src imm =>
    match m.lookup src with
    | some k =>
      if (signExt32 imm).toNat ≤ maxImm ∧ k + (signExt32 imm).toNat ≤ maxOff then
        (d, k + (signExt32 imm).toNat) :: killOff m d
      else killOff m d
    | none => killOff m d
  | s =>
    match stmtWriteVReg? s with
    | some d => killOff m d
    | none => m

/-- Every syscall is `sol_set_return_data` with a tracked pointer, nothing calls a helper, and
    nothing redefines `q`. -/
def checkStmts (q : VReg) : Offs → List Stmt → Bool
  | _, [] => true
  | m, s :: rest =>
    let ok := match s with
      | .syscall _ sym args =>
        sym == "sol_set_return_data" &&
          (match args[0]? with
          | some r => (m.lookup r).isSome
          | none => false)
      | .call .. => false
      | .callTagWord .. => false
      | _ => true
    ok && (stmtWriteVReg? s != some q) && checkStmts q (stepOffs m s) rest

def checkOffsetsBounded (m : Offs) : Bool := m.all (fun kv => decide (kv.2 ≤ maxOff))

def checkReturnDataArgs (p : Program) : Bool :=
  match p.entry.params.toList with
  | [q] =>
    p.helpers.toList.isEmpty &&
      p.entry.blocks.toList.all fun b => !b.params.toList.contains q && checkStmts q [(q, 0)] b.stmts.toList
  | _ => false

private def OffsOk (ptr : UInt64) (m : Offs) (ir : IRState) : Prop :=
  ∀ r k, m.lookup r = some k → k ≤ maxOff ∧ ir.vregs r = ptr + UInt64.ofNat k

private theorem lookup_killOff (m : Offs) (d r : VReg) :
    (killOff m d).lookup r = if r == d then none else m.lookup r := by
  induction m with
  | nil => cases (r == d)
           all_goals rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [killOff, List.filter_cons] at ih ⊢
    by_cases hkd : k = d
    · subst hkd
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
      by_cases hrd : r = k
      · subst hrd
        simp only [beq_self_eq_true, ↓reduceIte] at ih ⊢
        exact ih
      · simp only [beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact ih
    · simp only [bne_iff_ne.mpr hkd, ↓reduceIte, List.lookup_cons]
      by_cases hrd : r = d
      · subst hrd
        simp only [beq_self_eq_true, ↓reduceIte] at ih ⊢
        simp only [beq_false_of_ne (Ne.symm hkd)]
        exact ih
      · simp only [beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        by_cases hrk : r = k
        · subst hrk
          simp only [beq_self_eq_true]
        · simp only [beq_false_of_ne hrk]
          exact ih

private theorem offsOk_kill {ptr : UInt64} {m : Offs} {ir : IRState} {d : VReg} {v : UInt64}
    (hok : OffsOk ptr m ir) : OffsOk ptr (killOff m d) (ir.setVReg d v) := by
  intro r k hlk
  rw [lookup_killOff] at hlk
  by_cases hrd : r = d
  · simp [hrd] at hlk
  · simp only [beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte] at hlk
    refine ⟨(hok r k hlk).1, ?_⟩
    simp only [IRState.setVReg, beq_false_of_ne hrd]
    exact (hok r k hlk).2

private theorem offsOk_cons {ptr : UInt64} {m : Offs} {ir : IRState} {d : VReg} {v : UInt64}
    {k : Nat} (hok : OffsOk ptr m ir) (hk : k ≤ maxOff) (hv : v = ptr + UInt64.ofNat k) :
    OffsOk ptr ((d, k) :: killOff m d) (ir.setVReg d v) := by
  intro r j hlk
  simp only [List.lookup_cons] at hlk
  by_cases hrd : r = d
  · subst hrd
    simp only [beq_self_eq_true, Option.some.injEq] at hlk
    subst hlk
    exact ⟨hk, by simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, hv]⟩
  · simp only [beq_false_of_ne hrd] at hlk
    exact offsOk_kill hok r j hlk

private theorem offsOk_evalIRStmt {ptr : UInt64} {m : Offs} {s : Stmt} {ir ir' : IRState}
    (hok : OffsOk ptr m ir) (he : evalIRStmt s ir = some ir') : OffsOk ptr (stepOffs m s) ir' := by
  cases s with
  | mov d src =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    simp only [stepOffs]
    cases hSrc : m.lookup src with
    | none => exact offsOk_kill hok
    | some k => exact offsOk_cons hok (hok src k hSrc).1 (hok src k hSrc).2
  | binImm op d src imm =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    split at he
    · cases he
    simp only [Option.some.injEq] at he
    subst he
    cases op with
    | add64 =>
      simp only [stepOffs]
      cases hSrc : m.lookup src with
      | none => exact offsOk_kill hok
      | some k =>
        dsimp only
        split
        next hB =>
          refine offsOk_cons hok hB.2 ?_
          have hImm : evalBinImm .add64 (ir.vregs src) imm = ir.vregs src + signExt32 imm := rfl
          rw [hImm, (hok src k hSrc).2, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
        next => exact offsOk_kill hok
    | _ => exact offsOk_kill hok
  | constImm _ _ | constRodata _ _ | neg64 _ _ | cmp _ _ _ _ | load _ _ _ _
  | loadStack _ _ _ | rodataLoad _ _ _ _ _ | stackAddr _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact offsOk_kill hok
  | alloc d size =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact offsOk_kill (ir := ir.setMem (storeBytes ir.mem stackCell .b8
      (evalBinImm .add64 (loadBytes ir.mem stackCell .b8) size))) (fun r k hlk => hok r k hlk)
  | binOp _ _ _ _ =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    split at he
    · cases he
    simp only [Option.some.injEq] at he
    subst he
    exact offsOk_kill hok
  | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact fun r k hlk => hok r k hlk
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
    simp only [evalIRStmt] at he
    cases he

private theorem evalIRStmt_keeps {s : Stmt} {ir ir' : IRState} {q : VReg}
    (he : evalIRStmt s ir = some ir') (hq : stmtWriteVReg? s ≠ some q) : ir'.vregs q = ir.vregs q := by
  have key : ∀ (d : VReg) (v : UInt64), some d ≠ some q → (ir.setVReg d v).vregs q = ir.vregs q := by
    intro d v h
    have hne : q ≠ d := fun e => h (by rw [e])
    simp only [IRState.setVReg, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  cases s with
  | constImm _ _ | constRodata _ _ | neg64 _ _ | cmp _ _ _ _ | load _ _ _ _ | mov _ _
  | loadStack _ _ _ | rodataLoad _ _ _ _ _ | stackAddr _ _ | alloc _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact key _ _ hq
  | binOp _ _ _ _ | binImm _ _ _ _ =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    split at he
    · cases he
    simp only [Option.some.injEq] at he
    subst he
    exact key _ _ hq
  | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    rfl
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
    simp only [evalIRStmt] at he
    cases he

private theorem retState_keeps {ir : IRState} {dst : Option VReg} {rv : UInt64} {mem' : Memory}
    {q : VReg} (hq : dst ≠ some q) : (retState ir dst rv mem').vregs q = ir.vregs q := by
  cases dst with
  | none => rfl
  | some d =>
    have hne : q ≠ d := fun e => hq (by rw [e])
    simp only [retState, IRState.setVReg, IRState.setMem, beq_false_of_ne hne, Bool.false_eq_true,
      ↓reduceIte]

private theorem offsOk_retState {ptr : UInt64} {m : Offs} {ir : IRState} {dst : Option VReg}
    {sym : String} {args : Array VReg} {rv : UInt64} {mem' : Memory} (hok : OffsOk ptr m ir) :
    OffsOk ptr (stepOffs m (.syscall dst sym args)) (retState ir dst rv mem') := by
  cases dst with
  | none => exact fun r k hlk => hok r k hlk
  | some d =>
    intro r k hlk
    change (killOff m d).lookup r = some k at hlk
    rw [lookup_killOff] at hlk
    by_cases hrd : r = d
    · simp [hrd] at hlk
    · simp only [beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte] at hlk
      refine ⟨(hok r k hlk).1, ?_⟩
      rw [retState_keeps (fun e => hrd (Option.some.inj e).symm)]
      exact (hok r k hlk).2

private theorem checkStmts_append {q : VReg} :
    ∀ (pre suf : List Stmt) (m : Offs), checkStmts q m (pre ++ suf) = true →
      checkStmts q (pre.foldl stepOffs m) suf = true
  | [], _, _, h => h
  | s :: pre, suf, m, h => by
    simp only [List.cons_append, checkStmts, Bool.and_eq_true] at h
    exact checkStmts_append pre suf (stepOffs m s) h.2

private theorem checkStmts_writes {q : VReg} :
    ∀ (ss : List Stmt) (m : Offs), checkStmts q m ss = true →
      ∀ s ∈ ss, stmtWriteVReg? s ≠ some q
  | [], _, _, s, hs => nomatch hs
  | t :: rest, m, h, s, hs => by
    simp only [checkStmts, Bool.and_eq_true, bne_iff_ne] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1.2
    · exact checkStmts_writes rest _ h.2 s hs

private theorem bindBlockParams_keeps {ps args : Array VReg} {ir : IRState} {q : VReg}
    (hq : q ∉ ps.toList) : (bindBlockParams ps args ir).vregs q = ir.vregs q :=
  bindParallelVals_vregs_not_mem ir _ q (fun _ _ h e => hq (e ▸ (List.of_mem_zip h).1))

private theorem progStmts_keeps {p : Program} {fuel : Nat} {q : VReg} (hH : p.helpers.toList = [])
    (ss : List Stmt) (hW : ∀ s ∈ ss, stmtWriteVReg? s ≠ some q) (ir ir' : IRState) (env env' : Host)
    (h : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', env')) :
    ir'.vregs q = ir.vregs q := by
  induction ss generalizing ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at h
    cases h
    rfl
  | cons s rest ih =>
    have hs := hW s (List.mem_cons_self ..)
    have hRest := fun t ht => hW t (List.mem_cons_of_mem _ ht)
    rw [evalIRProgStmts_cons_eq] at h
    cases s with
    | syscall dst sym args =>
      dsimp only at h
      split at h
      · cases h
      · refine (ih hRest _ _ h).trans ?_
        cases dst with
        | none => rfl
        | some d => exact retState_keeps (ir := ir) (dst := some d) hs
    | call dst name args =>
      dsimp only at h
      rw [hH] at h
      cases h
    | callTagWord t w name args =>
      dsimp only at h
      rw [hH] at h
      cases h
    | _ =>
      dsimp only at h
      cases hStmt : evalIRStmt _ ir with
      | none =>
        rw [hStmt] at h
        cases h
      | some ir1 =>
        rw [hStmt] at h
        exact (ih hRest ir1 env h).trans (evalIRStmt_keeps hStmt hs)

private theorem check_parts {p : Program} (h : checkReturnDataArgs p = true) :
    ∃ q, p.entry.params.toList = [q] ∧ p.helpers.toList = [] ∧
      ∀ b ∈ p.entry.blocks.toList, q ∉ b.params.toList ∧ checkStmts q [(q, 0)] b.stmts.toList = true := by
  unfold checkReturnDataArgs at h
  split at h
  next q hq =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact ⟨q, hq, h.1, h.2⟩
  next => cases h

private def LocOk (p : Program) (ptr : UInt64) (q : VReg) (ir : IRState) : Location → Prop
  | .block _ => True
  | .stmts ss => ∃ b ∈ p.entry.blocks.toList, ∃ pre, b.stmts.toList = pre ++ ss ∧
      OffsOk ptr (pre.foldl stepOffs [(q, 0)]) ir

private theorem irReach_inv {p : Program} {x : Input} {f : Func} {loc : Location} {ir : IRState}
    {env : Host} {q : VReg} (hq : p.entry.params.toList = [q]) (hH : p.helpers.toList = [])
    (hB : ∀ b ∈ p.entry.blocks.toList, q ∉ b.params.toList ∧ checkStmts q [(q, 0)] b.stmts.toList = true)
    (hr : IRReach p x f loc ir env) :
    f = p.entry ∧ ir.vregs q = x.ptr ∧ LocOk p x.ptr q ir loc := by
  induction hr with
  | entry =>
    refine ⟨rfl, ?_, trivial⟩
    simp only [initFuncIRState, hq, List.zip_cons_cons, List.zip_nil_left, bindParallelVals,
      IRState.setVReg, beq_self_eq_true, ↓reduceIte]
  | body _ hFind ih =>
    obtain ⟨rfl, hP, _⟩ := ih
    refine ⟨rfl, hP, _, List.mem_of_find?_eq_some hFind, [], rfl, fun r k hlk => ?_⟩
    simp only [List.foldl_nil, List.lookup_cons] at hlk
    by_cases hrq : r = q
    · subst hrq
      simp only [beq_self_eq_true, Option.some.injEq] at hlk
      subst hlk
      exact ⟨Nat.zero_le _, by rw [hP, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]⟩
    · simp [beq_false_of_ne hrq] at hlk
  | @plain _ s _ _ _ _ _ hEval ih =>
    obtain ⟨rfl, hP, b, hb, pre, hEq, hOk⟩ := ih
    have hW := checkStmts_writes _ _ (hB b hb).2 s (hEq ▸ List.mem_append_right _ (List.mem_cons_self ..))
    refine ⟨rfl, (evalIRStmt_keeps hEval hW).trans hP, b, hb, pre ++ [s], by simp [hEq], ?_⟩
    rw [List.foldl_append]
    exact offsOk_evalIRStmt hOk hEval
  | @syscall _ dst sym args _ _ _ _ _ _ _ _ ih =>
    obtain ⟨rfl, hP, b, hb, pre, hEq, hOk⟩ := ih
    have hW := checkStmts_writes _ _ (hB b hb).2 (.syscall dst sym args)
      (hEq ▸ List.mem_append_right _ (List.mem_cons_self ..))
    refine ⟨rfl, (retState_keeps hW).trans hP, b, hb, pre ++ [.syscall dst sym args], by simp [hEq], ?_⟩
    rw [List.foldl_append]
    exact offsOk_retState hOk
  | callee _ hFind _ _ =>
    rw [hH] at hFind
    cases hFind
  | resume _ hFind _ _ _ =>
    rw [hH] at hFind
    cases hFind
  | calleeTagWord _ hFind _ _ =>
    rw [hH] at hFind
    cases hFind
  | resumeTagWord _ hFind _ _ _ =>
    rw [hH] at hFind
    cases hFind
  | jump _ hFind hStmts _ hTb _ ih =>
    obtain ⟨rfl, hP, _⟩ := ih
    have hb := List.mem_of_find?_eq_some hFind
    have hKeep := progStmts_keeps hH _ (checkStmts_writes _ _ (hB _ hb).2) _ _ _ _ hStmts
    have hTbMem := List.mem_of_find?_eq_some hTb
    exact ⟨rfl, (bindBlockParams_keeps (hB _ hTbMem).1).trans (hKeep.trans hP), trivial⟩

/-- Every reachable `set_return_data` call passes a pointer `input + k` with `k ≤ 2 ^ 20`. -/
theorem returnData_arg {p : Program} {x : Input} {f : Func} {dst sym args ss ir env}
    (hC : checkReturnDataArgs p = true)
    (hr : IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env) :
    sym = "sol_set_return_data" ∧ ∃ k ≤ maxOff, (evalCallArgs ir args).1 = x.ptr + UInt64.ofNat k := by
  obtain ⟨q, hq, hH, hB⟩ := check_parts hC
  obtain ⟨_, _, b, hb, pre, hEq, hOk⟩ := irReach_inv hq hH hB hr
  have hBlk := checkStmts_append pre _ _ (hEq ▸ (hB b hb).2)
  simp only [checkStmts, Bool.and_eq_true, beq_iff_eq] at hBlk
  refine ⟨hBlk.1.1.1, ?_⟩
  have hArg := hBlk.1.1.2
  cases hA0 : args[0]? with
  | none => simp [hA0] at hArg
  | some r0 =>
    simp only [hA0, Option.isSome_iff_exists] at hArg
    obtain ⟨k, hk⟩ := hArg
    have hLt0 : 0 < args.size := (Array.getElem?_eq_some_iff.mp hA0).1
    have hR0 : args[0] = r0 := (Array.getElem?_eq_some_iff.mp hA0).2
    refine ⟨k, (hOk r0 k hk).1, ?_⟩
    simp only [evalCallArgs, hLt0, ↓reduceDIte, hR0]
    exact (hOk r0 k hk).2

/-- `HostSyscallExtraWitness` from `checkReturnDataArgs`, for inputs serialized at `ACC_MEM_LO`. -/
theorem hostSyscallExtraWitness_of_check {p : Program} {ec : FuncCert} {hs : List FuncCert}
    {priv : Ptr → Prop} {x : Input} (hC : checkReturnDataArgs p = true)
    (hPtr : x.ptr = ACC_MEM_LO) (hPriv : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) :
    HostSyscallExtraWitness p ec hs priv x := by
  have hNo : ∀ sym, sym ≠ "sol_set_return_data" → programUsesSyscall p sym = true → False := by
    intro sym hne hUse
    obtain ⟨q, _, hH, hB⟩ := check_parts hC
    simp only [programUsesSyscall, hH, List.any_cons, List.any_nil, Bool.or_false,
      List.any_eq_true] at hUse
    obtain ⟨b, hb, s, hs, hSym⟩ := hUse
    obtain ⟨pre, suf, hSplit⟩ := List.append_of_mem hs
    have hBlk := checkStmts_append pre _ _ (hSplit ▸ (hB b hb).2)
    cases s with
    | syscall _ sName _ =>
      simp only [checkStmts, Bool.and_eq_true, beq_iff_eq] at hBlk
      exact hne ((beq_iff_eq.mp hSym).symm.trans hBlk.1.1.1)
    | _ => cases hSym
  refine
    { sha256Rodata := fun h => (hNo _ (by decide) h).elim
      sha256Host := fun h => (hNo _ (by decide) h).elim
      setReturnDataHost := ?_
      cpiRodata := fun h => (hNo _ (by decide) h).elim
      cpiHost := fun h => (hNo _ (by decide) h).elim
      memcpyRodata := fun h => (hNo _ (by decide) h).elim
      memcpyHost := fun h => (hNo _ (by decide) h).elim
      memsetRodata := fun h => (hNo _ (by decide) h).elim
      memsetHost := fun h => (hNo _ (by decide) h).elim
      memcmpRodata := fun h => (hNo _ (by decide) h).elim
      memcmpHost := fun h => (hNo _ (by decide) h).elim }
  intro _ f fc d saved dst args ss D ir env hr _ hD _ _ _
  obtain ⟨_, k, hk, hArg⟩ := returnData_arg hC (reach_to_irReach hr.toReach)
  intro hLen _
  have hLen' : (evalCallArgs ir args).2.1.toNat ≤ 1024 := UInt64.le_iff_toNat_le.mp hLen
  have hk' : k ≤ 2 ^ 20 := hk
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := by decide
  have hK : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hNat : (evalCallArgs ir args).1.toNat = ACC_MEM_LO.toNat + k := by
    rw [hArg, hPtr, UInt64.toNat_add, hK, Nat.mod_eq_of_lt (by omega)]
  exact bytesVisible_of_bounds (by omega) (fun i hi hDa => by
    have hi' : (((evalCallArgs ir args).1 + UInt64.ofNat i)).toNat = ACC_MEM_LO.toNat + k + i := by
      rw [addr_add_toNat_bound (n := (evalCallArgs ir args).2.1.toNat) (by omega) hi, hNat]
    have := hPriv _ (hD _ hDa)
    omega)

private def probeFunc (stmts : Array Stmt) : Func :=
  { name := "probe"
    labelPrefix := ""
    isEntry := true
    params := #[0]
    stackAllocBytes := 0
    nextVReg := 9
    blocks := #[{ id := 0, stmts := stmts, term := .ret 7 }] }

private def probe (stmts : Array Stmt) : Program :=
  { entry := probeFunc stmts, helpers := #[], rodata := ByteArray.empty }

private def call : Stmt := .syscall none "sol_set_return_data" #[5, 6]

example : checkReturnDataArgs (probe #[.binImm .add64 5 0 96, .constImm 6 8, call]) = true := by
  decide +kernel
/-- A pointer loaded from account memory is refused. -/
example : checkReturnDataArgs (probe #[.load .b8 5 0 0, .constImm 6 8, call]) = false := by decide +kernel
/-- Redefining the input register is refused. -/
example : checkReturnDataArgs
    (probe #[.binImm .add64 5 0 96, .constImm 0 0, .constImm 6 8, call]) = false := by decide +kernel
/-- An offset overwritten before the call is refused. -/
example : checkReturnDataArgs
    (probe #[.binImm .add64 5 0 96, .constImm 5 0, .constImm 6 8, call]) = false := by decide +kernel
/-- Another syscall is refused. -/
example : checkReturnDataArgs
    (probe #[.binImm .add64 5 0 96, .syscall none "sol_sha256" #[5, 6, 5]]) = false := by decide +kernel

end LeanSVM.Compiler.ReturnDataWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReturnDataWitness."
