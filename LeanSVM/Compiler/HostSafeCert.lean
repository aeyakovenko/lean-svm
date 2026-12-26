/-
  LeanSVM.Compiler.HostSafeCert (`lean-svm#127` R3):
  Kernel-verified static syscall safety checker discharging BOTH `SyscallPreservesRodata` and
  `HostSafePriv` under per-frame `frameSpillPrivate` strictly within
  `[propext, Classical.choice, Quot.sound]`.
  Tiers: `checkHostSafePure` (0-syscall / log-only), `checkHostSafeStatic` (+ in-frame
  clock/rent), and `checkHostSafe` (+ `sol_sha256`, `sol_set_return_data`, `sol_invoke_signed_c`).
-/
import LeanSVM.Compiler.HostSafePrimitives
import LeanSVM.Compiler.LowerNarrowMask

set_option autoImplicit false

namespace LeanSVM.Compiler.HostSafeCert

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility ExecutionContract RuntimeFrameSafety SpillReachability
open RuntimeHostSafety RuntimeHostHandlers LowerSyscallFraming HostSafePrimitives

/-! ## 2. Static Syscall Checkers & Block-Local Stack-Address Tracking -/
def pureNoMemSyscalls : List String := ["sol_log_64_", "sol_log_compute_units_"]
def staticHostSyscalls : List String :=
  ["sol_log_64_", "sol_log_compute_units_", "sol_get_clock_sysvar", "sol_get_rent_sysvar"]
def supportedHostSyscalls : List String :=
  ["sol_log_64_", "sol_log_compute_units_", "sol_get_clock_sysvar", "sol_get_rent_sysvar",
   "sol_sha256", "sol_set_return_data", "sol_invoke_signed_c"]
def programUsesSyscall (p : Program) (sym : String) : Bool :=
  (p.entry :: p.helpers.toList).any fun f =>
    f.blocks.toList.any fun b =>
      b.stmts.toList.any fun s => match s with | .syscall _ sName _ => sName == sym | _ => false
theorem programUsesSyscall_of_reach {p : Program} {x : Input} {f dst sym args ss ir env}
    (hr : IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env) :
    programUsesSyscall p sym = true := by
  obtain ⟨hfMem, b, hbMem, hSub⟩ := hr.loc_in_prog
  simp only [programUsesSyscall, List.any_eq_true]
  exact ⟨f, hfMem, b, hbMem, .syscall dst sym args, hSub _ (List.mem_cons_self ..), beq_self_eq_true sym⟩
def stmtWriteVReg? : Stmt → Option VReg
  | .constImm d _ | .constRodata d _ | .mov d _ | .binOp _ d _ _ | .binImm _ d _ _
  | .neg64 d _ | .cmp _ d _ _ | .load _ d _ _ | .loadStack _ d _ | .stackAddr d _
  | .rodataLoad _ d _ _ _ | .alloc d _ => some d
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. => none
  | .syscall dst _ _ | .call dst _ _ => dst
  | .callTagWord .. => none -- writes two registers; callers handle it on its own
def killVReg (m : List (VReg × Int16)) (d : VReg) : List (VReg × Int16) := m.filter (fun kv => kv.1 != d)
def stepStackAddrs (m : List (VReg × Int16)) (s : Stmt) : List (VReg × Int16) :=
  match s with
  | .stackAddr d off => (d, off) :: killVReg m d
  | .callTagWord t w _ _ => killVReg (killVReg m t) w
  | .mov d src => match m.lookup src with | some off => (d, off) :: killVReg m d | none => killVReg m d
  | _ => match stmtWriteVReg? s with | some d => killVReg m d | none => m
def foldStackAddrs (ss : List Stmt) (m : List (VReg × Int16)) : List (VReg × Int16) := ss.foldl stepStackAddrs m
def inLocalAllocSlot (f : Func) (off : Int16) (n : Nat) : Bool :=
  decide (-(f.stackAllocBytes : Int) ≤ off.toInt ∧ off.toInt + (n : Int) ≤ 0)
def checkStmtsClockRent (f : Func) : List (VReg × Int16) → List Stmt → Bool
  | _, [] => true
  | m, s :: rest =>
    let ok := match s with
      | .syscall _ sym args =>
        match sysvarSlotBytes? sym with
        | some n => match args[0]? with
          | some r => match m.lookup r with | some off => inLocalAllocSlot f off n | none => false
          | none => false
        | none => true
      | _ => true
    ok && checkStmtsClockRent f (stepStackAddrs m s) rest
def checkClockRentInFrame (p : Program) : Bool :=
  (p.entry :: p.helpers.toList).all fun f => f.blocks.toList.all fun b => checkStmtsClockRent f [] b.stmts.toList
def checkCertAllocMatch (p : Program) (ec : FuncCert) (hs : List FuncCert) : Bool :=
  (ec.func.stackAllocBytes == p.entry.stackAllocBytes) &&
  p.helpers.toList.all fun hf =>
    hs.all fun hc => (hc.func.name != hf.name) || (hc.func.stackAllocBytes == hf.stackAllocBytes)
def checkHostSafePure (p : Program) : Bool := hasOnlySyscallsIn pureNoMemSyscalls p
def checkHostSafeStatic (p : Program) : Bool :=
  hasOnlySyscallsIn staticHostSyscalls p && checkClockRentInFrame p
/-- A program with `alloc` and the same host calls. Where the clock and the rent are written, the spill check has
checked (`sysvarPtrOk`), so there is no test of the pointers here. -/
def checkHostSafeAlloc (p : Program) : Bool :=
  p.allocates && hasOnlySyscallsIn staticHostSyscalls p
def checkHostSafe (p : Program) : Bool :=
  hasOnlySyscallsIn supportedHostSyscalls p && checkClockRentInFrame p
/-! ## 3. Soundness of Stack-Address Tracking & Frame Bounds -/
private def StackAddrsOk (m : List (VReg × Int16)) (ir : IRState) : Prop :=
  ∀ r off, m.lookup r = some off → ir.vregs r = ir.stackPtr + Proofs.signExt16 off
private theorem lookup_killVReg (m : List (VReg × Int16)) (d r : VReg) :
    (killVReg m d).lookup r = if r == d then none else m.lookup r := by
  induction m with
  | nil => cases (r == d)
           all_goals rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [killVReg, List.filter_cons]
    by_cases hkd : k = d
    · subst hkd
      simp only [bne_self_eq_false, List.lookup_cons]
      by_cases hrd : r = k
      · subst hrd
        simp only [beq_self_eq_true, ↓reduceIte] at ih ⊢
        exact ih
      · simp only [beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact ih
    · simp only [bne_iff_ne.mpr hkd, List.lookup_cons]
      by_cases hrd : r = d
      · subst hrd
        simp only [beq_self_eq_true, ↓reduceIte] at ih ⊢
        simp only [List.lookup_cons, beq_false_of_ne (Ne.symm hkd)]
        exact ih
      · simp only [beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        by_cases hrk : r = k
        · subst hrk
          simp only [List.lookup_cons, beq_self_eq_true]
        · simp only [List.lookup_cons, beq_false_of_ne hrk]
          exact ih
private theorem stackAddrsOk_setVReg_kill {m : List (VReg × Int16)} {ir : IRState} {d : VReg} {v : UInt64}
    (hok : StackAddrsOk m ir) : StackAddrsOk (killVReg m d) (ir.setVReg d v) := by
  intro r off hlk
  rw [lookup_killVReg] at hlk
  by_cases hrd : r = d
  · simp [hrd] at hlk
  · simp only [beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte] at hlk
    simp only [IRState.setVReg, beq_false_of_ne hrd]
    exact hok r off hlk
private theorem stackAddrsOk_retState {m : List (VReg × Int16)} {ir : IRState}
    {dst : Option VReg} {rv : UInt64} {mem' : Memory} (hok : StackAddrsOk m ir) :
    StackAddrsOk (match dst with | some d => killVReg m d | none => m) (retState ir dst rv mem') := by
  cases dst with
  | none => exact fun r off hlk => hok r off hlk
  | some d =>
    intro r off hlk
    rw [lookup_killVReg] at hlk
    by_cases hrd : r = d
    · simp [hrd] at hlk
    · simp only [beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte] at hlk
      simp only [retState, IRState.setVReg, IRState.setMem, beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte]
      exact hok r off hlk
private theorem stackAddrsOk_evalIRStmt {m : List (VReg × Int16)} {s : Stmt} {ir ir' : IRState}
    (hok : StackAddrsOk m ir) (he : evalIRStmt s ir = some ir') :
    StackAddrsOk (stepStackAddrs m s) ir' := by
  cases s with
  | stackAddr d off =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    intro r off' hlk
    simp only [stepStackAddrs, List.lookup_cons] at hlk
    by_cases hrd : r = d
    · subst hrd
      simp only [beq_self_eq_true, Option.some.injEq] at hlk
      subst hlk
      simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte]
    · simp only [beq_false_of_ne hrd] at hlk
      exact stackAddrsOk_setVReg_kill hok r off' hlk
  | mov d src =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    simp only [stepStackAddrs]
    cases hSrc : m.lookup src with
    | none => exact stackAddrsOk_setVReg_kill hok
    | some off =>
      intro r off' hlk
      simp only [List.lookup_cons] at hlk
      by_cases hrd : r = d
      · subst hrd
        simp only [beq_self_eq_true, Option.some.injEq] at hlk
        subst hlk
        simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte]
        exact hok src off hSrc
      · simp only [beq_false_of_ne hrd] at hlk
        exact stackAddrsOk_setVReg_kill hok r off' hlk
  | alloc d size =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact stackAddrsOk_setVReg_kill (ir := ir.setMem (storeBytes ir.mem stackCell .b8
      (evalBinImm .add64 (loadBytes ir.mem stackCell .b8) size))) (fun r off hlk => hok r off hlk)
  | constImm _ _ | constRodata _ _ | neg64 _ _ | cmp _ _ _ _ | load _ _ _ _
  | loadStack _ _ _ | rodataLoad _ _ _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact stackAddrsOk_setVReg_kill hok
  | binOp _ _ _ _ | binImm _ _ _ _ =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    · split at he
      · cases he
      · simp only [Option.some.injEq] at he
        subst he
        exact stackAddrsOk_setVReg_kill hok
  | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact fun r off hlk => hok r off hlk
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
    simp only [evalIRStmt] at he
    cases he
private theorem checkStmtsClockRent_append {f : Func} :
    ∀ (pre suf : List Stmt) (m : List (VReg × Int16)),
      checkStmtsClockRent f m (pre ++ suf) = true →
      checkStmtsClockRent f (foldStackAddrs pre m) suf = true
  | [], _, _, h => h
  | s :: pre, suf, m, h => by
    simp only [List.cons_append, checkStmtsClockRent, Bool.and_eq_true] at h
    exact checkStmtsClockRent_append pre suf (stepStackAddrs m s) h.2
theorem irReach_stackAddrs {p : Program} {x : Input} {f : Func} {loc : Location} {ir : IRState}
    {env : Host} (hr : IRReach p x f loc ir env) :
    match loc with
    | .block _ => True
    | .stmts ss => ∃ b ∈ f.blocks.toList, ∃ pre, b.stmts.toList = pre ++ ss ∧
        StackAddrsOk (foldStackAddrs pre []) ir := by
  induction hr with
  | entry => trivial
  | callee _ _ _ _ => trivial
  | jump _ _ _ _ _ _ _ => trivial
  | body _ hFind _ => exact ⟨_, List.mem_of_find?_eq_some hFind, [], rfl, fun _ _ h => nomatch h⟩
  | @plain _ s _ _ _ _ _ hEval ih =>
    obtain ⟨b, hb, pre, hEq, hOk⟩ := ih
    refine ⟨b, hb, pre ++ [s], by simp only [List.append_assoc, List.singleton_append, hEq], ?_⟩
    rw [show foldStackAddrs (pre ++ [s]) [] = stepStackAddrs (foldStackAddrs pre []) s from List.foldl_append ..]
    exact stackAddrsOk_evalIRStmt hOk hEval
  | @syscall _ dst sym args _ _ _ _ _ _ _ _ ih =>
    obtain ⟨b, hb, pre, hEq, hOk⟩ := ih
    refine ⟨b, hb, pre ++ [.syscall dst sym args], by simp only [List.append_assoc, List.singleton_append, hEq], ?_⟩
    rw [show foldStackAddrs (pre ++ [.syscall dst sym args]) [] =
      stepStackAddrs (foldStackAddrs pre []) (.syscall dst sym args) from List.foldl_append ..]
    exact stackAddrsOk_retState hOk
  | @resume _ dst name args _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨b, hb, pre, hEq, hOk⟩ := ih
    refine ⟨b, hb, pre ++ [.call dst name args], by simp only [List.append_assoc, List.singleton_append, hEq], ?_⟩
    rw [show foldStackAddrs (pre ++ [.call dst name args]) [] =
      stepStackAddrs (foldStackAddrs pre []) (.call dst name args) from List.foldl_append ..]
    exact stackAddrsOk_retState hOk
  | calleeTagWord _ _ _ _ => trivial
  | @resumeTagWord _ t w name args _ _ _ _ _ a b mem' _ _ _ _ _ ih =>
    obtain ⟨b0, hb, pre, hEq, hOk⟩ := ih
    refine ⟨b0, hb, pre ++ [.callTagWord t w name args],
      by simp only [List.append_assoc, List.singleton_append, hEq], ?_⟩
    rw [show foldStackAddrs (pre ++ [.callTagWord t w name args]) [] =
      stepStackAddrs (foldStackAddrs pre []) (.callTagWord t w name args) from List.foldl_append ..]
    exact stackAddrsOk_retState (dst := some w) (rv := b) (mem' := mem')
      (stackAddrsOk_retState (dst := some t) (rv := a) (mem' := mem') hOk)
theorem stackSlot_ptr_bounds {sp : Ptr} {allocBytes maxFrameBytes n : Nat} {off : Int16}
    (hAllocLe : allocBytes ≤ maxFrameBytes) (hMaxF : maxFrameBytes ≤ 4096)
    (hSpLo : STACK_MEM_LO.toNat + maxFrameBytes ≤ sp.toNat)
    (hOffLo : -(allocBytes : Int) ≤ off.toInt) (hOffHi : off.toInt + (n : Int) ≤ 0) :
    let ptr := sp + Proofs.signExt16 off
    STACK_MEM_LO.toNat ≤ ptr.toNat ∧ sp.toNat - allocBytes ≤ ptr.toNat ∧
    ptr.toNat + n ≤ sp.toNat := by
  intro ptr
  have hSpLt : sp.toNat < 2 ^ 64 := sp.toNat_lt
  have hSE := signExt16_neg_toNat_hs off (by omega) (by omega)
  by_cases hz : off.toInt = 0
  · simp only [hz, ↓reduceIte] at hSE
    have hPtr : ptr.toNat = sp.toNat := by
      dsimp only [ptr]
      rw [UInt64.toNat_add, hSE, Nat.add_zero, Nat.mod_eq_of_lt hSpLt]
    omega
  · simp only [hz, ↓reduceIte] at hSE
    let d := (-off.toInt).toNat
    have hPtr : ptr.toNat = sp.toNat - d := by
      dsimp only [ptr]
      rw [UInt64.toNat_add, hSE]
      have hEq : sp.toNat + (2 ^ 64 - d) = (sp.toNat - d) + 2 ^ 64 := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
theorem reach_allocBytes_eq {p : Program} {ec : FuncCert} {hs : List FuncCert}
    {x : Input} {f : Func} {fc : FuncCert} {d : Nat} {saved : List (UInt64 × Nat × Nat)}
    {loc : Location} {ir : IRState} {env : Host}
    (hMatch : checkCertAllocMatch p ec hs = true) (hr : Reach p ec hs x f fc d saved loc ir env) :
    fc.func.stackAllocBytes = f.stackAllocBytes := by
  simp only [checkCertAllocMatch, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at hMatch
  induction hr with
  | entry => exact hMatch.1
  | callee _ hFind _ hHcMem hName _ =>
    rcases hMatch.2 _ (List.mem_of_find?_eq_some hFind) _ hHcMem with hNe | hEq
    · exact absurd hName hNe
    · exact hEq
  | calleeTagWord _ hFind _ hHcMem hName _ =>
    rcases hMatch.2 _ (List.mem_of_find?_eq_some hFind) _ hHcMem with hNe | hEq
    · exact absurd hName hNe
    · exact hEq
  | body _ _ ih | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih
  | resumeTagWord _ _ _ _ ih | jump _ _ _ _ _ _ ih => exact ih
private theorem retState_sp_hs (ir : IRState) (dst : Option VReg) (rv : UInt64) (m : Memory) :
    (retState ir dst rv m).stackPtr = ir.stackPtr := by
  cases dst
  all_goals rfl
private theorem bindParallelVals_sp_hs : ∀ (l : List (VReg × UInt64)) (s : IRState),
    (bindParallelVals s l).stackPtr = s.stackPtr
  | [], _ => rfl
  | _ :: rest, _ => bindParallelVals_sp_hs rest _
private theorem bindBlockParams_sp_hs (ps args : Array VReg) (st : IRState) :
    (LowerProofs.bindBlockParams ps args st).stackPtr = st.stackPtr :=
  bindParallelVals_sp_hs _ st
theorem irReach_stackPtr_ge {fcert : FrameLayoutCert} {p : Program} {x : Input}
    {f : Func} {loc : Location} {ir : IRState} {env : Host}
    (hLay : checkFrameLayout fcert p = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hr : IRReach p x f loc ir env) :
    f.stackAllocBytes ≤ fcert.maxFrameBytes ∧ STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ ir.stackPtr.toNat := by
  obtain ⟨_, hMaxF, hEntry, hHelpers⟩ := checkFrameLayout_parts hLay
  have hEntryRank : fcert.entryRank ≤ fcert.maxDepth := by
    unfold checkFuncLayout at hEntry
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hEntry
    exact hEntry.1.1
  have hInv : (∃ d r, d + r ≤ fcert.maxDepth ∧ checkFuncLayout fcert r f = true ∧
      ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d) ∧
      match loc with
      | .block _ => True
      | .stmts ss => ∀ s ∈ ss, ∃ b ∈ f.blocks.toList, s ∈ b.stmts.toList := by
    induction hr with
    | entry => exact ⟨⟨0, fcert.entryRank, by omega, hEntry, by simp [initFuncIRState]⟩, trivial⟩
    | body _ hb ih => exact ⟨ih.1, fun _ hs => ⟨_, List.mem_of_find?_eq_some hb, hs⟩⟩
    | plain _ hEv ih =>
      obtain ⟨⟨d, r, hDR, hFL, hSp⟩, hLoc⟩ := ih
      exact ⟨⟨d, r, hDR, hFL, (LowerNarrowMask.evalIRStmt_stackPtr_eq _ _ _ hEv).trans hSp⟩,
        fun s hs => hLoc s (List.mem_cons_of_mem _ hs)⟩
    | syscall _ _ ih =>
      obtain ⟨⟨d, r, hDR, hFL, hSp⟩, hLoc⟩ := ih
      exact ⟨⟨d, r, hDR, hFL, (retState_sp_hs ..).trans hSp⟩,
        fun s hs => hLoc s (List.mem_cons_of_mem _ hs)⟩
    | resume _ _ _ _ ih =>
      obtain ⟨⟨d, r, hDR, hFL, hSp⟩, hLoc⟩ := ih
      exact ⟨⟨d, r, hDR, hFL, (retState_sp_hs ..).trans hSp⟩,
        fun s hs => hLoc s (List.mem_cons_of_mem _ hs)⟩
    | resumeTagWord _ _ _ _ ih =>
      obtain ⟨⟨d, r, hDR, hFL, hSp⟩, hLoc⟩ := ih
      exact ⟨⟨d, r, hDR, hFL, hSp⟩, fun s hs => hLoc s (List.mem_cons_of_mem _ hs)⟩
    | jump _ _ hStmts _ _ _ ih =>
      obtain ⟨⟨d, r, hDR, hFL, hSp⟩, _⟩ := ih
      exact ⟨⟨d, r, hDR, hFL, ((bindBlockParams_sp_hs ..).trans
        (evalIRProgStmts_sp _ _ _ _ _ _ _ _ hStmts)).trans hSp⟩, trivial⟩
    | @callee _ _ name _ _ _ _ hf _ hFind _ ih =>
      obtain ⟨⟨d, r, hDR, hFL, hSp⟩, hLoc⟩ := ih
      obtain ⟨b, hbMem, hsMem⟩ := hLoc _ (List.mem_cons_self ..)
      have hHfMem := List.mem_of_find?_eq_some hFind
      have hNameEq : hf.labelPrefix = name := by
        simp only [findHelper?, List.find?_eq_some_iff_append] at hFind
        exact beq_iff_eq.mp hFind.1
      obtain ⟨r', hLk, hFL'⟩ := hHelpers hf hHfMem
      have hStmts : checkStmtsCalls fcert.helperRanks r b.stmts.toList = true := by
        unfold checkFuncLayout at hFL
        simp only [Bool.and_eq_true, List.all_eq_true] at hFL
        exact hFL.2 b hbMem
      have hLt : r' < r := by
        have hCall := List.all_eq_true.mp hStmts _ hsMem
        simp only [← hNameEq, hLk, decide_eq_true_eq] at hCall
        exact hCall
      refine ⟨⟨d + 1, r', by omega, hFL', ?_⟩, trivial⟩
      rw [initFuncIRState, bindParallelVals_sp_hs, hSp, UInt64.ofNat_add,
        show UInt64.ofNat 1 = 1 from rfl, UInt64.mul_add, UInt64.mul_one, UInt64.add_assoc]
    | @calleeTagWord _ _ _ name _ _ _ _ hf _ hFind _ ih =>
      obtain ⟨⟨d, r, hDR, hFL, hSp⟩, hLoc⟩ := ih
      obtain ⟨b, hbMem, hsMem⟩ := hLoc _ (List.mem_cons_self ..)
      have hHfMem := List.mem_of_find?_eq_some hFind
      have hNameEq : hf.labelPrefix = name := by
        simp only [findHelper?, List.find?_eq_some_iff_append] at hFind
        exact beq_iff_eq.mp hFind.1
      obtain ⟨r', hLk, hFL'⟩ := hHelpers hf hHfMem
      have hStmts : checkStmtsCalls fcert.helperRanks r b.stmts.toList = true := by
        unfold checkFuncLayout at hFL
        simp only [Bool.and_eq_true, List.all_eq_true] at hFL
        exact hFL.2 b hbMem
      have hLt : r' < r := by
        have hCall := List.all_eq_true.mp hStmts _ hsMem
        simp only [← hNameEq, hLk, decide_eq_true_eq] at hCall
        exact hCall
      refine ⟨⟨d + 1, r', by omega, hFL', ?_⟩, trivial⟩
      rw [initFuncIRState, bindParallelVals_sp_hs, hSp, UInt64.ofNat_add,
        show UInt64.ofNat 1 = 1 from rfl, UInt64.mul_add, UInt64.mul_one, UInt64.add_assoc]
  obtain ⟨⟨d, _, hDR, hFL, hSp⟩, _⟩ := hInv
  have hAllocLe : f.stackAllocBytes ≤ fcert.maxFrameBytes := by
    unfold checkFuncLayout at hFL
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hFL
    exact hFL.1.2
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := by
    rw [hSp, UInt64.toNat_add, UInt64.toNat_mul, show (4096 : UInt64).toNat = 4096 from rfl,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hAllocLe, by omega⟩
private theorem clockRent_arg_in_frame {fcert : FrameLayoutCert} {p : Program} {x : Input}
    {f : Func} {dst sym args ss ir env} (n : Nat)
    (hCR : checkClockRentInFrame p = true) (hLay : checkFrameLayout fcert p = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hSym : sysvarSlotBytes? sym = some n)
    (hr : IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env) :
    let ptr := (evalCallArgs ir args).1
    STACK_MEM_LO.toNat ≤ ptr.toNat ∧ ir.stackPtr.toNat - f.stackAllocBytes ≤ ptr.toNat ∧
    ptr.toNat + n ≤ ir.stackPtr.toNat := by
  obtain ⟨b, hbMem, pre, hEq, hSAOk⟩ := irReach_stackAddrs hr
  have hfMem := hr.loc_in_prog.1
  simp only [checkClockRentInFrame, List.all_eq_true] at hCR
  have hBlk := checkStmtsClockRent_append pre _ [] (hEq ▸ hCR f hfMem b hbMem)
  simp only [checkStmtsClockRent, hSym, Bool.and_eq_true] at hBlk
  cases hA0 : args[0]? with
  | none => simp [hA0] at hBlk
  | some r0 =>
    simp only [hA0] at hBlk
    cases hOff : (foldStackAddrs pre []).lookup r0 with
    | none => simp [hOff] at hBlk
    | some off =>
      simp only [hOff, inLocalAllocSlot, decide_eq_true_eq] at hBlk
      obtain ⟨hAllocLe, hSpGe⟩ := irReach_stackPtr_ge hLay hSpLo hSpHi hr
      have hPtrB := stackSlot_ptr_bounds hAllocLe (checkFrameLayout_parts hLay).2.1 hSpGe hBlk.1.1 hBlk.1.2
      have hLt0 : 0 < args.size := (Array.getElem?_eq_some_iff.mp hA0).1
      have hR0 : args[0] = r0 := (Array.getElem?_eq_some_iff.mp hA0).2
      have hArg1 : (evalCallArgs ir args).1 = ir.stackPtr + Proofs.signExt16 off := by
        simp only [evalCallArgs, hLt0, ↓reduceDIte, hR0]
        exact hSAOk r0 off hOff
      simpa only [hArg1] using hPtrB
/-! ## 4. Account-Memory Disjointness & Unified `checkHostSafe` Discharge -/
theorem not_frameSpillPrivate_of_accMem {p : Program} {fcert : FrameLayoutCert}
    {ec : FuncCert} {hs : List FuncCert} {initStackSp a : Ptr}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ initStackSp.toNat)
    (hSpHi : initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hAcc : ACC_MEM_LO.toNat ≤ a.toNat) :
    ¬ frameSpillPrivate p fcert ec hs initStackSp a := by
  intro hPriv
  have hMaxF : fcert.maxFrameBytes ≤ 4096 := (checkFrameLayout_parts hLay).2.1
  have hSub := frameSpillPrivate_subset_backendPrivate hMaxF hCert hSpLo hSpHi hPriv
  have hLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi := hSub.2
  omega
theorem accountMem_visible_and_separated {p : Program} {fcert : FrameLayoutCert}
    {ec : FuncCert} {hs : List FuncCert} {initStackSp ptr : Ptr} {n : Nat} {D prot : Ptr → Prop}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ initStackSp.toNat)
    (hSpHi : initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hD : ∀ a, D a → frameSpillPrivate p fcert ec hs initStackSp a) (hProt : ∀ a, prot a → D a)
    (hAcc : ACC_MEM_LO.toNat ≤ ptr.toNat) (hNW : ptr.toNat + n ≤ 2 ^ 64) :
    BytesVisible D ptr n ∧ BufferSeparated ptr n prot := by
  have hNotD : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → ¬ D a :=
    fun a ha hda => not_frameSpillPrivate_of_accMem hLay hCert hSpLo hSpHi ha (hD a hda)
  have go : ∀ (k : Nat) (q : Ptr), ACC_MEM_LO.toNat ≤ q.toNat → q.toNat + k ≤ 2 ^ 64 →
      BytesVisible D q k := by
    intro k
    induction k with
    | zero => intro _ _ _
              trivial
    | succ k ih =>
      intro q hqLo hqHi
      refine ⟨hNotD q hqLo, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        have hq1 : (q + 1).toNat = q.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        exact ih (q + 1) (by omega) (by omega)
  exact ⟨go n ptr hAcc hNW, fun a ⟨hALo, _⟩ hPa => hNotD a (by omega) (hProt a hPa)⟩
abbrev SyscallRodataAt (p : Program) (x : Input) (sym : String) : Prop :=
  programUsesSyscall p sym = true →
  ∀ f dst args ss ir env rv mem' env',
    IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env →
    solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
    RodataMirror ir.mem x.rodataBase p.rodata → RodataMirror mem' x.rodataBase p.rodata
abbrev SyscallHostAt (p : Program) (ec : FuncCert) (hs : List FuncCert) (priv : Ptr → Prop)
    (x : Input) (sym : String) : Prop :=
  programUsesSyscall p sym = true →
  ∀ f fc d saved dst args ss D ir env,
    ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env →
    (∀ a, ActiveAndSaved fc ir.stackPtr saved a → D a) → (∀ a, D a → priv a) →
    ∀ machMem, MemAgreeOutside D ir.mem machMem →
      HostRespectsPrivate priv env.cpiHandler env.cpiReturnDataHandler →
      SyscallArgsSafe D (ActiveAndSaved fc ir.stackPtr saved) priv
        sym (evalCallArgs ir args) env ir.mem machMem
/-- Dynamic side-condition bundle ONLY for `sol_sha256`, `sol_set_return_data`, and
    `sol_invoke_signed_c`, gated by `programUsesSyscall`. -/
structure HostSyscallExtraWitness (p : Program) (ec : FuncCert) (hs : List FuncCert)
    (priv : Ptr → Prop) (x : Input) : Prop where
  sha256Rodata : SyscallRodataAt p x "sol_sha256"
  sha256Host : SyscallHostAt p ec hs priv x "sol_sha256"
  setReturnDataHost : SyscallHostAt p ec hs priv x "sol_set_return_data"
  cpiRodata : SyscallRodataAt p x "sol_invoke_signed_c"
  cpiHost : SyscallHostAt p ec hs priv x "sol_invoke_signed_c"
theorem HostSyscallExtraWitness.ofStatic {p : Program} {ec : FuncCert} {hs : List FuncCert}
    {priv : Ptr → Prop} {x : Input}
    (hNoSha : programUsesSyscall p "sol_sha256" = false)
    (hNoRet : programUsesSyscall p "sol_set_return_data" = false)
    (hNoCpi : programUsesSyscall p "sol_invoke_signed_c" = false) :
    HostSyscallExtraWitness p ec hs priv x :=
  { sha256Rodata := fun h => absurd h (by simp [hNoSha])
    sha256Host := fun h => absurd h (by simp [hNoSha])
    setReturnDataHost := fun h => absurd h (by simp [hNoRet])
    cpiRodata := fun h => absurd h (by simp [hNoCpi])
    cpiHost := fun h => absurd h (by simp [hNoCpi]) }
theorem syscallPreservesRodata_of_checkHostSafePure {p : Program} {x : Input}
    (hPure : checkHostSafePure p = true) : SyscallPreservesRodata p x := by
  intro f dst sym args ss ir env rv mem' env' hr hCall hMir
  have hMem := syscall_sym_mem_of_hasOnlySyscallsIn hPure hr
  simp only [pureNoMemSyscalls, List.mem_cons, List.not_mem_nil, or_false] at hMem
  exact rodataMirror_pureSyscall (hMem.elim Or.inl (fun h => Or.inr (Or.inl h))) hCall hMir
theorem hostSafe_of_checkHostSafePure {p : Program} {ec : FuncCert} {hs : List FuncCert}
    {priv : Ptr → Prop} {x : Input} (hPure : checkHostSafePure p = true) :
    HostSafePriv p ec hs priv x :=
  hostSafePriv_of_pureLogSyscalls hPure
/-- **MAIN THEOREM 1 (`syscallPreservesRodata_of_checkHostSafe`)**: discharges
    `SyscallPreservesRodata p x` from `checkHostSafe p = true` + `HostSyscallExtraWitness`. -/
theorem syscallPreservesRodata_of_checkHostSafe {fcert : FrameLayoutCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {priv : Ptr → Prop} {x : Input}
    (hSafe : checkHostSafe p = true) (hLay : checkFrameLayout fcert p = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hExtra : HostSyscallExtraWitness p ec hs priv x) : SyscallPreservesRodata p x := by
  simp only [checkHostSafe, Bool.and_eq_true] at hSafe
  intro f dst sym args ss ir env rv mem' env' hr hCall hMir
  have hMem := syscall_sym_mem_of_hasOnlySyscallsIn hSafe.1 hr
  simp only [supportedHostSyscalls, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rodataMirror_pureSyscall (Or.inl rfl) hCall hMir
  · exact rodataMirror_pureSyscall (Or.inr (Or.inl rfl)) hCall hMir
  · exact rodataMirror_clock_above_stack hCall hRoBound
      (Or.inr (clockRent_arg_in_frame 40 hSafe.2 hLay hSpLo hSpHi rfl hr).1) hMir
  · exact rodataMirror_rent_above_stack hCall hRoBound
      (Or.inr (clockRent_arg_in_frame 24 hSafe.2 hLay hSpLo hSpHi rfl hr).1) hMir
  · exact hExtra.sha256Rodata (programUsesSyscall_of_reach hr) f dst args ss ir env rv mem' env' hr hCall hMir
  · exact rodataMirror_pureSyscall (Or.inr (Or.inr (Or.inr rfl))) hCall hMir
  · exact hExtra.cpiRodata (programUsesSyscall_of_reach hr) f dst args ss ir env rv mem' env' hr hCall hMir
/-- **MAIN THEOREM 2 (`hostSafe_of_checkHostSafe`)**: discharges `HostSafePriv p ec hs priv x`
    from `checkHostSafe p = true` + `HostSyscallExtraWitness`. -/
theorem hostSafe_of_checkHostSafe {fcert : FrameLayoutCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {priv : Ptr → Prop} {x : Input}
    (hSafe : checkHostSafe p = true) (hLay : checkFrameLayout fcert p = true)
    (hCert : checkCertFrames fcert ec hs = true) (hMatch : checkCertAllocMatch p ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hExtra : HostSyscallExtraWitness p ec hs priv x) : HostSafePriv p ec hs priv x := by
  simp only [checkHostSafe, Bool.and_eq_true] at hSafe
  intro f fc d saved dst sym args ss D ir env hr hAct hD machMem hAgree hHostPriv
  have hReach := hr.toReach
  have hIR := reach_to_irReach hReach
  have hMem := syscall_sym_mem_of_hasOnlySyscallsIn hSafe.1 hIR
  simp only [supportedHostSyscalls, List.mem_cons, List.not_mem_nil, or_false] at hMem
  have hAllocEq := reach_allocBytes_eq hMatch hReach
  have hBaseLe : f.stackAllocBytes ≤ fcBase fc := by
    unfold fcBase alignedBaseStack
    rw [hAllocEq]
    omega
  have hBaseMax : fcBase fc ≤ 4096 := by
    have hMaxF := (checkFrameLayout_parts hLay).2.1
    have hFLe := (irReach_stackPtr_ge hLay hSpLo hSpHi hIR).1
    unfold fcBase alignedBaseStack
    rw [hAllocEq]
    omega
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · have hB := clockRent_arg_in_frame 40 hSafe.2 hLay hSpLo hSpHi rfl hIR
    exact syscallArgsSafe_clock_of_frameSlot hLay hCert hSpLo hSpHi hReach hBaseMax
      (Nat.le_trans (Nat.sub_le_sub_left hBaseLe _) hB.2.1) hB.2.2
  · have hB := clockRent_arg_in_frame 24 hSafe.2 hLay hSpLo hSpHi rfl hIR
    exact syscallArgsSafe_rent_of_frameSlot hLay hCert hSpLo hSpHi hReach hBaseMax
      (Nat.le_trans (Nat.sub_le_sub_left hBaseLe _) hB.2.1) hB.2.2
  · exact hExtra.sha256Host (programUsesSyscall_of_reach hIR) f fc d saved dst args ss D ir env
      hr hAct hD machMem hAgree hHostPriv
  · exact hExtra.setReturnDataHost (programUsesSyscall_of_reach hIR) f fc d saved dst args ss D ir env
      hr hAct hD machMem hAgree hHostPriv
  · exact hExtra.cpiHost (programUsesSyscall_of_reach hIR) f fc d saved dst args ss D ir env
      hr hAct hD machMem hAgree hHostPriv
private theorem static_sub_supported {p : Program}
    (hStat : hasOnlySyscallsIn staticHostSyscalls p = true) :
    hasOnlySyscallsIn supportedHostSyscalls p = true ∧
    ∀ sym, sym ∉ staticHostSyscalls → programUsesSyscall p sym = false := by
  refine ⟨?_, ?_⟩
  · simp only [hasOnlySyscallsIn, List.all_eq_true] at hStat ⊢
    intro f hf b hb s hs'
    have hS := hStat f hf b hb s hs'
    cases s with
    | syscall _ sym _ =>
      have hMem := List.contains_iff_mem.mp hS
      simp only [staticHostSyscalls, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · dsimp only
        decide
      · dsimp only
        decide
      · dsimp only
        decide
      · dsimp only
        decide
    | _ => rfl
  · intro sym hNot
    cases hU : programUsesSyscall p sym with
    | false => rfl
    | true =>
      simp only [programUsesSyscall, List.any_eq_true] at hU
      obtain ⟨f, hf, b, hb, s, hs', hEq⟩ := hU
      cases s with
      | syscall _ sName _ =>
        have hS := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hStat f hf) b hb) _ hs'
        exact absurd (beq_iff_eq.mp hEq ▸ List.contains_iff_mem.mp hS) hNot
      | _ => cases hEq
/-- Tier 2 `SyscallPreservesRodata`: discharges `checkHostSafeStatic` (pure/logging + frame-local
    `sol_get_clock_sysvar` / `sol_get_rent_sysvar`) from statically checkable frame-layout,
    stack-bound, and `.rodata`-bound premises (no dynamic syscall pointer witnesses required). -/
theorem syscallPreservesRodata_of_checkHostSafeStatic {fcert : FrameLayoutCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {priv : Ptr → Prop} {x : Input}
    (hStat : checkHostSafeStatic p = true) (hLay : checkFrameLayout fcert p = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat) :
    SyscallPreservesRodata p x := by
  simp only [checkHostSafeStatic, Bool.and_eq_true] at hStat
  obtain ⟨hSub, hNo⟩ := static_sub_supported hStat.1
  exact syscallPreservesRodata_of_checkHostSafe (ec := ec) (hs := hs) (priv := priv)
    (by simp [checkHostSafe, hSub, hStat.2]) hLay hSpLo hSpHi hRoBound
    (HostSyscallExtraWitness.ofStatic
      (hNo "sol_sha256" (by decide)) (hNo "sol_set_return_data" (by decide))
      (hNo "sol_invoke_signed_c" (by decide)))
/-- Tier 2 `HostSafePriv`: discharges `checkHostSafeStatic` (pure/logging + frame-local
    `sol_get_clock_sysvar` / `sol_get_rent_sysvar`) from statically checkable frame-layout,
    cert-frame/alloc-match, and stack-bound premises (no dynamic syscall pointer witnesses). -/
theorem hostSafe_of_checkHostSafeStatic {fcert : FrameLayoutCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {priv : Ptr → Prop} {x : Input}
    (hStat : checkHostSafeStatic p = true) (hLay : checkFrameLayout fcert p = true)
    (hCert : checkCertFrames fcert ec hs = true) (hMatch : checkCertAllocMatch p ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat) :
    HostSafePriv p ec hs priv x := by
  simp only [checkHostSafeStatic, Bool.and_eq_true] at hStat
  obtain ⟨hSub, hNo⟩ := static_sub_supported hStat.1
  exact hostSafe_of_checkHostSafe
    (by simp [checkHostSafe, hSub, hStat.2]) hLay hCert hMatch hSpLo hSpHi
    (HostSyscallExtraWitness.ofStatic
      (hNo "sol_sha256" (by decide)) (hNo "sol_set_return_data" (by decide))
      (hNo "sol_invoke_signed_c" (by decide)))
theorem syscallRodataOk_of_checkHostSafeAlloc {fcert : FrameLayoutCert} {scert : SpillProgCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {initStackSp : Int} {x : Input}
    (hAlloc : checkHostSafeAlloc p = true)
    (hProg : checkSpillProgFrame fcert ec hs initStackSp scert p = true) : SyscallRodataOk scert p x := by
  simp only [checkHostSafeAlloc, Bool.and_eq_true] at hAlloc
  exact Or.inr ⟨checkSpillProgFrame_allocLo hProg hAlloc.1,
    fun _ _ _ _ _ _ _ hr => syscall_sym_mem_of_hasOnlySyscallsIn hAlloc.2 hr⟩
/-- `HostSafePriv` of a program with `alloc`: the pointers are those the spill check passed. -/
theorem hostSafe_of_checkHostSafeAlloc {fcert : FrameLayoutCert} {scert : SpillProgCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {priv : Ptr → Prop} {x : Input}
    (hAlloc : checkHostSafeAlloc p = true)
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillTransfer.SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo
      scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0) :
    HostSafePriv p ec hs priv x := by
  simp only [checkHostSafeAlloc, Bool.and_eq_true] at hAlloc
  intro f fc d saved dst sym args ss D ir env hr _ _ machMem _ _
  have allowed := syscall_sym_mem_of_hasOnlySyscallsIn hAlloc.2 (reach_to_irReach hr.toReach)
  have some := checkSpillProgFrame_allocLo hProg hAlloc.1
  have apart : ∀ n, sysvarSlotBytes? sym = .some n →
      (evalCallArgs ir args).1.toNat + n ≤ 2 ^ 64 ∧
      BufferSeparated (evalCallArgs ir args).1 n (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved) := by
    intro n len
    obtain ⟨_, below, away⟩ := reach_syscall_writes_apart walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit
      hZero some hr len
    have cell : stackCell.toNat = 8590196728 := by decide
    refine ⟨by omega, fun a inside => ?_⟩
    have at_ : (evalCallArgs ir args).1 + UInt64.ofNat (a.toNat - (evalCallArgs ir args).1.toNat) = a := by
      have := a.toNat_lt
      have lo := inside.1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt
        (show a.toNat - (evalCallArgs ir args).1.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have := away (a.toNat - (evalCallArgs ir args).1.toNat) (by have := inside.1; have := inside.2; omega)
    rwa [at_] at this
  simp only [staticHostSyscalls, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact fun _ _ _ => apart 40 rfl
  · exact fun _ _ _ => apart 24 rfl
end LeanSVM.Compiler.HostSafeCert
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert."
