/-
  LeanSVM.Compiler.MemAllocWitness (`lean-svm#329`): host-safety scan for `sol_memcpy_`,
  `sol_memset_`, and `sol_memcmp_` in programs with `stackAlloc`.

  Every pointer argument (both written destinations and read sources) must lie either inside one of
  the block's `alloc` buffers (strictly between the frames and the stack cell) or inside account
  memory with enough room from the spill certificate (`SpillReachability.spillSites`).
-/
import LeanSVM.Compiler.WitnessCommon

set_option autoImplicit false

namespace LeanSVM.Compiler.MemAllocWitness

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerProofs ProgramRefinement
open SpillReachability SpillTransfer CertifiedAdmissibility HostSafeCert LowerSyscallFraming RuntimeFrameSafety
open LowerObservation ExecutionContract ProgramCallRefinement ProgramMachine LowerReachEndToEnd
open LeanSVM.Compiler.WitnessCommon LeanSVM.Compiler.RuntimeHostSafety

def memSyscalls : List String := ["sol_memcpy_", "sol_memset_", "sol_memcmp_"]

def isMemSym (sym : String) : Bool :=
  sym == "sol_memcpy_" || sym == "sol_memset_" || sym == "sol_memcmp_"

/-- A known value inside one block: `buffer[id] + k` or a small constant `n`. -/
inductive Val where
  | buf (id : Nat) (k : Nat)
  | num (n : Nat)
  deriving DecidableEq

/-- Known registers and the sizes of the `alloc` buffers created so far in this block. -/
structure Facts where
  regs : List (VReg × Val)
  bufs : List Nat

def Facts.kill (F : Facts) (d : VReg) : Facts :=
  { F with regs := killReg F.regs d }

def Facts.set (F : Facts) (d : VReg) (v : Val) : Facts :=
  { F with regs := (d, v) :: killReg F.regs d }

def stepFacts (F : Facts) : Stmt → Facts
  | .constImm d n =>
    if n.toNat ≤ maxOff then F.set d (.num n.toNat) else F.kill d
  | .mov d src =>
    match F.regs.lookup src with
    | some v => F.set d v
    | none => F.kill d
  | .binImm .add64 d src imm =>
    match F.regs.lookup src with
    | some (.buf id k) =>
      let i := (signExt32 imm).toNat
      if i ≤ maxStep ∧ k + i ≤ maxOff then F.set d (.buf id (k + i)) else F.kill d
    | some (.num n) =>
      let i := (signExt32 imm).toNat
      if i ≤ maxStep ∧ n + i ≤ maxOff then F.set d (.num (n + i)) else F.kill d
    | none => F.kill d
  | .alloc d size =>
    if 0 ≤ size.toInt ∧ size.toInt.toNat ≤ maxOff then
      let id := F.bufs.length
      { regs := (d, .buf id 0) :: killReg F.regs d, bufs := F.bufs ++ [size.toInt.toNat] }
    else F.kill d
  | .syscall dst _ _ =>
    match dst with
    | some d => F.kill d
    | none => F
  | .call dst _ _ =>
    match dst with
    | some d => F.kill d
    | none => F
  | .callTagWord t w _ _ => (F.kill t).kill w
  | s =>
    match stmtWriteVReg? s with
    | some d => F.kill d
    | none => F

def lenOf (F : Facts) (constOf : HostCall → VReg → Option Nat) (call : HostCall) (r : VReg) : Option Nat :=
  match F.regs.lookup r with
  | some (.num n) => some n
  | _ => constOf call r

def ptrOk (F : Facts) (roomOf : HostCall → VReg → Nat) (call : HostCall) (r : VReg) (n : Nat) : Bool :=
  if n == 0 then true
  else
    match F.regs.lookup r with
    | some (.buf id k) =>
      match F.bufs[id]? with
      | some sz => decide (k + n ≤ sz)
      | none => decide (n ≤ roomOf call r)
    | _ => decide (n ≤ roomOf call r)

def checkMemCall (F : Facts) (roomOf : HostCall → VReg → Nat) (constOf : HostCall → VReg → Option Nat)
    (call : HostCall) (sym : String) (args : Array VReg) : Bool :=
  match sym with
  | "sol_memcpy_" =>
    match args[0]?, args[1]?, args[2]? with
    | some r0, some r1, some r2 =>
      match lenOf F constOf call r2 with
      | some n => decide (n ≤ maxOff) && ptrOk F roomOf call r0 n && ptrOk F roomOf call r1 n
      | none => false
    | _, _, _ => false
  | "sol_memset_" =>
    match args[0]?, args[2]? with
    | some r0, some r2 =>
      match lenOf F constOf call r2 with
      | some n => decide (n ≤ maxOff) && ptrOk F roomOf call r0 n
      | none => false
    | _, _ => false
  | "sol_memcmp_" =>
    match args[0]?, args[1]?, args[2]?, args[3]? with
    | some r0, some r1, some r2, some r3 =>
      match lenOf F constOf call r2 with
      | some n =>
        decide (n ≤ maxOff) && ptrOk F roomOf call r0 n && ptrOk F roomOf call r1 n &&
          ptrOk F roomOf call r3 4
      | none => false
    | _, _, _, _ => false
  | _ => true

def checkStmts (roomOf : HostCall → VReg → Nat) (constOf : HostCall → VReg → Option Nat) :
    Facts → List Stmt → Bool
  | _, [] => true
  | F, s :: rest =>
    let ok := match s with
      | .syscall dst sym args =>
        if isMemSym sym then checkMemCall F roomOf constOf (dst, sym, args) sym args else true
      | _ => true
    ok && checkStmts roomOf constOf (stepFacts F s) rest

def checkMemAllocArgs (sites : List (HostCall × SpillEnv)) (p : Program) : Bool :=
  (p.entry :: p.helpers.toList).all fun f =>
    f.blocks.toList.all fun b => checkStmts (siteRoom sites) (siteConst sites) ⟨[], []⟩ b.stmts.toList

/-- The pointer that an `alloc` of `size` bytes returns. -/
private def allocPtr (mem : Memory) (size : Int32) : UInt64 :=
  stackCell - evalBinImm .add64 (loadBytes mem stackCell .b8) size

private theorem cell_toNat : stackCell.toNat = 0x20003FFF8 := by decide
private theorem acc_toNat : ACC_MEM_LO.toNat = 0x400000000 := by decide

/-- Every tracked buffer lies in `[floor, stackCell)` and every tracked register matches `ir`. -/
private structure Ok (floor : Nat) (bases : List UInt64) (F : Facts) (ir : IRState) : Prop where
  lenEq : bases.length = F.bufs.length
  bufsOk : ∀ (id : Nat) (base : UInt64) (sz : Nat), bases[id]? = some base → F.bufs[id]? = some sz →
    floor ≤ base.toNat ∧ base.toNat + sz ≤ stackCell.toNat ∧ sz ≤ maxOff
  regsOk : ∀ r v, F.regs.lookup r = some v →
    match v with
    | .buf id k => k ≤ maxOff ∧ ∃ base, bases[id]? = some base ∧ ir.vregs r = base + UInt64.ofNat k
    | .num n => n ≤ maxOff ∧ ir.vregs r = UInt64.ofNat n

private theorem ok_kill {floor : Nat} {bases : List UInt64} {F : Facts} {ir : IRState} {d : VReg}
    (hOk : Ok floor bases F ir) : Ok floor bases (F.kill d) ir where
  lenEq := hOk.lenEq
  bufsOk := hOk.bufsOk
  regsOk := fun r v hr => by
    obtain ⟨_, hOld⟩ := lookup_killReg hr
    exact hOk.regsOk r v hOld

private theorem ok_setVReg {floor : Nat} {bases : List UInt64} {F : Facts} {ir : IRState}
    {d : VReg} {w : UInt64} (hOk : Ok floor bases F ir) :
    Ok floor bases (F.kill d) (ir.setVReg d w) where
  lenEq := hOk.lenEq
  bufsOk := hOk.bufsOk
  regsOk := fun r v hr => by
    obtain ⟨hne, hOld⟩ := lookup_killReg hr
    have hEq : (ir.setVReg d w).vregs r = ir.vregs r := by
      simp only [IRState.setVReg, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    have h := hOk.regsOk r v hOld
    cases v with
    | buf id k =>
      obtain ⟨hk, base, hb, hv⟩ := h
      exact ⟨hk, base, hb, hEq.trans hv⟩
    | num n => exact ⟨h.1, hEq.trans h.2⟩

private theorem ok_set {floor : Nat} {bases : List UInt64} {F : Facts} {ir : IRState}
    {d : VReg} {v : Val} (hOk : Ok floor bases (F.kill d) ir)
    (hd : match v with
      | .buf id k => k ≤ maxOff ∧ ∃ base, bases[id]? = some base ∧ ir.vregs d = base + UInt64.ofNat k
      | .num n => n ≤ maxOff ∧ ir.vregs d = UInt64.ofNat n) :
    Ok floor bases (F.set d v) ir where
  lenEq := hOk.lenEq
  bufsOk := hOk.bufsOk
  regsOk := fun r v' hr => by
    simp only [Facts.set, List.lookup_cons] at hr
    by_cases hrd : r = d
    · subst hrd
      simp only [beq_self_eq_true, Option.some.injEq] at hr
      cases hr
      exact hd
    · simp only [beq_false_of_ne hrd] at hr
      exact hOk.regsOk r v' hr

private theorem ok_mem {floor : Nat} {bases : List UInt64} {F : Facts} {ir : IRState} {mem' : Memory}
    (hOk : Ok floor bases F ir) : Ok floor bases F { ir with mem := mem' } :=
  ⟨hOk.lenEq, hOk.bufsOk, hOk.regsOk⟩

private theorem ok_retState {floor : Nat} {bases : List UInt64} {F : Facts} {ir : IRState}
    {dst : Option VReg} {rv : UInt64} {mem' : Memory} (hOk : Ok floor bases F ir) :
    Ok floor bases (match dst with | some d => F.kill d | none => F) (retState ir dst rv mem') := by
  cases dst with
  | none => exact ok_mem hOk
  | some d =>
    refine ⟨hOk.lenEq, hOk.bufsOk, fun r v hr => ?_⟩
    obtain ⟨hne, hOld⟩ := lookup_killReg hr
    have hEq := retState_keeps (ir := ir) (dst := some d) (rv := rv) (mem' := mem')
      (fun e => hne (Option.some.inj e).symm)
    have h := hOk.regsOk r v hOld
    cases v with
    | buf id k =>
      obtain ⟨hk, base, hb, hv⟩ := h
      exact ⟨hk, base, hb, hEq.trans hv⟩
    | num n => exact ⟨h.1, hEq.trans h.2⟩

private theorem ok_evalIRStmt {floor : Nat} {bases : List UInt64} {F : Facts} {s : Stmt}
    {ir ir' : IRState} (hOk : Ok floor bases F ir) (hEval : evalIRStmt s ir = some ir')
    (hAlloc : ∀ d size, s = .alloc d size → 0 ≤ size.toInt →
      floor ≤ (allocPtr ir.mem size).toNat ∧ (allocPtr ir.mem size).toNat + size.toInt.toNat ≤ stackCell.toNat) :
    ∃ bases', Ok floor bases' (stepFacts F s) ir' := by
  cases s with
  | constImm d n =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp only [stepFacts]
    split
    · rename_i hle
      exact ⟨bases, ok_set (ok_setVReg hOk) ⟨hle, by simp [IRState.setVReg, UInt64.ofNat_toNat]⟩⟩
    · exact ⟨bases, ok_setVReg hOk⟩
  | mov d src =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp only [stepFacts]
    cases hL : F.regs.lookup src with
    | none => exact ⟨bases, ok_setVReg hOk⟩
    | some v =>
      have hv := hOk.regsOk src v hL
      refine ⟨bases, ok_set (ok_setVReg hOk) ?_⟩
      cases v with
      | buf id k =>
        obtain ⟨hk, base, hb, heq⟩ := hv
        exact ⟨hk, base, hb, by simp [IRState.setVReg, heq]⟩
      | num n => exact ⟨hv.1, by simp [IRState.setVReg, hv.2]⟩
  | binImm op d src imm =>
    simp only [evalIRStmt] at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · cases hEval
        cases op with
        | add64 =>
          cases hL : F.regs.lookup src with
          | none => simp only [stepFacts, hL]; exact ⟨bases, ok_setVReg hOk⟩
          | some v =>
            cases v with
            | buf id k =>
              simp only [stepFacts, hL]
              split
              · rename_i hB
                obtain ⟨_, base, hb, heq⟩ := hOk.regsOk src (.buf id k) hL
                refine ⟨bases, ok_set (ok_setVReg hOk) ⟨hB.2, base, hb, ?_⟩⟩
                simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, evalBinImm, BinOp.is32,
                  BinOp.toAluOp, evalAlu64, Bool.false_eq_true, heq]
                rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
              · exact ⟨bases, ok_setVReg hOk⟩
            | num n =>
              simp only [stepFacts, hL]
              split
              · rename_i hB
                have hf := hOk.regsOk src (.num n) hL
                refine ⟨bases, ok_set (ok_setVReg hOk) ⟨hB.2, ?_⟩⟩
                simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, evalBinImm, BinOp.is32,
                  BinOp.toAluOp, evalAlu64, Bool.false_eq_true, hf.2]
                rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
              · exact ⟨bases, ok_setVReg hOk⟩
        | _ =>
          simp only [stepFacts, stmtWriteVReg?]
          exact ⟨bases, ok_setVReg hOk⟩
  | alloc d size =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp only [stepFacts]
    split
    · rename_i hB
      have hIn := hAlloc d size rfl hB.1
      let bNew := allocPtr ir.mem size
      refine ⟨bases ++ [bNew], ?_⟩
      refine ⟨by simp [hOk.lenEq], fun id base sz hb hsz => ?_, fun r v hr => ?_⟩
      · by_cases hlt : id < bases.length
        · have hlt' : id < F.bufs.length := hOk.lenEq ▸ hlt
          rw [List.getElem?_append_left hlt] at hb
          rw [List.getElem?_append_left hlt'] at hsz
          exact hOk.bufsOk id base sz hb hsz
        · have hge : bases.length ≤ id := Nat.le_of_not_lt hlt
          have hge' : F.bufs.length ≤ id := hOk.lenEq ▸ hge
          rw [List.getElem?_append_right hge] at hb
          rw [List.getElem?_append_right hge'] at hsz
          cases hSub : id - bases.length with
          | zero =>
            simp only [hSub, List.getElem?_cons_zero, Option.some.injEq] at hb
            have hLen := hOk.lenEq
            have hSub' : id - F.bufs.length = 0 := by omega
            simp only [hSub', List.getElem?_cons_zero, Option.some.injEq] at hsz
            subst hb; subst hsz
            exact ⟨hIn.1, hIn.2, hB.2⟩
          | succ m =>
            simp only [hSub, List.getElem?_cons_succ, List.getElem?_nil] at hb
            cases hb
      · simp only [List.lookup_cons] at hr
        by_cases hrd : r = d
        · subst hrd
          simp only [beq_self_eq_true, Option.some.injEq] at hr
          cases hr
          refine ⟨Nat.zero_le _, bNew, ?_, ?_⟩
          · rw [← hOk.lenEq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            rfl
          · simp [IRState.setVReg, bNew, allocPtr]
        · simp only [beq_false_of_ne hrd] at hr
          obtain ⟨hne, hOld⟩ := lookup_killReg hr
          have hEq : ∀ m v, ((ir.setMem m).setVReg d v).vregs r = ir.vregs r := fun m v => by
            simp only [IRState.setVReg, IRState.setMem, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          have h := hOk.regsOk r v hOld
          cases v with
          | buf id k =>
            obtain ⟨hk, base, hb, hv⟩ := h
            have hlt : id < bases.length := (List.getElem?_eq_some_iff.mp hb).1
            refine ⟨hk, base, ?_, (hEq _ _).trans hv⟩
            rw [List.getElem?_append_left hlt]
            exact hb
          | num n => exact ⟨h.1, (hEq _ _).trans h.2⟩
    · exact ⟨bases, ok_setVReg (ok_mem hOk)⟩
  | constRodata d _ | neg64 d _ | cmp _ d _ _ | load _ d _ _
  | loadStack _ d _ | stackAddr d _ | rodataLoad _ d _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp only [stepFacts, stmtWriteVReg?]
    exact ⟨bases, ok_setVReg hOk⟩
  | binOp _ d _ _ =>
    simp only [stepFacts, stmtWriteVReg?]
    simp only [evalIRStmt] at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · cases hEval
        exact ⟨bases, ok_setVReg hOk⟩
  | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    simp only [stepFacts, stmtWriteVReg?]
    exact ⟨bases, ok_mem hOk⟩
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
    simp only [evalIRStmt] at hEval
    cases hEval

private theorem checkStmts_append {roomOf constOf} (pre suf : List Stmt) (F : Facts)
    (h : checkStmts roomOf constOf F (pre ++ suf) = true) :
    checkStmts roomOf constOf (pre.foldl stepFacts F) suf = true := by
  induction pre generalizing F with
  | nil => exact h
  | cons s pre ih =>
    simp only [List.cons_append, checkStmts, Bool.and_eq_true] at h
    exact ih (stepFacts F s) h.2

private theorem reach_ok {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input} {floor : Nat}
    (hAlloc : ∀ f fc d saved D dst size ss ir env,
      ReachD p ec hs x f fc d saved D (.stmts (.alloc dst size :: ss)) ir env → 0 ≤ size.toInt →
      floor ≤ (allocPtr ir.mem size).toNat ∧ (allocPtr ir.mem size).toNat + size.toInt.toNat ≤ stackCell.toNat)
    {f fc d saved D loc ir env} (hr : ReachD p ec hs x f fc d saved D loc ir env) :
    match loc with
    | .block _ => True
    | .stmts ss => ∃ b ∈ f.blocks.toList, ∃ pre bases, b.stmts.toList = pre ++ ss ∧
        Ok floor bases (pre.foldl stepFacts ⟨[], []⟩) ir := by
  induction hr with
  | entry => trivial
  | callee _ _ _ _ _ _ => trivial
  | calleeTagWord _ _ _ _ _ _ => trivial
  | jump _ _ _ _ _ _ _ => trivial
  | body _ hFind _ =>
    exact ⟨_, List.mem_of_find?_eq_some hFind, [], [], rfl,
      { lenEq := rfl, bufsOk := (fun _ _ _ h _ => nomatch h), regsOk := (fun _ _ h => nomatch h) }⟩
  | @plain _ _ _ _ _ s _ _ _ _ hReach hEval ih =>
    obtain ⟨b, hb, pre, bases, hEq, hOk⟩ := ih
    obtain ⟨bases', hOk'⟩ := ok_evalIRStmt hOk hEval fun dst size hS hNonneg => by
      subst hS
      exact hAlloc _ _ _ _ _ dst size _ _ _ hReach hNonneg
    refine ⟨b, hb, pre ++ [s], bases', by simp [hEq], ?_⟩
    rw [List.foldl_append]
    exact hOk'
  | @syscall _ _ _ _ _ dst sym args _ _ _ _ _ _ _ _ ih =>
    obtain ⟨b, hb, pre, bases, hEq, hOk⟩ := ih
    refine ⟨b, hb, pre ++ [.syscall dst sym args], bases, by simp [hEq], ?_⟩
    rw [List.foldl_append]
    exact ok_retState hOk
  | @resume _ _ _ _ _ dst name args _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨b, hb, pre, bases, hEq, hOk⟩ := ih
    refine ⟨b, hb, pre ++ [.call dst name args], bases, by simp [hEq], ?_⟩
    rw [List.foldl_append]
    exact ok_retState hOk
  | @resumeTagWord _ _ _ _ _ t w name args _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨b, hb, pre, bases, hEq, hOk⟩ := ih
    refine ⟨b, hb, pre ++ [.callTagWord t w name args], bases, by simp [hEq], ?_⟩
    rw [List.foldl_append]
    exact ok_setVReg (ok_setVReg (ok_mem hOk))

/-- A byte range `[ptr, ptr + n)` lies either in `[floor, stackCell)` or in `[ACC_MEM_LO, 2^64)`. -/
private def PtrSafe (floor : Nat) (ptr : Ptr) (n : Nat) : Prop :=
  n = 0 ∨ (floor ≤ ptr.toNat ∧ ptr.toNat + n ≤ stackCell.toNat) ∨
    (ACC_MEM_LO.toNat ≤ ptr.toNat ∧ ptr.toNat + n ≤ 2 ^ 64)

private theorem ptrOk_sound {floor : Nat} {bases : List UInt64} {F : Facts} {ir : IRState}
    {roomOf : HostCall → VReg → Nat} {call : HostCall} {r : VReg} {n : Nat}
    (hOk : Ok floor bases F ir)
    (hRoom : 0 < roomOf call r → ACC_MEM_LO.toNat ≤ (ir.vregs r).toNat ∧
      (ir.vregs r).toNat + roomOf call r ≤ 2 ^ 64)
    (hPtr : ptrOk F roomOf call r n = true) :
    PtrSafe floor (ir.vregs r) n := by
  unfold ptrOk at hPtr
  by_cases hn : n = 0
  · exact Or.inl hn
  · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte] at hPtr
    have hCell := cell_toNat
    cases hL : F.regs.lookup r with
    | none =>
      simp only [hL, decide_eq_true_eq] at hPtr
      have hR := hRoom (by omega)
      exact Or.inr (Or.inr ⟨hR.1, by omega⟩)
    | some v =>
      cases v with
      | num _ =>
        simp only [hL, decide_eq_true_eq] at hPtr
        have hR := hRoom (by omega)
        exact Or.inr (Or.inr ⟨hR.1, by omega⟩)
      | buf id k =>
        simp only [hL] at hPtr
        cases hSz : F.bufs[id]? with
        | none =>
          simp only [hSz, decide_eq_true_eq] at hPtr
          have hR := hRoom (by omega)
          exact Or.inr (Or.inr ⟨hR.1, by omega⟩)
        | some sz =>
          simp only [hSz, decide_eq_true_eq] at hPtr
          obtain ⟨hk, base, hb, hv⟩ := hOk.regsOk r (.buf id k) hL
          obtain ⟨hFlo, hTop, hSzMax⟩ := hOk.bufsOk id base sz hb hSz
          have hAdd : (base + UInt64.ofNat k).toNat = base.toNat + k := add_toNat (by omega)
          rw [hv]
          exact Or.inr (Or.inl ⟨by rw [hAdd]; omega, by rw [hAdd]; omega⟩)

private theorem ptrSafe_noWrap {floor : Nat} {ptr : Ptr} {n : Nat}
    (hSafe : PtrSafe floor ptr n) (hn : n > 0) : ptr.toNat + n ≤ 2 ^ 64 := by
  have hCell := cell_toNat
  rcases hSafe with rfl | ⟨_, hTop⟩ | ⟨_, hHi⟩
  · omega
  · omega
  · exact hHi

private theorem ptrSafe_not_priv {floor : Nat} {priv : Ptr → Prop} {ptr : Ptr} {n : Nat}
    (hFloorLe : floor ≤ stackCell.toNat)
    (hPriv : ∀ a, priv a → a.toNat < floor ∨ stackCell.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat)
    (hSafe : PtrSafe floor ptr n) :
    ∀ a : Ptr, ptr.toNat ≤ a.toNat → a.toNat < ptr.toNat + n → ¬ priv a := by
  have hCell := cell_toNat
  have hAcc := acc_toNat
  intro a hLo hHi hPa
  rcases hSafe with rfl | ⟨hB1, hB2⟩ | ⟨hA1, _⟩
  · omega
  · rcases hPriv a hPa with h1 | ⟨h2, _⟩ <;> omega
  · rcases hPriv a hPa with h1 | ⟨_, h2⟩ <;> omega

private theorem ptrSafe_bytesVisible {floor : Nat} {D priv : Ptr → Prop} {ptr : Ptr} {n : Nat}
    (hFloorLe : floor ≤ stackCell.toNat)
    (hD : ∀ a, D a → priv a)
    (hPriv : ∀ a, priv a → a.toNat < floor ∨ stackCell.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat)
    (hSafe : PtrSafe floor ptr n) : BytesVisible D ptr n := by
  by_cases hn : n = 0
  · subst hn
    exact bytesVisible_of_bounds (by have := ptr.toNat_lt; omega) (fun i hi => by omega)
  · have hWrap := ptrSafe_noWrap hSafe (by omega)
    exact bytesVisible_of_bounds hWrap (fun i hi hDa => by
      have hNat := addr_add_toNat_bound hWrap hi
      exact ptrSafe_not_priv hFloorLe hPriv hSafe (ptr + UInt64.ofNat i)
        (by omega) (by omega) (hD _ hDa))

private theorem ptrSafe_bufferSeparated {floor : Nat} {prot priv : Ptr → Prop} {ptr : Ptr} {n : Nat}
    (hFloorLe : floor ≤ stackCell.toNat)
    (hProt : ∀ a, prot a → priv a)
    (hPriv : ∀ a, priv a → a.toNat < floor ∨ stackCell.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat)
    (hSafe : PtrSafe floor ptr n) : BufferSeparated ptr n prot := by
  intro a ⟨hLo, hHi⟩ hPa
  exact ptrSafe_not_priv hFloorLe hPriv hSafe a hLo hHi (hProt a hPa)

private theorem lenOf_sound {floor : Nat} {bases : List UInt64} {F : Facts} {ir : IRState}
    {constOf : HostCall → VReg → Option Nat} {call : HostCall} {r : VReg} {n : Nat}
    (hOk : Ok floor bases F ir)
    (hConst : ∀ m, constOf call r = some m → (ir.vregs r).toNat = m)
    (hLen : lenOf F constOf call r = some n) : (ir.vregs r).toNat = n := by
  unfold lenOf at hLen
  cases hL : F.regs.lookup r with
  | none =>
    simp only [hL] at hLen
    exact hConst n hLen
  | some v =>
    cases v with
    | num m =>
      simp only [hL, Option.some.injEq] at hLen
      subst hLen
      have h := hOk.regsOk r (.num m) hL
      have hM : maxOff = 2 ^ 20 := rfl
      rw [h.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    | buf _ _ =>
      simp only [hL] at hLen
      exact hConst n hLen

/-- `SyscallArgsSafe` for `sol_memcpy_`, `sol_memset_`, and `sol_memcmp_` in a program with `alloc`. -/
theorem memAllocArgs_safe_of_spill {fcert : FrameLayoutCert} {scert : SpillProgCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {x : Input} (walk? : Option SpillWalkSpec)
    (hWalk : walk?.isSome = scert.useAccWalk)
    (hC : checkMemAllocArgs (spillSites fcert ec hs x.initStackSp.toNat scert p isMemSym) p = true)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillTransfer.SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo
      scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (hAlloc : scert.allocLo.isSome = true)
    {priv D D0 : Ptr → Prop} {f fc d saved dst sym args ss ir env machMem}
    (hr : ReachD p ec hs x f fc d saved D0 (.stmts (.syscall dst sym args :: ss)) ir env)
    (hSym : isMemSym sym = true)
    (hActive : ∀ a, ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved a → D a)
    (hD : ∀ a, D a → priv a)
    (hPriv : ∀ a, priv a → x.privateRegion a ∨ stackCell.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat) :
    SyscallArgsSafe D (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved) priv sym
      (evalCallArgs ir args) env ir.mem machMem := by
  obtain ⟨hFloorLe, hBelow, hInside⟩ := reach_alloc_inside walk? hWalk hLay hCert hSpLo hSpHi hProg
    hPrivEq hInit hZero hAlloc
  have hPriv' : ∀ a, priv a →
      a.toNat < AllocBound.frameTop fcert.maxDepth ∨ stackCell.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat := by
    intro a ha
    rcases hPriv a ha with h1 | h2
    · exact Or.inl (hBelow a (hPrivEq ▸ h1))
    · exact Or.inr h2
  have hProtPriv : ∀ a, ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved a → priv a :=
    fun a ha => hD a (hActive a ha)
  obtain ⟨b, hb, pre, bases, hEq, hOk⟩ := reach_ok (floor := AllocBound.frameTop fcert.maxDepth)
    (fun f fc d saved D dst size ss ir env hR _ => hInside f fc d saved D dst size ss ir env hR) hr
  have hfMem : f ∈ p.entry :: p.helpers.toList := (reach_to_irReach hr.toReach).loc_in_prog.1
  have hBlkAll := List.all_eq_true.mp (List.all_eq_true.mp hC f hfMem) b hb
  have hStmt := checkStmts_append pre _ _ (hEq ▸ hBlkAll)
  simp only [checkStmts, hSym, ↓reduceIte, Bool.and_eq_true] at hStmt
  have hCall := hStmt.1
  have hSite := fun r => reach_site_facts walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero hr hSym r
  have hCell := cell_toNat
  have hM : maxOff = 2 ^ 20 := rfl
  have hSym' := hSym
  simp only [isMemSym, Bool.or_eq_true, beq_iff_eq] at hSym'
  rcases hSym' with (rfl | rfl) | rfl
  · -- sol_memcpy_
    unfold checkMemCall at hCall
    cases hA0 : args[0]? with
    | none => simp [hA0] at hCall
    | some r0 =>
      cases hA1 : args[1]? with
      | none => simp [hA0, hA1] at hCall
      | some r1 =>
        cases hA2 : args[2]? with
        | none => simp [hA0, hA1, hA2] at hCall
        | some r2 =>
          simp only [hA0, hA1, hA2] at hCall
          split at hCall
          · rename_i n hLen
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCall
            have hN : (evalCallArgs ir args).2.2.1.toNat = n := by
              have hLt2 : 2 < args.size := (Array.getElem?_eq_some_iff.mp hA2).1
              have hR2 : args[2] = r2 := (Array.getElem?_eq_some_iff.mp hA2).2
              simp only [evalCallArgs, hLt2, ↓reduceDIte, hR2]
              exact lenOf_sound hOk (hSite r2).2 hLen
            have hP0 := ptrOk_sound hOk (hSite r0).1 hCall.1.2
            have hP1 := ptrOk_sound hOk (hSite r1).1 hCall.2
            have hLt0 : 0 < args.size := (Array.getElem?_eq_some_iff.mp hA0).1
            have hLt1 : 1 < args.size := (Array.getElem?_eq_some_iff.mp hA1).1
            have hR0 : args[0] = r0 := (Array.getElem?_eq_some_iff.mp hA0).2
            have hR1 : args[1] = r1 := (Array.getElem?_eq_some_iff.mp hA1).2
            have hE0 : (evalCallArgs ir args).1 = ir.vregs r0 := by simp [evalCallArgs, hLt0, hR0]
            have hE1 : (evalCallArgs ir args).2.1 = ir.vregs r1 := by simp [evalCallArgs, hLt1, hR1]
            intro hNe _
            have hPos : n > 0 := Nat.pos_of_ne_zero fun h0 => hNe (UInt64.toNat_inj.mp (by rw [hN, h0]; rfl))
            rw [hE0, hE1, hN]
            exact ⟨ptrSafe_bytesVisible hFloorLe hD hPriv' hP1,
              ptrSafe_noWrap hP0 hPos,
              ptrSafe_bufferSeparated hFloorLe hProtPriv hPriv' hP0⟩
          · cases hCall
  · -- sol_memset_
    unfold checkMemCall at hCall
    cases hA0 : args[0]? with
    | none => simp [hA0] at hCall
    | some r0 =>
      cases hA2 : args[2]? with
      | none => simp [hA0, hA2] at hCall
      | some r2 =>
        simp only [hA0, hA2] at hCall
        split at hCall
        · rename_i n hLen
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCall
          have hN : (evalCallArgs ir args).2.2.1.toNat = n := by
            have hLt2 : 2 < args.size := (Array.getElem?_eq_some_iff.mp hA2).1
            have hR2 : args[2] = r2 := (Array.getElem?_eq_some_iff.mp hA2).2
            simp only [evalCallArgs, hLt2, ↓reduceDIte, hR2]
            exact lenOf_sound hOk (hSite r2).2 hLen
          have hP0 := ptrOk_sound hOk (hSite r0).1 hCall.2
          have hLt0 : 0 < args.size := (Array.getElem?_eq_some_iff.mp hA0).1
          have hR0 : args[0] = r0 := (Array.getElem?_eq_some_iff.mp hA0).2
          have hE0 : (evalCallArgs ir args).1 = ir.vregs r0 := by simp [evalCallArgs, hLt0, hR0]
          intro addr hProt ⟨j, hj, hEqA⟩
          rw [hN] at hj
          rw [hE0] at hEqA
          have hWrap := ptrSafe_noWrap hP0 (by omega)
          have hjNat : (j.toUInt64).toNat = j := by
            rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hAddr : addr.toNat = (ir.vregs r0).toNat + j := by
            rw [hEqA, UInt64.toNat_add, hjNat, Nat.mod_eq_of_lt (by omega)]
          exact ptrSafe_not_priv hFloorLe hPriv' hP0 addr (by omega) (by omega) (hProtPriv addr hProt)
        · cases hCall
  · -- sol_memcmp_
    unfold checkMemCall at hCall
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
            simp only [hA0, hA1, hA2, hA3] at hCall
            split at hCall
            · rename_i n hLen
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hCall
              have hN : (evalCallArgs ir args).2.2.1.toNat = n := by
                have hLt2 : 2 < args.size := (Array.getElem?_eq_some_iff.mp hA2).1
                have hR2 : args[2] = r2 := (Array.getElem?_eq_some_iff.mp hA2).2
                simp only [evalCallArgs, hLt2, ↓reduceDIte, hR2]
                exact lenOf_sound hOk (hSite r2).2 hLen
              have hP0 := ptrOk_sound hOk (hSite r0).1 hCall.1.1.2
              have hP1 := ptrOk_sound hOk (hSite r1).1 hCall.1.2
              have hP3 := ptrOk_sound hOk (hSite r3).1 hCall.2
              have hLt0 : 0 < args.size := (Array.getElem?_eq_some_iff.mp hA0).1
              have hLt1 : 1 < args.size := (Array.getElem?_eq_some_iff.mp hA1).1
              have hLt3 : 3 < args.size := (Array.getElem?_eq_some_iff.mp hA3).1
              have hR0 : args[0] = r0 := (Array.getElem?_eq_some_iff.mp hA0).2
              have hR1 : args[1] = r1 := (Array.getElem?_eq_some_iff.mp hA1).2
              have hR3 : args[3] = r3 := (Array.getElem?_eq_some_iff.mp hA3).2
              have hE0 : (evalCallArgs ir args).1 = ir.vregs r0 := by simp [evalCallArgs, hLt0, hR0]
              have hE1 : (evalCallArgs ir args).2.1 = ir.vregs r1 := by simp [evalCallArgs, hLt1, hR1]
              have hE3 : (evalCallArgs ir args).2.2.2.1 = ir.vregs r3 := by simp [evalCallArgs, hLt3, hR3]
              intro _
              rw [hE0, hE1, hE3, hN]
              exact ⟨ptrSafe_bytesVisible hFloorLe hD hPriv' hP0,
                ptrSafe_bytesVisible hFloorLe hD hPriv' hP1,
                ptrSafe_bufferSeparated hFloorLe hProtPriv hPriv' hP3⟩
            · cases hCall

end LeanSVM.Compiler.MemAllocWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.MemAllocWitness."
