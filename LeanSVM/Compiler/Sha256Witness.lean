/-
  LeanSVM.Compiler.Sha256Witness (`lean-svm#173`): discharges `HostSyscallExtraWitness` for
  programs whose only syscall is `sol_sha256` over 1 to 8 slices whose descriptors the same
  block writes first.

  `checkSha256Args` is a decidable scan of a helper-free program without rodata. The entry
  parameter is never redefined. Inside each block the scan tracks registers holding `input + k`
  or a small number, and 8-byte words stored at `input + k`.
-/
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Compiler.LowerReachBoundary
import LeanSVM.Verify.MemBytes

set_option autoImplicit false

namespace LeanSVM.Compiler.Sha256Witness

open LeanSVM SBPF Compiler Proofs CompileProofs LowerProofs ProgramRefinement
open SpillReachability CertifiedAdmissibility HostSafeCert LowerSyscallFraming RuntimeFrameSafety
open LowerObservation ExecutionContract ProgramCallRefinement ProgramMachine LowerReachEndToEnd
open LeanSVM.Verify.MemBytes

/-- A known value: `input + k`, or the number `n`. -/
inductive Val where
  | ptr (k : Nat)
  | num (n : Nat)
  deriving DecidableEq

def Val.eval (input : UInt64) : Val → UInt64
  | .ptr k => input + UInt64.ofNat k
  | .num n => UInt64.ofNat n

private def maxStep : Nat := 4096
private def maxOff : Nat := 2 ^ 20

def Val.bounded : Val → Bool
  | .ptr k => decide (k ≤ maxOff)
  | .num n => decide (n ≤ maxOff)

/-- Known registers and known words (keyed by offset from the input). -/
structure Facts where
  regs : List (VReg × Val)
  words : List (Nat × Val)

def killReg (m : List (VReg × Val)) (d : VReg) : List (VReg × Val) := m.filter (fun kv => kv.1 != d)

/-- Drop the words overlapping the 8 bytes at offset `k`. -/
def killWord (m : List (Nat × Val)) (k : Nat) : List (Nat × Val) :=
  m.filter (fun kv => decide (kv.1 + 8 ≤ k ∨ k + 8 ≤ kv.1))

def Facts.set (F : Facts) (d : VReg) (v : Val) : Facts :=
  if v.bounded then { F with regs := (d, v) :: killReg F.regs d }
  else { F with regs := killReg F.regs d }

def Facts.kill (F : Facts) (d : VReg) : Facts := { F with regs := killReg F.regs d }

/-- Record an 8-byte store of `v?` through `base + off`. Anything unknown forgets all words. -/
def Facts.store (F : Facts) (base : VReg) (off : Int16) (v? : Option Val) : Facts :=
  match F.regs.lookup base, v? with
  | some (.ptr k), some v =>
    if (signExt16 off).toNat ≤ maxStep ∧ k + (signExt16 off).toNat ≤ maxOff ∧ v.bounded = true then
      { F with words := (k + (signExt16 off).toNat, v) :: killWord F.words (k + (signExt16 off).toNat) }
    else { F with words := [] }
  | _, _ => { F with words := [] }

def step (F : Facts) : Stmt → Facts
  | .constImm d n => F.set d (.num n.toNat)
  | .binImm .add64 d src imm =>
    match F.regs.lookup src with
    | some (.ptr k) =>
      if (signExt32 imm).toNat ≤ maxStep then F.set d (.ptr (k + (signExt32 imm).toNat)) else F.kill d
    | _ => F.kill d
  | .store .b8 base off val => F.store base off (F.regs.lookup val)
  | .storeImm .b8 base off imm => F.store base off (some (.num (signExt32 imm).toNat))
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. => { F with words := [] }
  | .syscall dst _ _ =>
    match dst with
    | some d => { F.kill d with words := [] }
    | none => { F with words := [] }
  | s =>
    match stmtWriteVReg? s with
    | some d => F.kill d
    | none => F

def Facts.reg (F : Facts) (r : VReg) : Option Val := F.regs.lookup r

/-- The `n` descriptors at offset `d` are known: a pointer word and a length word each. -/
def checkSlices (F : Facts) (d : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    match F.words.lookup d, F.words.lookup (d + 8) with
    | some (.ptr _), some (.num _) => checkSlices F (d + 16) n
    | _, _ => false

/-- The registers of a `sol_sha256` call name 1 to 8 known slices and a known output. -/
def checkCall (F : Facts) (args : Array VReg) : Bool :=
  match args[0]?.bind F.reg, args[1]?.bind F.reg, args[2]?.bind F.reg with
  | some (.ptr d), some (.num n), some (.ptr _) => decide (1 ≤ n ∧ n ≤ 8) && checkSlices F d n
  | _, _, _ => false

def checkStmts (q : VReg) : Facts → List Stmt → Bool
  | _, [] => true
  | F, s :: rest =>
    let ok := match s with
      | .syscall _ sym args => sym == "sol_sha256" && checkCall F args
      | .call .. => false
      | _ => true
    ok && (stmtWriteVReg? s != some q) && checkStmts q (step F s) rest

def initFacts (q : VReg) : Facts := ⟨[(q, .ptr 0)], []⟩

def checkSha256Args (p : Program) : Bool :=
  match p.entry.params.toList with
  | [q] =>
    p.helpers.toList.isEmpty && p.rodata.size == 0 &&
      p.entry.blocks.toList.all fun b =>
        !b.params.toList.contains q && checkStmts q (initFacts q) b.stmts.toList
  | _ => false

private def wordAt (mem : Memory) (a : UInt64) : UInt64 := ({ mem := mem } : SvmState).readU64 a

private structure Ok (input : UInt64) (F : Facts) (ir : IRState) : Prop where
  regs : ∀ r v, F.regs.lookup r = some v → v.bounded = true ∧ ir.vregs r = v.eval input
  words : ∀ k v, F.words.lookup k = some v →
    k ≤ maxOff ∧ v.bounded = true ∧ wordAt ir.mem (input + UInt64.ofNat k) = v.eval input

private theorem lookup_filter {α β : Type} [BEq α] [LawfulBEq α] (keep : α → Bool)
    (m : List (α × β)) (r : α) :
    (m.filter (fun kv => keep kv.1)).lookup r = if keep r then m.lookup r else none := by
  induction m with
  | nil =>
    cases keep r
    all_goals rfl
  | cons kv rest ih =>
    rcases kv with ⟨j, v⟩
    by_cases hrj : r = j
    · subst hrj
      cases hk : keep r
      · simp [hk, ih]
      · simp [hk]
    · have hb : (r == j) = false := beq_false_of_ne hrj
      cases hk : keep j
      · simp [hk, ih, List.lookup_cons, hb]
      · simp [hk, ih, List.lookup_cons, hb]

private theorem lookup_killReg {m : List (VReg × Val)} {d r : VReg} {v : Val}
    (h : (killReg m d).lookup r = some v) : r ≠ d ∧ m.lookup r = some v := by
  unfold killReg at h
  rw [lookup_filter (fun j => j != d)] at h
  split at h
  next hk => exact ⟨bne_iff_ne.mp hk, h⟩
  next => cases h

private theorem ok_setReg {input : UInt64} {F : Facts} {ir : IRState} {d : VReg} {w : UInt64}
    (h : Ok input F ir) : Ok input (F.kill d) (ir.setVReg d w) := by
  refine ⟨fun r v hl => ?_, fun k v hl => h.words k v hl⟩
  obtain ⟨hne, hl⟩ := lookup_killReg hl
  refine ⟨(h.regs r v hl).1, ?_⟩
  simp only [IRState.setVReg, beq_false_of_ne hne]
  exact (h.regs r v hl).2

private theorem ok_set {input : UInt64} {F : Facts} {ir : IRState} {d : VReg} {w : UInt64}
    {u : Val} (h : Ok input F ir) (hw : u.bounded = true → w = u.eval input) :
    Ok input (F.set d u) (ir.setVReg d w) := by
  unfold Facts.set
  split
  next hb =>
    refine ⟨fun r v hl => ?_, fun k v hl => h.words k v hl⟩
    simp only [List.lookup_cons] at hl
    by_cases hrd : r = d
    · subst hrd
      simp only [beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      exact ⟨hb, by simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, hw hb]⟩
    · simp only [beq_false_of_ne hrd] at hl
      exact (ok_setReg (d := d) (w := w) h).regs r v hl
  next => exact ok_setReg h

private theorem ok_forget {input : UInt64} {F : Facts} {ir : IRState} {mem' : Memory}
    (h : Ok input F ir) : Ok input { F with words := [] } (ir.setMem mem') :=
  ⟨fun r v hl => h.regs r v hl, fun _ _ hl => nomatch hl⟩

private theorem input_add_toNat {input : UInt64} {k : Nat} (hIn : input = ACC_MEM_LO)
    (hk : k ≤ maxOff + 8) : (input + UInt64.ofNat k).toNat = ACC_MEM_LO.toNat + k := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := by decide
  have hk' : k ≤ 2 ^ 20 + 8 := hk
  have hK : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hIn, UInt64.toNat_add, hK, Nat.mod_eq_of_lt (by omega)]

private theorem wordAt_store (mem : Memory) (a b v : UInt64) :
    wordAt (storeBytes mem a .b8 v) b = (({ mem := mem } : SvmState).writeU64 a v).readU64 b := by
  have h := svmState_writeU64_eq_storeBytes ({ mem := mem } : SvmState) a v
  change _ = wordAt (({ mem := mem } : SvmState).writeU64 a v).mem b
  rw [h]

private theorem ok_store {input : UInt64} {F : Facts} {ir : IRState} {base : VReg} {off : Int16}
    {v? : Option Val} {w : UInt64} (h : Ok input F ir) (hIn : input = ACC_MEM_LO)
    (hv : ∀ v, v? = some v → v.bounded = true → w = v.eval input) :
    Ok input (F.store base off v?)
      (ir.setMem (storeBytes ir.mem (ir.vregs base + signExt16 off) .b8 w)) := by
  unfold Facts.store
  split
  next k v hBase =>
    split
    next hC =>
      obtain ⟨_, hKo, hb⟩ := hC
      have hAddr : ir.vregs base + signExt16 off = input + UInt64.ofNat (k + (signExt16 off).toNat) := by
        rw [(h.regs base _ hBase).2, UInt64.ofNat_add, UInt64.ofNat_toNat, ← UInt64.add_assoc]
        rfl
      refine ⟨fun r u hl => h.regs r u hl, fun j u hl => ?_⟩
      simp only [List.lookup_cons] at hl
      by_cases hj : j = k + (signExt16 off).toNat
      · subst hj
        simp only [beq_self_eq_true, Option.some.injEq] at hl
        subst hl
        refine ⟨hKo, hb, ?_⟩
        change wordAt (storeBytes ir.mem (ir.vregs base + signExt16 off) .b8 w) _ = _
        rw [wordAt_store, hAddr, SvmState.readU64_writeU64_same]
        exact hv _ rfl hb
      · simp only [beq_false_of_ne hj] at hl
        unfold killWord at hl
        rw [lookup_filter (fun i => decide (i + 8 ≤ k + (signExt16 off).toNat ∨
          k + (signExt16 off).toNat + 8 ≤ i))] at hl
        split at hl
        next hDisj =>
          obtain ⟨hjo, hub, hW⟩ := h.words j u hl
          refine ⟨hjo, hub, ?_⟩
          have h1 := input_add_toNat hIn (k := k + (signExt16 off).toNat) (by omega)
          have h2 := input_add_toNat hIn (k := j) (by omega)
          have hAcc : ACC_MEM_LO.toNat = 0x400000000 := by decide
          have hM : maxOff = 2 ^ 20 := rfl
          simp only [decide_eq_true_eq] at hDisj
          change wordAt (storeBytes ir.mem (ir.vregs base + signExt16 off) .b8 w) _ = _
          rw [wordAt_store, hAddr, readU64_writeU64_disj _ _ _ _ (by omega) (by omega)
            (by omega)]
          exact hW
        next => cases hl
    next => exact ok_forget h
  next => exact ok_forget h

private theorem ok_step {input : UInt64} {F : Facts} {s : Stmt} {ir ir' : IRState}
    (hIn : input = ACC_MEM_LO) (h : Ok input F ir) (he : evalIRStmt s ir = some ir') :
    Ok input (step F s) ir' := by
  cases s with
  | constImm d n =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ok_set h (fun _ => (UInt64.ofNat_toNat (x := n)).symm)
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
      simp only [step]
      split
      next k hSrc =>
        split
        next =>
          refine ok_set h (fun _ => ?_)
          have hImm : evalBinImm .add64 (ir.vregs src) imm = ir.vregs src + signExt32 imm := rfl
          rw [hImm, (h.regs src _ hSrc).2]
          simp only [Val.eval, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
        next => exact ok_setReg h
      next => exact ok_setReg h
    | _ => exact ok_setReg h
  | store sz base off val =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    cases sz with
    | b8 => exact ok_store h hIn (fun v hl _ => (h.regs val v hl).2)
    | _ => exact ok_forget h
  | storeImm sz base off imm =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    cases sz with
    | b8 =>
      refine ok_store h hIn (fun v hl _ => ?_)
      cases hl
      exact (UInt64.ofNat_toNat (x := signExt32 imm)).symm
    | _ => exact ok_forget h
  | storeStack _ _ _ | storeStackImm _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ok_forget h
  | constRodata _ _ | mov _ _ | neg64 _ _ | cmp _ _ _ _ | load _ _ _ _
  | loadStack _ _ _ | rodataLoad _ _ _ _ _ | stackAddr _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ok_setReg h
  | binOp _ _ _ _ =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    split at he
    · cases he
    simp only [Option.some.injEq] at he
    subst he
    exact ok_setReg h
  | syscall _ _ _ | call _ _ _ =>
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

private theorem ok_retState {input : UInt64} {F : Facts} {ir : IRState} {dst : Option VReg}
    {sym : String} {args : Array VReg} {rv : UInt64} {mem' : Memory} (h : Ok input F ir) :
    Ok input (step F (.syscall dst sym args)) (retState ir dst rv mem') := by
  cases dst with
  | none => exact ok_forget h
  | some d =>
    refine ⟨fun r v hl => ?_, fun _ _ hl => nomatch hl⟩
    change (killReg F.regs d).lookup r = some v at hl
    obtain ⟨hne, hl⟩ := lookup_killReg hl
    refine ⟨(h.regs r v hl).1, ?_⟩
    rw [retState_keeps (fun e => hne (Option.some.inj e).symm)]
    exact (h.regs r v hl).2

private theorem evalIRStmt_keeps {s : Stmt} {ir ir' : IRState} {q : VReg}
    (he : evalIRStmt s ir = some ir') (hq : stmtWriteVReg? s ≠ some q) : ir'.vregs q = ir.vregs q := by
  have key : ∀ (d : VReg) (v : UInt64), some d ≠ some q → (ir.setVReg d v).vregs q = ir.vregs q := by
    intro d v h
    have hne : q ≠ d := fun e => h (by rw [e])
    simp only [IRState.setVReg, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  cases s with
  | constImm _ _ | constRodata _ _ | neg64 _ _ | cmp _ _ _ _ | load _ _ _ _ | mov _ _
  | loadStack _ _ _ | rodataLoad _ _ _ _ _ | stackAddr _ _ =>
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
  | syscall _ _ _ | call _ _ _ =>
    simp only [evalIRStmt] at he
    cases he

private theorem checkStmts_append {q : VReg} :
    ∀ (pre suf : List Stmt) (F : Facts), checkStmts q F (pre ++ suf) = true →
      checkStmts q (pre.foldl step F) suf = true
  | [], _, _, h => h
  | s :: pre, suf, F, h => by
    simp only [List.cons_append, checkStmts, Bool.and_eq_true] at h
    exact checkStmts_append pre suf (step F s) h.2

private theorem checkStmts_writes {q : VReg} :
    ∀ (ss : List Stmt) (F : Facts), checkStmts q F ss = true → ∀ s ∈ ss, stmtWriteVReg? s ≠ some q
  | [], _, _, s, hs => nomatch hs
  | t :: rest, F, h, s, hs => by
    simp only [checkStmts, Bool.and_eq_true, bne_iff_ne] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1.2
    · exact checkStmts_writes rest _ h.2 s hs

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
    | _ =>
      dsimp only at h
      cases hStmt : evalIRStmt _ ir with
      | none =>
        rw [hStmt] at h
        cases h
      | some ir1 =>
        rw [hStmt] at h
        exact (ih hRest ir1 env h).trans (evalIRStmt_keeps hStmt hs)

private theorem check_parts {p : Program} (h : checkSha256Args p = true) :
    ∃ q, p.entry.params.toList = [q] ∧ p.helpers.toList = [] ∧ p.rodata.size = 0 ∧
      ∀ b ∈ p.entry.blocks.toList,
        q ∉ b.params.toList ∧ checkStmts q (initFacts q) b.stmts.toList = true := by
  unfold checkSha256Args at h
  split at h
  next q hq =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq] at h
    exact ⟨q, hq, h.1.1, h.1.2, h.2⟩
  next => cases h

private def LocOk (p : Program) (input : UInt64) (q : VReg) (ir : IRState) : Location → Prop
  | .block _ => True
  | .stmts ss => ∃ b ∈ p.entry.blocks.toList, ∃ pre, b.stmts.toList = pre ++ ss ∧
      Ok input (pre.foldl step (initFacts q)) ir

private theorem irReach_inv {p : Program} {x : Input} {f : Func} {loc : Location} {ir : IRState}
    {env : Host} {q : VReg} (hIn : x.ptr = ACC_MEM_LO) (hq : p.entry.params.toList = [q])
    (hH : p.helpers.toList = [])
    (hB : ∀ b ∈ p.entry.blocks.toList,
      q ∉ b.params.toList ∧ checkStmts q (initFacts q) b.stmts.toList = true)
    (hr : IRReach p x f loc ir env) :
    f = p.entry ∧ ir.vregs q = x.ptr ∧ LocOk p x.ptr q ir loc := by
  induction hr with
  | entry =>
    refine ⟨rfl, ?_, trivial⟩
    simp only [initFuncIRState, hq, List.zip_cons_cons, List.zip_nil_left, bindParallelVals,
      IRState.setVReg, beq_self_eq_true, ↓reduceIte]
  | body _ hFind ih =>
    obtain ⟨rfl, hP, _⟩ := ih
    refine ⟨rfl, hP, _, List.mem_of_find?_eq_some hFind, [], rfl, ⟨fun r v hl => ?_,
      fun _ _ hl => nomatch hl⟩⟩
    simp only [List.foldl_nil, initFacts, List.lookup_cons] at hl
    by_cases hrq : r = q
    · subst hrq
      simp only [beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      exact ⟨rfl, by rw [hP, Val.eval, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]⟩
    · simp [beq_false_of_ne hrq] at hl
  | @plain _ s _ _ _ _ _ hEval ih =>
    obtain ⟨rfl, hP, b, hb, pre, hEq, hOk⟩ := ih
    have hW := checkStmts_writes _ _ (hB b hb).2 s (hEq ▸ List.mem_append_right _ (List.mem_cons_self ..))
    refine ⟨rfl, (evalIRStmt_keeps hEval hW).trans hP, b, hb, pre ++ [s], by simp [hEq], ?_⟩
    rw [List.foldl_append]
    exact ok_step hIn hOk hEval
  | @syscall _ dst sym args _ _ _ _ _ _ _ _ ih =>
    obtain ⟨rfl, hP, b, hb, pre, hEq, hOk⟩ := ih
    have hW := checkStmts_writes _ _ (hB b hb).2 (.syscall dst sym args)
      (hEq ▸ List.mem_append_right _ (List.mem_cons_self ..))
    refine ⟨rfl, (retState_keeps hW).trans hP, b, hb, pre ++ [.syscall dst sym args], by simp [hEq], ?_⟩
    rw [List.foldl_append]
    exact ok_retState (sym := sym) (args := args) hOk
  | callee _ hFind _ _ =>
    rw [hH] at hFind
    cases hFind
  | resume _ hFind _ _ _ =>
    rw [hH] at hFind
    cases hFind
  | jump _ hFind hStmts _ hTb _ ih =>
    obtain ⟨rfl, hP, _⟩ := ih
    have hb := List.mem_of_find?_eq_some hFind
    have hKeep := progStmts_keeps hH _ (checkStmts_writes _ _ (hB _ hb).2) _ _ _ _ hStmts
    have hNot := (hB _ (List.mem_of_find?_eq_some hTb)).1
    refine ⟨rfl, Eq.trans ?_ (hKeep.trans hP), trivial⟩
    exact bindParallelVals_vregs_not_mem _ _ q (fun _ _ h e => hNot (e ▸ (List.of_mem_zip h).1))

private theorem arg_fact {input : UInt64} {F : Facts} {ir : IRState} {args : Array VReg} {i : Nat}
    {v : Val} (h : Ok input F ir) (hA : args[i]?.bind F.reg = some v) :
    ∃ hi : i < args.size, ir.vregs args[i] = v.eval input ∧ v.bounded = true := by
  cases hG : args[i]? with
  | none => simp [hG] at hA
  | some r =>
    obtain ⟨hi, hr⟩ := Array.getElem?_eq_some_iff.mp hG
    rw [hG] at hA
    change F.regs.lookup r = some v at hA
    exact ⟨hi, hr ▸ (h.regs r v hA).2, (h.regs r v hA).1⟩

private theorem input_bytes {input : UInt64} {k n : Nat} (hIn : input = ACC_MEM_LO)
    (hk : k ≤ maxOff) (hn : n ≤ maxOff) : BytesInAccountMem (input + UInt64.ofNat k) n := by
  have h := input_add_toNat hIn (Nat.le_add_right_of_le hk)
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := by decide
  have hM : maxOff = 2 ^ 20 := rfl
  exact ⟨by omega, by omega⟩

private theorem checkSlices_mem {input : UInt64} {F : Facts} {ir : IRState} {env : Host}
    (hIn : input = ACC_MEM_LO) (hOk : Ok input F ir) : ∀ (n d : Nat), checkSlices F d n = true →
      SlicesInAccountMem (SvmState.ofMemMeta ir.mem env) (input + UInt64.ofNat d) n
  | 0, _, _ => trivial
  | n + 1, d, h => by
    unfold checkSlices at h
    split at h
    next j len hW0 hW8 =>
      obtain ⟨hd, hj, hw0⟩ := hOk.words _ _ hW0
      obtain ⟨hd8, hl, hw8⟩ := hOk.words _ _ hW8
      simp only [Val.bounded, Val.eval, decide_eq_true_eq] at hj hl hw0 hw8
      have hM : maxOff = 2 ^ 20 := rfl
      have hAdd : ∀ k, input + UInt64.ofNat d + UInt64.ofNat k = input + UInt64.ofNat (d + k) := fun k => by
        rw [UInt64.ofNat_add, UInt64.add_assoc]
      refine ⟨input_bytes hIn hd (by decide), hAdd 8 ▸ input_bytes hIn hd8 (by decide), ?_,
        hAdd 16 ▸ checkSlices_mem hIn hOk n (d + 16) h⟩
      change BytesInAccountMem (wordAt ir.mem (input + UInt64.ofNat d))
        (wordAt ir.mem (input + UInt64.ofNat d + UInt64.ofNat 8)).toNat
      rw [hAdd, hw0, hw8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact input_bytes hIn hj hl
    next => cases h

/-- Every reachable syscall is a `sol_sha256` whose descriptors, slices and output are in account memory. -/
theorem sha256_args {p : Program} {x : Input} {f : Func} {dst sym args ss ir env}
    (hC : checkSha256Args p = true) (hIn : x.ptr = ACC_MEM_LO)
    (hr : IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env) :
    sym = "sol_sha256" ∧
      SlicesInAccountMem (SvmState.ofMemMeta ir.mem env) (evalCallArgs ir args).1
        (evalCallArgs ir args).2.1.toNat ∧
      BytesInAccountMem (evalCallArgs ir args).2.2.1 32 := by
  obtain ⟨q, hq, hH, _, hB⟩ := check_parts hC
  obtain ⟨_, _, b, hb, pre, hEq, hOk⟩ := irReach_inv hIn hq hH hB hr
  have hBlk := checkStmts_append pre _ _ (hEq ▸ (hB b hb).2)
  simp only [checkStmts, Bool.and_eq_true, beq_iff_eq] at hBlk
  refine ⟨hBlk.1.1.1, ?_⟩
  have hCall := hBlk.1.1.2
  unfold checkCall at hCall
  split at hCall
  next d n out h0 h1 h2 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCall
    obtain ⟨hi0, hv0, _⟩ := arg_fact hOk h0
    obtain ⟨hi1, hv1, _⟩ := arg_fact hOk h1
    obtain ⟨hi2, hv2, hb2⟩ := arg_fact hOk h2
    simp only [Val.bounded, decide_eq_true_eq] at hb2
    simp only [evalCallArgs, hi0, hi1, hi2, ↓reduceDIte, hv0, hv1, hv2, Val.eval]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact ⟨checkSlices_mem hIn hOk n d hCall.2, input_bytes hIn hb2 (by decide)⟩
  next => cases hCall

/-- `HostSyscallExtraWitness` from `checkSha256Args`, for inputs serialized at `ACC_MEM_LO`. -/
theorem hostSyscallExtraWitness_of_check {p : Program} {ec : FuncCert} {hs : List FuncCert}
    {priv : Ptr → Prop} {x : Input} (hC : checkSha256Args p = true)
    (hPtr : x.ptr = ACC_MEM_LO) (hPriv : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) :
    HostSyscallExtraWitness p ec hs priv x := by
  obtain ⟨q, _, hH, hRo, hB⟩ := check_parts hC
  have hNo : ∀ sym, sym ≠ "sol_sha256" → programUsesSyscall p sym = true → False := by
    intro sym hne hUse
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
    { sha256Rodata := fun _ _ _ _ _ _ _ _ _ _ _ _ _ k hk => by omega
      sha256Host := ?_
      setReturnDataHost := fun h => (hNo _ (by decide) h).elim
      cpiRodata := fun h => (hNo _ (by decide) h).elim
      cpiHost := fun h => (hNo _ (by decide) h).elim }
  intro _ f fc d saved dst args ss D ir env hr hAct hD _ _ _ _
  obtain ⟨_, hSlices, hOut⟩ := sha256_args hC hPtr (reach_to_irReach hr.toReach)
  have hNot : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ D a := fun a ha hDa =>
    Nat.not_lt.mpr ha (hPriv _ (hD _ hDa))
  exact ⟨slicesVisible_of_accountMem hNot hSlices, hOut.2, fun a ha hProt =>
    hNot a (Nat.le_trans hOut.1 ha.1) (hAct a hProt)⟩

private def probe (stmts : Array Stmt) : Program :=
  { entry :=
      { name := "probe", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 0,
        nextVReg := 15, blocks := #[{ id := 0, stmts := stmts, term := .ret 13 }] }
    helpers := #[], rodata := ByteArray.empty }

private def call : Stmt := .syscall (some 12) "sol_sha256" #[5, 9, 11]

/-- The first slice, with `val` stored as its pointer and `extra` run before a call over `n` slices. -/
private def slice (val : VReg) (extra : Array Stmt) (n : UInt64 := 1) : Array Stmt :=
  #[.binImm .add64 5 0 96, .store .b8 0 96 val, .storeImm .b8 0 104 8] ++ extra ++
    #[.constImm 9 n, .binImm .add64 11 0 200, call]

/-- `k` more known slices `(val, 8)` after the first. -/
private def more (val : VReg) (k : Nat) : Array Stmt :=
  (Array.range k).flatMap fun i =>
    #[.store .b8 0 (.ofNat (112 + 16 * i)) val, .storeImm .b8 0 (.ofNat (120 + 16 * i)) 8]

example : checkSha256Args (probe (slice 5 #[])) = true := by decide +kernel
/-- A slice pointer loaded from account memory is refused. -/
example : checkSha256Args (probe (#[.load .b8 7 0 0] ++ slice 7 #[])) = false := by decide +kernel
/-- Overwriting the length word with an unknown value is refused. -/
example : checkSha256Args (probe (slice 5 #[.load .b8 7 0 0, .store .b8 0 104 7])) = false := by
  decide +kernel
/-- A store that could alias the descriptor is refused. -/
example : checkSha256Args (probe (slice 5 #[.load .b8 7 0 0, .storeImm .b8 7 0 0])) = false := by
  decide +kernel
/-- A partial overwrite of the descriptor is refused. -/
example : checkSha256Args (probe (slice 5 #[.storeImm .b1 0 104 1])) = false := by decide +kernel
/-- A second slice with a known descriptor is accepted. -/
example : checkSha256Args (probe (slice 5 #[.store .b8 0 112 5, .storeImm .b8 0 120 32] 2)) = true := by
  decide +kernel
/-- A second slice of unknown length is refused. -/
example : checkSha256Args (probe (slice 5 #[.store .b8 0 112 5] 2)) = false := by decide +kernel
/-- 8 known slices are accepted. 9 known slices, or a count of 0, are refused. -/
example : checkSha256Args (probe (slice 5 (more 5 7) 8)) = true := by decide +kernel
example : checkSha256Args (probe (slice 5 (more 5 8) 9)) = false := by decide +kernel
example : checkSha256Args (probe (slice 5 #[] 0)) = false := by decide +kernel

end LeanSVM.Compiler.Sha256Witness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.Sha256Witness."
