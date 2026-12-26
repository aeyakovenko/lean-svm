/-
  LeanSVM.Compiler.PdaWitness (`lean-svm#173`): what `sol_create_program_address` and
  `sol_try_find_program_address` read and write lies in this block's stack buffer or in the input.

  `checkPdaArgs` is a decidable scan, one block at a time, in every function. Inside a block it follows the last
  `alloc`: registers that hold `buffer + k` or a small number, and the 8-byte words stored in the buffer. A pointer
  that the scan does not know itself must point into the input: the spill certificate says how many bytes it can
  read there (`SpillReachability.spillSites`). At a call, every seed descriptor is one of the stored words.
-/
import LeanSVM.Compiler.WitnessCommon

set_option autoImplicit false

namespace LeanSVM.Compiler.PdaWitness

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerProofs ProgramRefinement
open SpillReachability SpillTransfer CertifiedAdmissibility HostSafeCert LowerSyscallFraming RuntimeFrameSafety
open LowerObservation ExecutionContract ProgramCallRefinement ProgramMachine LowerReachEndToEnd
open LeanSVM.Verify.MemBytes LeanSVM.Compiler.WitnessCommon LeanSVM.Compiler.RuntimeHostSafety

/-- A known value: `buffer + k`, the number `n`, or whatever the register `r` holds. -/
inductive Val where
  | buf (k : Nat)
  | num (n : Nat)
  | reg (r : VReg)
  deriving DecidableEq

def Val.eval (ir : IRState) (base : UInt64) : Val → UInt64
  | .buf k => base + UInt64.ofNat k
  | .num n => UInt64.ofNat n
  | .reg r => ir.vregs r

def Val.bounded : Val → Bool
  | .buf k => decide (k ≤ maxOff)
  | .num n => decide (n ≤ maxOff)
  | .reg _ => true

def Val.add (i : Nat) : Val → Val
  | .buf k => .buf (k + i)
  | .num n => .num (n + i)
  | .reg r => .reg r

/-- Known registers (`buf` and `num`), known words of the buffer (keyed by offset), and the buffer's size. -/
structure Facts where
  regs : List (VReg × Val)
  words : List (Nat × Val)
  size : Nat

/-- What a register holds. -/
def Facts.val (F : Facts) (r : VReg) : Val := (F.regs.lookup r).getD (.reg r)

/-- The register is written: forget what it held, and the words that name it. -/
def Facts.kill (F : Facts) (d : VReg) : Facts :=
  { F with regs := killReg F.regs d, words := F.words.filter fun kv => kv.2 != .reg d }

def Facts.set (F : Facts) (d : VReg) (v : Val) : Facts :=
  match v with
  | .reg _ => F.kill d
  | _ => if v.bounded then { F.kill d with regs := (d, v) :: (F.kill d).regs } else F.kill d

/-- Drop the words overlapping `n` bytes at offset `p`. -/
def killWords (m : List (Nat × Val)) (p n : Nat) : List (Nat × Val) :=
  m.filter (fun kv => decide (kv.1 + 8 ≤ p ∨ p + n ≤ kv.1))

/-- A store of `sz` bytes through `base + off`. Through the buffer it replaces words; anything else forgets all
words. -/
def Facts.store (F : Facts) (sz : MemSize) (base : VReg) (off : Int16) (v : Val) : Facts :=
  match F.regs.lookup base with
  | some (.buf k) =>
    if (signExt16 off).toNat ≤ maxStep ∧ k ≤ maxOff then
      let p := k + (signExt16 off).toNat
      let rest := killWords F.words p (memSizeNat sz)
      match sz with
      | .b8 => if v.bounded = true ∧ p + 8 ≤ F.size then { F with words := (p, v) :: rest }
        else { F with words := rest }
      | _ => { F with words := rest }
    else { F with words := [] }
  | _ => { F with words := [] }

/-- A new buffer of `n` bytes, held by `d`. What was known of the old one is dropped. -/
def Facts.alloc (F : Facts) (d : VReg) (n : Int) : Facts :=
  let rest := (killReg F.regs d).filter fun kv => match kv.2 with | .buf _ => false | _ => true
  if 0 ≤ n ∧ n.toNat ≤ maxOff then ⟨(d, .buf 0) :: rest, [], n.toNat⟩ else ⟨rest, [], 0⟩

def step (F : Facts) : Stmt → Facts
  | .constImm d n => F.set d (.num n.toNat)
  | .mov d src => F.set d (F.val src)
  | .binImm .add64 d src imm =>
    match F.regs.lookup src with
    | some v => if (signExt32 imm).toNat ≤ maxStep then F.set d (v.add (signExt32 imm).toNat) else F.kill d
    | none => F.kill d
  | .store sz base off val => F.store sz base off (F.val val)
  | .storeImm sz base off imm => F.store sz base off (.num (signExt32 imm).toNat)
  | .storeStack .. | .storeStackImm .. => { F with words := [] }
  | .alloc d size => F.alloc d size.toInt
  | .syscall dst _ _ | .call dst _ _ =>
    match dst with
    | some d => { F.kill d with words := [] }
    | none => { F with words := [] }
  | .callTagWord t w _ _ => { (F.kill t).kill w with words := [] }
  | s =>
    match stmtWriteVReg? s with
    | some d => F.kill d
    | none => F

/-- `n` bytes from `v` lie in the buffer or in the input. `room` says how far a register points into the input. -/
def Facts.clear (F : Facts) (room : VReg → Nat) (v : Val) (n : Nat) : Bool :=
  match v with
  | .buf j => decide (j + n ≤ F.size)
  | .reg r => decide (0 < room r ∧ n ≤ room r)
  | .num _ => false

/-- `n` bytes from the register `r` lie in the buffer. -/
def Facts.inBuf (F : Facts) (r : Option VReg) (n : Nat) : Bool :=
  match r.bind (fun r => F.regs.lookup r) with
  | some (.buf j) => decide (j + n ≤ F.size)
  | _ => false

/-- The number a value is: the scan's own, or the spill certificate's constant for a register. -/
def Val.number (known : VReg → Option Nat) : Val → Option Nat
  | .num n => some n
  | .reg r => known r
  | .buf _ => none

/-- The descriptor at offset `d` of the buffer names a slice of the buffer or of the input. -/
def Facts.seedOk (F : Facts) (room : VReg → Nat) (known : VReg → Option Nat) (d : Nat) : Bool :=
  match F.words.lookup d, (F.words.lookup (d + 8)).bind (Val.number known) with
  | some p, some n => F.clear room p n
  | _, _ => false

/-- The arguments of a program-address call: the descriptors, their number, the program id, the address and, for the
search, the bump. -/
def checkCall (room : VReg → Nat) (known : VReg → Option Nat) (F : Facts) (find : Bool)
    (args : Array VReg) : Bool :=
  (match args[0]?.bind (fun r => F.regs.lookup r), args[1]?.bind (fun r => (F.val r).number known) with
    | some (.buf d), some len =>
      decide (len ≤ 16 ∧ d + 16 * len ≤ F.size) &&
        (List.range len).all fun i => F.seedOk room known (d + 16 * i)
    | _, _ => false) &&
  (match args[2]? with
    | some r => F.clear room (F.val r) 32
    | none => false) &&
  F.inBuf args[3]? 32 && (!find || F.inBuf args[4]? 1)

/-- The two calls. -/
def isPdaSym (sym : String) : Bool :=
  sym == "sol_create_program_address" || sym == "sol_try_find_program_address"

def checkStmts (room : HostCall → VReg → Nat) (known : HostCall → VReg → Option Nat) : Facts → List Stmt → Bool
  | _, [] => true
  | F, s :: rest =>
    let ok := match s with
      | .syscall dst sym args =>
        if isPdaSym sym then
          checkCall (room (dst, sym, args)) (known (dst, sym, args)) F (sym == "sol_try_find_program_address") args
        else true
      | _ => true
    ok && checkStmts room known (step F s) rest

/-- Every program-address call of every function passes, from the empty facts at the start of its block. `sites`
is what the spill check knows at those calls. -/
def checkPdaArgs (sites : List (HostCall × SpillEnv)) (p : Program) : Bool :=
  (p.entry :: p.helpers.toList).all fun f =>
    f.blocks.toList.all fun b => checkStmts (siteRoom sites) (siteConst sites) ⟨[], [], 0⟩ b.stmts.toList

/-- The pointer that an `alloc` of `size` bytes returns. -/
def allocPtr (mem : Memory) (size : Int32) : UInt64 :=
  stackCell - evalBinImm .add64 (loadBytes mem stackCell .b8) size

/-- Every buffer that a run allocates lies between `floor` and the stack cell. The spill check gives this. -/
def AllocInside (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) (floor : Nat) : Prop :=
  ∀ f fc d saved D dst size ss ir env,
    ReachD p ec hs x f fc d saved D (.stmts (.alloc dst size :: ss)) ir env → 0 ≤ size.toInt →
    floor ≤ (allocPtr ir.mem size).toNat ∧ (allocPtr ir.mem size).toNat + size.toInt.toNat ≤ stackCell.toNat

/-- The facts hold of a state, for the buffer at `base`. -/
private structure Ok (floor : Nat) (base : UInt64) (F : Facts) (ir : IRState) : Prop where
  buffer : F.size = 0 ∨ floor ≤ base.toNat ∧ base.toNat + F.size ≤ stackCell.toNat
  inside : base.toNat ≤ stackCell.toNat
  small : F.size ≤ maxOff
  regs : ∀ r v, (r, v) ∈ F.regs → v.bounded = true ∧ (∀ s, v ≠ .reg s) ∧ ir.vregs r = v.eval ir base
  words : ∀ k v, (k, v) ∈ F.words →
    k + 8 ≤ F.size ∧ v.bounded = true ∧ wordAt ir.mem (base + UInt64.ofNat k) = v.eval ir base

private theorem cell_toNat : stackCell.toNat = 0x20003FFF8 := by decide
private theorem acc_toNat : ACC_MEM_LO.toNat = 0x400000000 := by decide

private theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {m : List (α × β)}, m.lookup a = some b → (a, b) ∈ m
  | [], h => nomatch h
  | (k, v) :: rest, h => by
    by_cases hk : a = k
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    · simp only [List.lookup_cons, beq_false_of_ne hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

private theorem mem_killReg {α : Type} {m : List (VReg × α)} {d r : VReg} {v : α} (h : (r, v) ∈ killReg m d) :
    r ≠ d ∧ (r, v) ∈ m := by
  obtain ⟨hm, hb⟩ := List.mem_filter.mp h
  exact ⟨bne_iff_ne.mp hb, hm⟩

private theorem eval_setVReg {ir : IRState} {d : VReg} {w base : UInt64} {v : Val} (h : v ≠ .reg d) :
    v.eval (ir.setVReg d w) base = v.eval ir base := by
  cases v with
  | reg r => exact IRState.setVReg_ne _ d r _ fun e => h (e ▸ rfl)
  | _ => rfl

private theorem ok_kill {base w : UInt64} {floor : Nat} {F : Facts} {ir : IRState} {d : VReg}
    (h : Ok floor base F ir) : Ok floor base (F.kill d) (ir.setVReg d w) := by
  refine ⟨h.buffer, h.inside, h.small, fun r v hl => ?_, fun k v hl => ?_⟩
  · obtain ⟨hne, hl⟩ := mem_killReg hl
    obtain ⟨hb, hn, he⟩ := h.regs r v hl
    refine ⟨hb, hn, ?_⟩
    rw [eval_setVReg (hn d), IRState.setVReg_ne _ d r _ hne]
    exact he
  · obtain ⟨hl, hk⟩ := List.mem_filter.mp hl
    obtain ⟨hs, hb, he⟩ := h.words k v hl
    refine ⟨hs, hb, ?_⟩
    rw [eval_setVReg (bne_iff_ne.mp hk)]
    exact he

private theorem ok_set {base w : UInt64} {floor : Nat} {F : Facts} {ir : IRState} {d : VReg} {u : Val}
    (h : Ok floor base F ir) (hw : u.bounded = true → (∀ s, u ≠ .reg s) → w = u.eval ir base) :
    Ok floor base (F.set d u) (ir.setVReg d w) := by
  have add : u.bounded = true → (∀ s, u ≠ .reg s) →
      Ok floor base { F.kill d with regs := (d, u) :: (F.kill d).regs } (ir.setVReg d w) := by
    intro hb hn
    have k := ok_kill (d := d) (w := w) h
    refine ⟨k.buffer, k.inside, k.small, fun r v hl => ?_, k.words⟩
    rcases List.mem_cons.mp hl with e | hl
    · cases e
      refine ⟨hb, hn, ?_⟩
      rw [eval_setVReg (hn d)]
      simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, hw hb hn]
    · exact k.regs r v hl
  unfold Facts.set
  split
  next => exact ok_kill h
  next hn =>
    split
    next hb => exact add hb fun s e => hn s e
    next => exact ok_kill h

private theorem ok_forget {base : UInt64} {floor : Nat} {F : Facts} {ir : IRState} {mem' : Memory}
    (h : Ok floor base F ir) : Ok floor base { F with words := [] } (ir.setMem mem') :=
  ⟨h.buffer, h.inside, h.small, fun r v hl => by
    obtain ⟨hb, hn, he⟩ := h.regs r v hl
    refine ⟨hb, hn, he.trans ?_⟩
    cases v <;> rfl, fun _ _ hl => nomatch hl⟩

private theorem wordAt_outside {mem : Memory} {a b v : UInt64} {sz : MemSize} (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ j < memSizeNat sz, ∀ x : UInt64, b.toNat ≤ x.toNat → x.toNat < b.toNat + 8 → x ≠ a + UInt64.ofNat j) :
    wordAt (storeBytes mem a sz v) b = wordAt mem b :=
  readU64_of_mem_eq hb fun x h1 h2 => storeBytes_eq_outside _ _ _ _ _ fun j hj => h j hj x h1 h2

private theorem ok_store {base w : UInt64} {floor : Nat} {F : Facts} {ir : IRState} {sz : MemSize}
    {b : VReg} {off : Int16} {v : Val} (h : Ok floor base F ir)
    (hv : v.bounded = true → w = v.eval ir base) :
    Ok floor base (F.store sz b off v)
      (ir.setMem (storeBytes ir.mem (ir.vregs b + signExt16 off) sz w)) := by
  have hC := cell_toNat
  have hM : maxOff = 2 ^ 20 := rfl
  have hS : maxStep = 4096 := rfl
  have hSz : memSizeNat sz ≤ 8 := by cases sz <;> decide
  unfold Facts.store
  split
  next k hBase =>
    split
    next hc =>
      obtain ⟨hOff, hK⟩ := hc
      have hi := h.inside
      have hsm := h.small
      have hAddr : ir.vregs b + signExt16 off = base + UInt64.ofNat (k + (signExt16 off).toNat) := by
        rw [(h.regs b _ (mem_of_lookup hBase)).2.2, UInt64.ofNat_add, UInt64.ofNat_toNat, ← UInt64.add_assoc]
        rfl
      rw [hAddr]
      have hp : (base + UInt64.ofNat (k + (signExt16 off).toNat)).toNat = base.toNat + (k + (signExt16 off).toNat) :=
        add_toNat (by omega)
      have same : ∀ (u : Val) (m : Memory), u.eval (ir.setMem m) base = u.eval ir base := fun u _ => by cases u <;> rfl
      have only := ok_forget (mem' := storeBytes ir.mem (base + UInt64.ofNat (k + (signExt16 off).toNat)) sz w) h
      have keep : ∀ j u, (j, u) ∈ killWords F.words (k + (signExt16 off).toNat) (memSizeNat sz) →
          j + 8 ≤ F.size ∧ u.bounded = true ∧
          wordAt (storeBytes ir.mem (base + UInt64.ofNat (k + (signExt16 off).toNat)) sz w) (base + UInt64.ofNat j) =
            u.eval ir base := by
        intro j u hl
        obtain ⟨hl, hd⟩ := List.mem_filter.mp hl
        obtain ⟨hjs, hub, hW⟩ := h.words j u hl
        simp only [decide_eq_true_eq] at hd
        refine ⟨hjs, hub, ?_⟩
        have hjn : (base + UInt64.ofNat j).toNat = base.toNat + j := add_toNat (by omega)
        rw [wordAt_outside (by omega) (fun i hi' x h1 h2 e => ?_)]
        · exact hW
        · have : x.toNat = base.toNat + (k + (signExt16 off).toNat) + i := by
            rw [e, add_toNat (by omega), hp]
          omega
      have rest : Ok floor base { F with words := killWords F.words (k + (signExt16 off).toNat) (memSizeNat sz) }
          (ir.setMem (storeBytes ir.mem (base + UInt64.ofNat (k + (signExt16 off).toNat)) sz w)) :=
        ⟨h.buffer, h.inside, h.small, only.regs, fun j u hl => by
          rw [same]
          exact keep j u hl⟩
      dsimp only
      split
      next =>
        split
        next hb =>
          refine ⟨h.buffer, h.inside, h.small, only.regs, fun j u hl => ?_⟩
          rw [same]
          rcases List.mem_cons.mp hl with e | hl
          · cases e
            refine ⟨hb.2, hb.1, ?_⟩
            change wordAt (storeBytes ir.mem _ .b8 w) _ = _
            rw [wordAt_store, SvmState.readU64_writeU64_same]
            exact hv hb.1
          · exact keep j u hl
        next => exact rest
      next => exact rest
    next => exact ok_forget h
  next => exact ok_forget h

private theorem ok_alloc {base : UInt64} {floor : Nat} {F : Facts} {ir : IRState} {d : VReg} {size : Int32}
    (h : Ok floor base F ir)
    (hA : 0 ≤ size.toInt → floor ≤ (allocPtr ir.mem size).toNat ∧
      (allocPtr ir.mem size).toNat + size.toInt.toNat ≤ stackCell.toNat) :
    ∃ base', Ok floor base' (F.alloc d size.toInt)
      ((ir.setMem (storeBytes ir.mem stackCell .b8 (evalBinImm .add64 (loadBytes ir.mem stackCell .b8) size))).setVReg
        d (allocPtr ir.mem size)) := by
  have keep : ∀ (b : UInt64) r v,
      (r, v) ∈ (killReg F.regs d).filter (fun kv => match kv.2 with | .buf _ => false | _ => true) →
      v.bounded = true ∧ (∀ s, v ≠ .reg s) ∧ ((ir.setMem (storeBytes ir.mem stackCell .b8
        (evalBinImm .add64 (loadBytes ir.mem stackCell .b8) size))).setVReg d (allocPtr ir.mem size)).vregs r
          = v.eval ((ir.setMem (storeBytes ir.mem stackCell .b8
            (evalBinImm .add64 (loadBytes ir.mem stackCell .b8) size))).setVReg d (allocPtr ir.mem size)) b := by
    intro b r v hl
    obtain ⟨hl, hk⟩ := List.mem_filter.mp hl
    obtain ⟨hne, hl⟩ := mem_killReg hl
    obtain ⟨hb, hn, he⟩ := h.regs r v hl
    refine ⟨hb, hn, ?_⟩
    rw [IRState.setVReg_ne _ d r _ hne]
    cases v with
    | buf k => cases hk
    | num n => exact he
    | reg s => exact absurd rfl (hn s)
  unfold Facts.alloc
  dsimp only
  split
  next hn =>
    obtain ⟨lo, hi⟩ := hA hn.1
    refine ⟨allocPtr ir.mem size, Or.inr ⟨lo, hi⟩, by omega, hn.2, fun r v hl => ?_, fun _ _ hl => nomatch hl⟩
    rcases List.mem_cons.mp hl with e | hl
    · cases e
      refine ⟨by decide, (fun _ => Val.noConfusion), ?_⟩
      change ((_ : IRState).setVReg d _).vregs d = allocPtr ir.mem size + UInt64.ofNat 0
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte]
    · exact keep _ r v hl
  next =>
    exact ⟨0, Or.inl rfl, Nat.zero_le _, Nat.zero_le _, fun r v hl => keep _ r v hl, fun _ _ hl => nomatch hl⟩

private theorem ok_val {base : UInt64} {floor : Nat} {F : Facts} {ir : IRState} (h : Ok floor base F ir)
    (r : VReg) : ir.vregs r = (F.val r).eval ir base := by
  unfold Facts.val
  cases hl : F.regs.lookup r with
  | none => rfl
  | some v => exact (h.regs r v (mem_of_lookup hl)).2.2

private theorem ok_step {base : UInt64} {floor : Nat} {F : Facts} {s : Stmt} {ir ir' : IRState}
    (h : Ok floor base F ir) (he : evalIRStmt s ir = some ir')
    (hA : ∀ d size, s = .alloc d size → 0 ≤ size.toInt → floor ≤ (allocPtr ir.mem size).toNat ∧
      (allocPtr ir.mem size).toNat + size.toInt.toNat ≤ stackCell.toNat) :
    ∃ base', Ok floor base' (step F s) ir' := by
  cases s with
  | constImm d n =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨base, ok_set (d := d) (w := n) (u := .num n.toNat) h (fun _ _ => (UInt64.ofNat_toNat (x := n)).symm)⟩
  | mov d src =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨base, ok_set h (fun _ _ => ok_val h src)⟩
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
      next v hSrc =>
        split
        next =>
          refine ⟨base, ok_set h (fun _ hn => ?_)⟩
          have hImm : evalBinImm .add64 (ir.vregs src) imm = ir.vregs src + signExt32 imm := rfl
          obtain ⟨_, hreg, he⟩ := h.regs src v (mem_of_lookup hSrc)
          rw [hImm, he]
          cases v with
          | reg r => exact absurd rfl (hreg r)
          | _ => simp only [Val.eval, Val.add, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
        next => exact ⟨base, ok_kill h⟩
      next => exact ⟨base, ok_kill h⟩
    | _ => exact ⟨base, ok_kill h⟩
  | store sz b off val =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨base, ok_store h (fun _ => ok_val h val)⟩
  | storeImm sz b off imm =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨base, ok_store h (fun _ => (UInt64.ofNat_toNat (x := signExt32 imm)).symm)⟩
  | storeStack _ _ _ | storeStackImm _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨base, ok_forget h⟩
  | alloc d size =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ok_alloc h (hA d size rfl)
  | constRodata _ _ | neg64 _ _ | cmp _ _ _ _ | load _ _ _ _ | loadStack _ _ _ | rodataLoad _ _ _ _ _
  | stackAddr _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact ⟨base, ok_kill h⟩
  | binOp _ _ _ _ =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    split at he
    · cases he
    simp only [Option.some.injEq] at he
    subst he
    exact ⟨base, ok_kill h⟩
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
    simp only [evalIRStmt] at he
    cases he

/-- A call leaves its result in `dst` and any memory. -/
private theorem ok_called {base : UInt64} {floor : Nat} {F : Facts} {ir : IRState} {dst : Option VReg}
    {rv : UInt64} {mem' : Memory} (h : Ok floor base F ir) :
    Ok floor base (match dst with | some d => { F.kill d with words := [] } | none => { F with words := [] })
      (retState ir dst rv mem') := by
  cases dst with
  | none => exact ok_forget h
  | some d =>
    exact ok_forget (mem' := mem') (ok_kill (d := d) (w := rv) h)

private theorem ok_tagWord {base a b : UInt64} {floor : Nat} {F : Facts} {ir : IRState} {t w : VReg}
    {mem' : Memory} (h : Ok floor base F ir) :
    Ok floor base { (F.kill t).kill w with words := [] } (((ir.setMem mem').setVReg t a).setVReg w b) := by
  have k := ok_kill (d := w) (w := b) (ok_kill (d := t) (w := a) h)
  have m := ok_forget (mem' := mem') k
  exact m

private theorem checkStmts_append {room : HostCall → VReg → Nat} {known : HostCall → VReg → Option Nat} :
    ∀ (pre suf : List Stmt) (F : Facts), checkStmts room known F (pre ++ suf) = true →
      checkStmts room known (pre.foldl step F) suf = true
  | [], _, _, h => h
  | s :: pre, suf, F, h => by
    simp only [List.cons_append, checkStmts, Bool.and_eq_true] at h
    exact checkStmts_append pre suf (step F s) h.2

private def LocOk (floor : Nat) (f : Func) (ir : IRState) : Location → Prop
  | .block _ => True
  | .stmts ss => ∃ b ∈ f.blocks.toList, ∃ pre, b.stmts.toList = pre ++ ss ∧
      ∃ base, Ok floor base (pre.foldl step ⟨[], [], 0⟩) ir

private theorem findHelper_mem {hs : List Func} {name : String} {h : Func} (found : findHelper? hs name = some h) :
    h ∈ hs := by
  unfold findHelper? at found
  exact List.mem_of_find?_eq_some found

private theorem reach_inv {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input} {floor : Nat}
    {f fc d saved D loc ir env} (hA : AllocInside p ec hs x floor)
    (hr : ReachD p ec hs x f fc d saved D loc ir env) :
    f ∈ p.entry :: p.helpers.toList ∧ LocOk floor f ir loc := by
  induction hr with
  | entry => exact ⟨List.mem_cons_self, trivial⟩
  | body _ hFind ih =>
    refine ⟨ih.1, _, List.mem_of_find?_eq_some hFind, [], rfl, 0, Or.inl rfl, Nat.zero_le _, Nat.zero_le _,
      (fun _ _ hl => nomatch hl), fun _ _ hl => nomatch hl⟩
  | @plain _ _ _ _ _ s _ _ _ _ hPrev hEval ih =>
    obtain ⟨hf, b, hb, pre, hEq, base, hOk⟩ := ih
    refine ⟨hf, b, hb, pre ++ [s], by simp [hEq], ?_⟩
    rw [List.foldl_append]
    exact ok_step hOk hEval (fun d size e => by
      subst e
      exact hA _ _ _ _ _ _ _ _ _ _ hPrev)
  | @syscall _ _ _ _ _ dst sym args _ _ _ _ _ _ _ _ ih =>
    obtain ⟨hf, b, hb, pre, hEq, base, hOk⟩ := ih
    refine ⟨hf, b, hb, pre ++ [.syscall dst sym args], by simp [hEq], base, ?_⟩
    rw [List.foldl_append]
    exact ok_called hOk
  | callee _ hFind _ _ _ _ => exact ⟨List.mem_cons_of_mem _ (findHelper_mem hFind), trivial⟩
  | calleeTagWord _ hFind _ _ _ _ => exact ⟨List.mem_cons_of_mem _ (findHelper_mem hFind), trivial⟩
  | @resume _ _ _ _ _ dst name args _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨hf, b, hb, pre, hEq, base, hOk⟩ := ih
    refine ⟨hf, b, hb, pre ++ [.call dst name args], by simp [hEq], base, ?_⟩
    rw [List.foldl_append]
    exact ok_called hOk
  | @resumeTagWord _ _ _ _ _ t w name args _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨hf, b, hb, pre, hEq, base, hOk⟩ := ih
    refine ⟨hf, b, hb, pre ++ [.callTagWord t w name args], by simp [hEq], base, ?_⟩
    rw [List.foldl_append]
    exact ok_tagWord hOk
  | jump _ _ _ _ _ _ ih => exact ⟨ih.1, trivial⟩

private theorem check_at {room : HostCall → VReg → Nat} {known : HostCall → VReg → Option Nat} {F : Facts}
    {dst : Option VReg} {sym : String} {args : Array VReg} {ss : List Stmt}
    (h : checkStmts room known F (.syscall dst sym args :: ss) = true) (hs : isPdaSym sym = true) :
    checkCall (room (dst, sym, args)) (known (dst, sym, args)) F (sym == "sol_try_find_program_address") args
      = true := by
  simp only [checkStmts, Bool.and_eq_true, hs, ite_true] at h
  exact h.1

private theorem memReadBytes_eq {m1 m2 : Memory} :
    ∀ (n : Nat) (a : UInt64), (∀ i < n, m1 (a + UInt64.ofNat i) = m2 (a + UInt64.ofNat i)) →
      memReadBytes m1 a n = memReadBytes m2 a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [memReadBytes]
    have h0 := h 0 (Nat.succ_pos _)
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
    rw [h0, memReadBytes_eq n (a + 1) fun i hi => ?_]
    have := h (i + 1) (Nat.succ_lt_succ hi)
    rwa [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat i), ← UInt64.add_assoc] at this

/-- Where a private byte can be: below the buffers, or between the stack cell and the input. -/
def Apart (floor : Nat) (a : UInt64) : Prop :=
  a.toNat < floor ∨ stackCell.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat

/-- What the spill check says of the registers that point into the input. -/
private abbrev RoomHolds (room : VReg → Nat) (ir : IRState) : Prop :=
  ∀ r, 0 < room r → ACC_MEM_LO.toNat ≤ (ir.vregs r).toNat ∧ (ir.vregs r).toNat + room r ≤ 2 ^ 64

/-- Where the bytes of a value can be: in the buffer or in the input. -/
private theorem clear_bytes {base : UInt64} {floor : Nat} {F : Facts} {ir : IRState} {v : Val} {n : Nat}
    {room : VReg → Nat} {priv : Ptr → Prop} (hF : floor ≤ ACC_MEM_LO.toNat) (hPriv : ∀ a, priv a → Apart floor a)
    (hRoom : RoomHolds room ir) (h : Ok floor base F ir) (hc : F.clear room v n = true) :
    (v.eval ir base).toNat + n ≤ 2 ^ 64 ∧ ∀ i < n, ¬ priv (v.eval ir base + UInt64.ofNat i) := by
  have hC := cell_toNat
  have hA := acc_toNat
  have hM : maxOff = 2 ^ 20 := rfl
  have hsm := h.small
  have hi := h.inside
  cases v with
  | num k => cases hc
  | buf j =>
    simp only [Facts.clear, decide_eq_true_eq] at hc
    rcases h.buffer with h0 | ⟨lo, top⟩
    · have hj : j = 0 := by omega
      have hn : n = 0 := by omega
      subst hj hn
      exact ⟨Nat.le_of_lt (Val.eval ir base (.buf 0)).toNat_lt, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · have e : (Val.eval ir base (.buf j)).toNat = base.toNat + j := add_toNat (by omega)
      refine ⟨by omega, fun i hil bad => ?_⟩
      have := hPriv _ bad
      unfold Apart at this
      rw [add_toNat (a := Val.eval ir base (.buf j)) (by omega), e] at this
      omega
  | reg r =>
    simp only [Facts.clear, decide_eq_true_eq] at hc
    obtain ⟨lo, top⟩ := hRoom r hc.1
    change (ir.vregs r).toNat + n ≤ 2 ^ 64 ∧ ∀ i < n, ¬ priv (ir.vregs r + UInt64.ofNat i)
    refine ⟨by omega, fun i hil bad => ?_⟩
    have := hPriv _ bad
    unfold Apart at this
    rw [add_toNat (a := ir.vregs r) (by omega)] at this
    omega

/-- What the spill check says of the registers that are constants. -/
private abbrev ConstHolds (known : VReg → Option Nat) (ir : IRState) : Prop :=
  ∀ r n, known r = some n → (ir.vregs r).toNat = n

private theorem number_sound {known : VReg → Option Nat} {ir : IRState} {base : UInt64} {v : Val} {n : Nat}
    (hConst : ConstHolds known ir) (hb : v.bounded = true) (h : v.number known = some n) :
    v.eval ir base = UInt64.ofNat n ∧ (UInt64.ofNat n).toNat = n := by
  cases v with
  | buf k => cases h
  | num m =>
    obtain rfl := Option.some.inj h
    have : m ≤ maxOff := by simpa [Val.bounded] using hb
    have hM : maxOff = 2 ^ 20 := rfl
    exact ⟨rfl, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]⟩
  | reg r =>
    obtain rfl := hConst r n h
    exact ⟨UInt64.ofNat_toNat.symm, by rw [UInt64.ofNat_toNat]⟩

private theorem seeds_eq {base : UInt64} {floor : Nat} {F : Facts} {ir : IRState} {priv : Ptr → Prop}
    {machMem : Memory} {room : VReg → Nat} {known : VReg → Option Nat} (hF : floor ≤ ACC_MEM_LO.toNat)
    (hPriv : ∀ a, priv a → Apart floor a) (hRoom : RoomHolds room ir) (hConst : ConstHolds known ir)
    (h : Ok floor base F ir) (agree : ∀ a, ¬ priv a → ir.mem a = machMem a) :
    ∀ (len d : Nat), d + 16 * len ≤ F.size → (∀ i < len, F.seedOk room known (d + 16 * i) = true) →
      decodeSignerSeedGroup ir.mem (base + UInt64.ofNat d) len =
        decodeSignerSeedGroup machMem (base + UInt64.ofNat d) len
  | 0, _, _, _ => rfl
  | len + 1, d, hb, hs => by
    have h0 := hs 0 (Nat.succ_pos _)
    rw [Nat.mul_zero, Nat.add_zero] at h0
    unfold Facts.seedOk at h0
    split at h0
    next p n hp hnum =>
      obtain ⟨c, hn, hc⟩ := Option.bind_eq_some_iff.mp hnum
      have wp := h.words _ _ (mem_of_lookup hp)
      have wn := h.words _ _ (mem_of_lookup hn)
      have bytes : ∀ k, k + 8 ≤ F.size → memReadU64 machMem (base + UInt64.ofNat k) =
          memReadU64 ir.mem (base + UInt64.ofNat k) := by
        intro k hk
        have hsm := h.small
        have hi := h.inside
        have hC := cell_toNat
        have hM : maxOff = 2 ^ 20 := rfl
        have lo : floor ≤ base.toNat ∧ base.toNat + F.size ≤ stackCell.toNat := by
          rcases h.buffer with h0 | h1
          · omega
          · exact h1
        have hkn : (base + UInt64.ofNat k).toNat = base.toNat + k := add_toNat (by omega)
        change SvmState.readU64 { mem := machMem } _ = SvmState.readU64 { mem := ir.mem } _
        refine readU64_of_mem_eq (s1 := { mem := machMem }) (s2 := { mem := ir.mem }) (by omega) fun x h1 h2 => ?_
        exact (agree x fun bad => by have := hPriv x bad; unfold Apart at this; omega).symm
      have rp : memReadU64 ir.mem (base + UInt64.ofNat d) = p.eval ir base := wp.2.2
      have number := number_sound (base := base) hConst wn.2.1 hc
      have rn : memReadU64 ir.mem (base + UInt64.ofNat d + 8) = UInt64.ofNat n := by
        have := wn.2.2
        rw [UInt64.ofNat_add, ← UInt64.add_assoc] at this
        exact this.trans number.1
      have mp : memReadU64 machMem (base + UInt64.ofNat d) = p.eval ir base :=
        (bytes d wp.1).trans rp
      have mn : memReadU64 machMem (base + UInt64.ofNat d + 8) = UInt64.ofNat n := by
        have := bytes (d + 8) wn.1
        rw [UInt64.ofNat_add, ← UInt64.add_assoc] at this
        exact this.trans rn
      have hNum : (UInt64.ofNat n).toNat = n := number.2
      have slice := clear_bytes hF hPriv hRoom h h0
      have same : memReadBytes ir.mem (p.eval ir base) n = memReadBytes machMem (p.eval ir base) n :=
        memReadBytes_eq n _ fun i hi => agree _ (slice.2 i hi)
      have next : base + UInt64.ofNat d + 16 = base + UInt64.ofNat (d + 16) := by
        rw [UInt64.ofNat_add, ← UInt64.add_assoc]
        rfl
      have tail := seeds_eq hF hPriv hRoom hConst h agree len (d + 16) (by omega) fun i hi => by
        have := hs (i + 1) (Nat.succ_lt_succ hi)
        rwa [show d + 16 * (i + 1) = d + 16 + 16 * i by omega] at this
      simp only [decodeSignerSeedGroup, rp, rn, mp, mn, next, tail, hNum, same]
    next => cases h0

/-- What a call of the two needs of the run, from the facts at the call. -/
private theorem safe_of_call {base : UInt64} {floor : Nat} {F : Facts} {ir : IRState} {priv D active : Ptr → Prop}
    {sym : String} {args : Array VReg} {env : Host} {machMem : Memory} {room : VReg → Nat}
    {known : VReg → Option Nat} (hF : floor ≤ ACC_MEM_LO.toNat) (hPriv : ∀ a, priv a → Apart floor a)
    (hRoom : RoomHolds room ir) (hConst : ConstHolds known ir)
    (h : Ok floor base F ir) (hs : isPdaSym sym = true)
    (hc : checkCall room known F (sym == "sol_try_find_program_address") args = true)
    (hA : ∀ a, active a → D a) (hD : ∀ a, D a → priv a) (agree : MemAgreeOutside D ir.mem machMem) :
    SyscallArgsSafe D active priv sym (evalCallArgs ir args) env ir.mem machMem := by
  have outD : ∀ a, ¬ priv a → ¬ D a := fun a n d => n (hD a d)
  have outA : ∀ a, ¬ priv a → ¬ active a := fun a n d => n (hD a (hA a d))
  have eq : ∀ a, ¬ priv a → ir.mem a = machMem a := fun a n => agree a (outD a n)
  unfold checkCall at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hSeeds, hProg⟩, hAddr⟩, hBump⟩ := hc
  have arg : ∀ (i : Nat) (v : Val), (args[i]?.bind fun r => F.regs.lookup r) = some v →
      (if h : i < args.size then ir.vregs args[i] else 0) = v.eval ir base := by
    intro i v hl
    obtain ⟨r, hr, hv⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hr
    rw [dite_eq_left hlt]
    exact (h.regs _ _ (mem_of_lookup hv)).2.2
  have span : ∀ (v : Val) (n : Nat), F.clear room v n = true →
      (v.eval ir base).toNat + n ≤ 2 ^ 64 ∧ BufferSeparated (v.eval ir base) n active := by
    intro v n hv
    obtain ⟨le, away⟩ := clear_bytes hF hPriv hRoom h hv
    refine ⟨le, fun a inside => outA a fun bad => ?_⟩
    have lo := inside.1
    have hi := inside.2
    have e : v.eval ir base + UInt64.ofNat (a.toNat - (v.eval ir base).toNat) = a := by
      have := a.toNat_lt
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt
        (show a.toNat - (v.eval ir base).toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact away (a.toNat - (v.eval ir base).toNat) (by omega) (e.symm ▸ bad)
  have inBuf : ∀ (i n : Nat), F.inBuf args[i]? n = true →
      ((if h : i < args.size then ir.vregs args[i] else 0).toNat + n ≤ 2 ^ 64 ∧
        BufferSeparated (if h : i < args.size then ir.vregs args[i] else 0) n active) := by
    intro i n hb
    unfold Facts.inBuf at hb
    split at hb
    next j hj =>
      rw [arg i _ hj]
      exact span (.buf j) n hb
    next => cases hb
  have visible : BytesVisible D (if h : 2 < args.size then ir.vregs args[2] else 0) 32 := by
    split at hProg
    next r hr =>
      obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hr
      rw [dite_eq_left hlt, ok_val h args[2]]
      obtain ⟨le, away⟩ := clear_bytes hF hPriv hRoom h hProg
      exact bytesVisible_of_bounds le fun i hi => outD _ (away i hi)
    next => cases hProg
  have seeds : decodeSignerSeedGroup ir.mem (if h : 0 < args.size then ir.vregs args[0] else 0)
        (if h : 1 < args.size then ir.vregs args[1] else 0).toNat =
      decodeSignerSeedGroup machMem (if h : 0 < args.size then ir.vregs args[0] else 0)
        (if h : 1 < args.size then ir.vregs args[1] else 0).toNat := by
    split at hSeeds
    next d len hd hlen =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hSeeds
      obtain ⟨r, hr, hnum⟩ := Option.bind_eq_some_iff.mp hlen
      obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hr
      have bounded : (F.val args[1]).bounded = true := by
        unfold Facts.val
        cases hl : F.regs.lookup args[1] with
        | none => rfl
        | some v => exact (h.regs _ v (mem_of_lookup hl)).1
      have number := number_sound (base := base) hConst bounded hnum
      rw [arg 0 _ hd, dite_eq_left hlt, ok_val h args[1], number.1, number.2]
      exact seeds_eq hF hPriv hRoom hConst h eq len d hSeeds.1.2 hSeeds.2
    next => cases hSeeds
  simp only [isPdaSym, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with rfl | rfl
  · exact fun _ => ⟨seeds, visible, fun _ => inBuf 3 32 hAddr⟩
  · simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at hBump
    refine fun _ => ⟨seeds, visible, (inBuf 3 32 hAddr).1, (inBuf 3 32 hAddr).2, fun bad => ?_⟩
    obtain ⟨_, away⟩ := inBuf 4 1 hBump
    exact away _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩ bad

/-- A program that passes `checkPdaArgs` gives the runtime, at each program-address call that a run reaches, what
the call's contract asks: the same seeds in both memories, a visible program id, and the results away from the
spill slots. `hRoom` is what the spill check knows at this call. -/
theorem pdaArgs_safe {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input} {floor : Nat}
    {sites : List (HostCall × SpillEnv)} {priv D D0 : Ptr → Prop} {f fc d saved dst sym args ss ir env machMem}
    (hC : checkPdaArgs sites p = true) (hF : floor ≤ ACC_MEM_LO.toNat)
    (hA : AllocInside p ec hs x floor) (hPriv : ∀ a, priv a → Apart floor a)
    (hr : ReachD p ec hs x f fc d saved D0 (.stmts (.syscall dst sym args :: ss)) ir env)
    (hRoom : ∀ r, 0 < siteRoom sites (dst, sym, args) r →
      ACC_MEM_LO.toNat ≤ (ir.vregs r).toNat ∧ (ir.vregs r).toNat + siteRoom sites (dst, sym, args) r ≤ 2 ^ 64)
    (hConst : ∀ r n, siteConst sites (dst, sym, args) r = some n → (ir.vregs r).toNat = n)
    (hSym : isPdaSym sym = true)
    (hActive : ∀ a, ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved a → D a) (hD : ∀ a, D a → priv a)
    (agree : MemAgreeOutside D ir.mem machMem) :
    SyscallArgsSafe D (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved) priv sym (evalCallArgs ir args) env
      ir.mem machMem := by
  obtain ⟨hf, b, hb, pre, hEq, base, hOk⟩ := reach_inv hA hr
  have hChk : checkStmts (siteRoom sites) (siteConst sites) ⟨[], [], 0⟩ b.stmts.toList = true := by
    unfold checkPdaArgs at hC
    exact List.all_eq_true.mp (List.all_eq_true.mp hC f hf) b hb
  rw [hEq] at hChk
  exact safe_of_call hF hPriv hRoom hConst hOk hSym (check_at (checkStmts_append _ _ _ hChk) hSym) hActive hD agree

/-- The spill check of a program with `alloc` gives what `pdaArgs_safe` needs of the run. -/
theorem pdaArgs_safe_of_spill {fcert : FrameLayoutCert} {scert : SpillProgCert} {p : Program} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hC : checkPdaArgs (spillSites fcert ec hs x.initStackSp.toNat scert p isPdaSym) p = true)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillTransfer.SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (hAlloc : scert.allocLo.isSome = true)
    {priv D D0 : Ptr → Prop} {f fc d saved dst sym args ss ir env machMem}
    (hr : ReachD p ec hs x f fc d saved D0 (.stmts (.syscall dst sym args :: ss)) ir env)
    (hSym : isPdaSym sym = true)
    (hActive : ∀ a, ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved a → D a)
    (hD : ∀ a, D a → priv a)
    (hPriv : ∀ a, priv a → x.privateRegion a ∨ stackCell.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat)
    (agree : MemAgreeOutside D ir.mem machMem) :
    SyscallArgsSafe D (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved) priv sym
      (evalCallArgs ir args) env ir.mem machMem := by
  obtain ⟨top, below, inside⟩ := reach_alloc_inside walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero
    hAlloc
  have hA := acc_toNat
  have hCell := cell_toNat
  exact pdaArgs_safe hC (floor := AllocBound.frameTop fcert.maxDepth) (by omega)
    (fun f fc d saved D dst size ss ir env hr _ => inside f fc d saved D dst size ss ir env hr)
    (fun a h => (hPriv a h).elim (fun h => Or.inl (below a (hPrivEq ▸ h))) Or.inr) hr
    (fun r => (reach_site_facts walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero hr hSym r).1)
    (fun r => (reach_site_facts walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero hr hSym r).2)
    hSym hActive hD agree

end LeanSVM.Compiler.PdaWitness

open Lean Elab Command in
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.PdaWitness."

namespace LeanSVM.Compiler.PdaWitness.Probe
open LeanSVM SBPF Compiler

/-- One descriptor at `buffer + 0` whose pointer comes from `first`, then the call. The entry parameter is the
program id. -/
private def call (first : Stmt) : Program :=
  { entry :=
      { name := "probe", params := #[0],
        blocks := #[{ id := 0, params := #[], stmts := #[.alloc 1 64, first, .store .b8 1 0 2, .constImm 3 4,
          .store .b8 1 8 3, .constImm 4 1, .binImm .add64 5 1 16,
          .syscall (some 6) "sol_create_program_address" #[1, 4, 0, 5]], term := .ret 6 }] },
    helpers := #[], rodata := .empty }

/-- The sites when the certificate knows registers 0 and 2 as input pointers. -/
private def known : List (SpillReachability.HostCall × SpillTransfer.SpillEnv) :=
  [((some 6, "sol_create_program_address", #[1, 4, 0, 5]),
    { entries := [(0, .inputPtr 16 16), (2, .inputPtr 8 8)] })]

-- the input is a seed, and a seed in the buffer
#guard checkPdaArgs known (call (.mov 7 0)) = true
#guard checkPdaArgs known (call (.binImm .add64 2 1 32)) = true
-- a pointer loaded from memory or from the stack needs the certificate to know it
#guard checkPdaArgs [((some 6, "sol_create_program_address", #[1, 4, 0, 5]), { entries := [(0, .inputPtr 16 16)] })]
  (call (.load .b8 2 0 8)) = false
#guard checkPdaArgs [] (call (.binImm .add64 2 1 32)) = false
-- a seed length that only the certificate knows to be a constant
private def counted : Program :=
  let p := call (.mov 7 0)
  { p with entry := { p.entry with blocks := p.entry.blocks.map fun b =>
      { b with stmts := b.stmts.map fun | .constImm 3 _ => .mov 3 9 | s => s } } }
#guard checkPdaArgs (known.map fun (c, e) => (c, { e with entries := (3, .const 4) :: e.entries })) counted = true
#guard checkPdaArgs known counted = false

end LeanSVM.Compiler.PdaWitness.Probe
