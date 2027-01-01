/-
  The replay with the stack cell (lean-svm#173).

  The cell is the last word of the VM's stack region, far above the 64 call frames. The VM zeroes the region when an
  instruction starts (`RuntimeInputContract.stackZero`, tested in `svm-runner/tests/stack_region.rs`), so no program
  code has to set it. Nothing else may touch it: `checkCellNode` here, and `CellClean` for the run, keep every other
  statement and syscall off its bytes.

  `Stmt.alloc` keeps the bytes taken in the eight bytes at `stackCell`; the source keeps them in `host.stackSp`.
  Everywhere else the two memories agree. A node that allocates nothing is simulated on the source state whose cell
  holds the IR's count: the two memories are then equal, and the relation after the node shows that the cell is
  unchanged.
-/
import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Compiler.LowerFactsReplay
import LeanSVM.Compiler.LowerRefusal

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerStackCell

open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics LowerProofs LowerCertificate
open LowerIRBridge ProgramRefinement LowerValue Proofs CompileProofs LowerABIEndToEnd LowerRefusal
open LowerStackAlloc LowerStackAlloc.Cursor LowerEffects LowerRegFacts LowerNarrowMask LowerEndToEnd
open LeanSVM.Compiler.LowerScratchObs LeanSVM.Compiler.LowerFactsReplay

/-- Check a standalone syscall node under ABI frames. Its soundness takes the syscall's
    `SyscallRespectsPrivate` framing as a premise, whatever the symbol. -/
def checkSafeSyscallABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  OrdinaryLift.Effects.checkSyscall ctx n && match n.srcCode with
  | .letBind _ (.externCall sym _) _ =>
    sym == "sol_get_clock_sysvar" || sym == "sol_get_rent_sysvar" || sym == "sol_log_64_" ||
      sym == "sol_create_program_address" || sym == "sol_try_find_program_address" ||
      sym == "sol_invoke_signed_c" || sym == "sol_set_return_data" || sym == "sol_memset_" ||
      sym == "sol_memcpy_" || sym == "sol_memcmp_" || sym == "sol_log_compute_units_" ||
      sym == "sol_get_return_data" || sym == "sol_sha256" || sym == "sol_keccak256" ||
      sym == "sol_blake3" || sym == "sol_secp256k1_recover"
  | _ => false

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

theorem matches_regs_eq {a b : IRState} (h : a.vregs = b.vregs) (rep : VarRep) :
    ∀ v, rep.Matches a v → rep.Matches b v := by
  induction rep using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList a rs vs → VarRep.MatchesList b rs vs)
  case unitAny =>
    intro v hv
    exact hv
  case joinedStruct tag okRep errReg ih =>
    intro v hv
    by_cases hz : a.vregs tag = 0
    · simp only [VarRep.Matches, ← h, hz, ite_true] at hv ⊢
      obtain ⟨p, hp, hm⟩ := hv
      exact ⟨p, hp, ih p hm⟩
    · simpa only [VarRep.Matches, ← h, hz, ite_false] using hv
  all_goals intros
  all_goals rename_i v hv
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList]

theorem jp_regs_eq {ctx jm js a b} (h : a.vregs = b.vregs) (hj : JpEnvRel ctx jm js a) :
    JpEnvRel ctx jm js b := by
  induction hj with
  | mk hv hj ih =>
    refine .mk ?_ (fun q hq jp n hf hn => ih q hq jp n hf hn h)
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hlive, hm⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, hlive, ?_⟩
    intro p hpm hnot
    obtain ⟨v, he, hv⟩ := hm p hpm hnot
    exact ⟨v, he, matches_regs_eq h p.2 v hv⟩

/-- The eight bytes of the stack cell. -/
def CellByte (A : Bool) (a : UInt64) : Prop := A = true ∧ stackCell.toNat ≤ a.toNat ∧ a.toNat < stackCell.toNat + 8

instance (A : Bool) : DecidablePred (CellByte A) := fun a => by unfold CellByte; infer_instance

def cellPriv (A : Bool) (_ : Input) (a : Ptr) : Prop := CellByte A a

/-- The cell lies below the accounts, so no account byte is private. -/
theorem cellPriv_below_acc {A : Bool} {x : Input} {a : Ptr} (h : cellPriv A x a) : a.toNat < ACC_MEM_LO.toNat := by
  have cell : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  exact Nat.lt_of_lt_of_le h.2.2 cell

/-- A runtime input starts the model's stack at the cell. -/
theorem stackStart_of {x : Input} {s : SvmState} (host : x.hostState = s.toMeta) (top : s.stackSp = STACK_MEM_HI) :
    x.hostState.stackSp = stackCell :=
  (congrArg (·.stackSp) host).trans (top.trans (show STACK_MEM_HI = stackCell from rfl))

/-- `m` with the cell bytes of `c`. -/
def patch (A : Bool) (c m : UInt64 → UInt8) : UInt64 → UInt8 := fun a => if CellByte A a then c a else m a

theorem patch_agrees (A : Bool) (c m : UInt64 → UInt8) : MemAgreeOutside (CellByte A) (patch A c m) m := by
  intro a ha
  simp only [patch, ite_eq_right ha]

theorem patch_eq (A : Bool) {c m : UInt64 → UInt8} (h : MemAgreeOutside (CellByte A) m c) : patch A c m = c := by
  funext a
  by_cases ha : CellByte A a
  · simp only [patch, ite_eq_left ha]
  · simp only [patch, ite_eq_right ha]; exact h a ha

/-- A source state with the cell bytes of `c`. -/
def patchState (A : Bool) (c : UInt64 → UInt8) : MonoState → MonoState
  | .running code env k mc => .running code env k { mc with mem := patch A c mc.mem }
  | .halted y => .halted { y with finalMem := patch A c y.finalMem }
  | .trapped => .trapped

/-! ## 1. A source step does not depend on the cell -/

/-- The operand a load or store op takes as its address stays off the cell. -/
def AccessMisses (A : Bool) (env : MonoEnv) : MonoRhs → Prop
  | .app fn args => ∀ w, loadOps.lookup fn = some w ∨ storeOps.lookup fn = some w →
      ∀ addr, args.head?.bind (evalAtom env) = some (.scalar addr) →
        ∀ i < memSizeNat w, ¬ CellByte A (addr + UInt64.ofNat i)
  | _ => True

/-- The syscall gives the same answer when the cell holds the bytes of `c`, and writes no cell byte. -/
def SyscallMisses (A : Bool) (c : UInt64 → UInt8) (env : MonoEnv) (mc : MonoMach) : MonoRhs → Prop
  | .externCall sym args => ∀ xs t rv mem' host', evalAtoms env args = some xs → sysArgs xs = some t →
      solanaSyscallSem.call sym t mc.mem mc.host = some (rv, mem', host') →
      solanaSyscallSem.call sym t (patch A c mc.mem) mc.host = some (rv, patch A c mem', host')
  | _ => True

private theorem evalAtom_scalar_head {env : MonoEnv} {args : List MonoAtom} {a : UInt64} {xs rest : List MonoVal}
    (h : evalAtoms env args = some xs) (hx : xs = .scalar a :: rest) :
    args.head?.bind (evalAtom env) = some (.scalar a) := by
  cases args with
  | nil => simp [evalAtoms] at h; subst h; cases hx
  | cons p ps =>
    subst hx
    simp only [evalAtoms] at h
    cases hp : evalAtom env p with
    | none => simp [hp] at h
    | some v =>
      cases hps : evalAtoms env ps with
      | none => simp [hp, hps] at h
      | some vs =>
        simp [hp, hps] at h
        simp [hp, h.1]

private theorem rtArgs_head {n : Nat} {xs ys : List MonoVal} {a : MonoVal} {zs : List MonoVal}
    (h : rtArgs n xs = some ys) (hy : ys = a :: zs) : ∃ rest, xs = a :: rest := by
  unfold rtArgs at h
  split at h
  · injection h with h
    subst h
    cases xs with
    | nil => simp at hy
    | cons x rest =>
      cases n with
      | zero => simp at hy
      | succ m =>
        simp only [List.take_succ_cons, List.cons.injEq] at hy
        exact ⟨rest, by rw [hy.1]⟩
  · cases h

private theorem evalMemPrim_patch (A : Bool) {ro : MonoRodata} {fn : Lean.Name} {xs : List MonoVal} {mc mc' : MonoMach}
    {v : MonoVal} (c : UInt64 → UInt8) (safe : fn ≠ `LeanSVM.rawStackAlloc)
    (miss : ∀ w, loadOps.lookup fn = some w ∨ storeOps.lookup fn = some w →
      ∀ addr rest, xs = .scalar addr :: rest → ∀ i < memSizeNat w, ¬ CellByte A (addr + UInt64.ofNat i))
    (h : evalMemPrim ro fn xs mc = .val v mc') :
    evalMemPrim ro fn xs { mc with mem := patch A c mc.mem } = .val v { mc' with mem := patch A c mc'.mem } := by
  unfold evalMemPrim at h ⊢
  cases hl : loadOps.lookup fn with
  | some sz =>
    simp only [hl] at h ⊢
    split at h
    next a hr =>
      cases h
      have off : ∀ i < memSizeNat sz, ¬ CellByte A (a + UInt64.ofNat i) := by
        obtain ⟨rest, hx⟩ := rtArgs_head hr rfl
        exact miss sz (.inl hl) a rest hx
      rw [loadBytes_eq_of_mem_agree (patch A c mc.mem) mc.mem a sz
        (fun i hi => patch_agrees A c mc.mem _ (off i hi))]
    next => cases h
  | none =>
    simp only [hl] at h ⊢
    cases hs : storeOps.lookup fn with
    | some sz =>
      simp only [hs] at h ⊢
      split at h
      next a b hr =>
        cases h
        have off : ∀ i < memSizeNat sz, ¬ CellByte A (a + UInt64.ofNat i) := by
          obtain ⟨rest, hx⟩ := rtArgs_head hr rfl
          exact miss sz (.inr hs) a rest hx
        have same : storeBytes (patch A c mc.mem) a sz b = patch A c (storeBytes mc.mem a sz b) := by
          funext q
          by_cases hq : CellByte A q
          · rw [storeBytes_eq_outside _ a sz b q (fun i hi e => off i hi (e ▸ hq))]
            simp only [patch, ite_eq_left hq]
          · rw [LowerMemory.store_agree (patch_agrees A c mc.mem) a sz b q hq]
            simp only [patch, ite_eq_right hq]
        simp only [same]
      next => cases h
    | none =>
      simp only [hs] at h ⊢
      cases hrd : rodataOps.lookup fn with
      | some sz =>
        simp only [hrd] at h ⊢
        split at h
        next =>
          split at h
          next => cases h; rfl
          next => cases h
        next => cases h
      | none =>
        simp only [hrd, show (fn == `LeanSVM.rawStackAlloc) = false by simpa using safe,
          Bool.false_eq_true, ite_false] at h
        cases h

private theorem evalPrim_patch (A : Bool) {ro : MonoRodata} {fn : Lean.Name} {xs : List MonoVal} {mc mc' : MonoMach}
    {v : MonoVal} (c : UInt64 → UInt8) (safe : fn ≠ `LeanSVM.rawStackAlloc)
    (miss : ∀ w, loadOps.lookup fn = some w ∨ storeOps.lookup fn = some w →
      ∀ addr rest, xs = .scalar addr :: rest → ∀ i < memSizeNat w, ¬ CellByte A (addr + UInt64.ofNat i))
    (h : evalPrim ro fn xs mc = .val v mc') :
    evalPrim ro fn xs { mc with mem := patch A c mc.mem } = .val v { mc' with mem := patch A c mc'.mem } := by
  unfold evalPrim at h ⊢
  repeat' split at h
  all_goals first
    | exact evalMemPrim_patch A c safe miss h
    | (cases h; simp only [*])
    | cases h

theorem evalRhs_patch (A : Bool) {m : MonoProgram} {ro : MonoRodata} {env : MonoEnv} {mc mc' : MonoMach} {rhs : MonoRhs}
    {v : MonoVal} (c : UInt64 → UInt8) (safe : SafeRhs rhs) (miss : AccessMisses A env rhs)
    (sys : SyscallMisses A c env mc rhs) (h : evalRhs m ro env mc rhs = .val v mc') :
    evalRhs m ro env { mc with mem := patch A c mc.mem } rhs = .val v { mc' with mem := patch A c mc'.mem } := by
  cases rhs with
  | atom a =>
    simp only [evalRhs] at h ⊢
    split at h
    · cases h; simp only [*]
    · cases h
  | ctor tag args =>
    simp only [evalRhs] at h ⊢
    split at h
    · cases h; simp only [*]
    · cases h
  | proj i src =>
    simp only [evalRhs] at h ⊢
    repeat' split at h
    all_goals first
      | (cases h; simp only [*])
      | cases h
  | app fn args =>
    simp only [evalRhs] at h ⊢
    cases ha : evalAtoms env args with
    | none => simp [ha] at h
    | some xs =>
      simp only [ha] at h ⊢
      cases hd : findDecl m fn with
      | some d =>
        simp only [hd] at h
        split at h
        · cases h
        · cases h
      | none =>
        simp only [hd] at h ⊢
        exact evalPrim_patch A c safe (fun w hw addr rest hx => miss w hw addr (evalAtom_scalar_head ha hx)) h
  | externCall sym args =>
    simp only [evalRhs] at h ⊢
    cases ha : evalAtoms env args with
    | none => simp [ha] at h
    | some xs =>
      simp only [ha] at h ⊢
      cases ht : sysArgs xs with
      | none => simp [ht] at h
      | some t =>
        simp only [ht] at h ⊢
        split at h
        next rv mem' host' hc =>
          cases h
          rw [sys xs t _ _ _ ha ht hc]
        next => cases h

theorem evalRhs_call_mem {m : MonoProgram} {ro : MonoRodata} {env e' : MonoEnv} {mc : MonoMach} {rhs : MonoRhs}
    {cb : MonoCode} (mem : UInt64 → UInt8) (h : evalRhs m ro env mc rhs = .call cb e') :
    evalRhs m ro env { mc with mem := mem } rhs = .call cb e' := by
  cases rhs with
  | atom a => simp only [evalRhs] at h; split at h <;> cases h
  | ctor tag args => simp only [evalRhs] at h; split at h <;> cases h
  | proj i src =>
    simp only [evalRhs] at h
    repeat' split at h
    all_goals cases h
  | app fn args =>
    simp only [evalRhs] at h ⊢
    cases ha : evalAtoms env args with
    | none => simp [ha] at h
    | some xs =>
      simp only [ha] at h ⊢
      cases hd : findDecl m fn with
      | some d =>
        simp only [hd] at h ⊢
        exact h
      | none =>
        simp only [hd] at h
        unfold evalPrim evalMemPrim at h
        repeat' split at h
        all_goals cases h
  | externCall sym args =>
    simp only [evalRhs] at h
    repeat' split at h
    all_goals cases h

/-- The conditions one source state puts on the cell. -/
def Misses (A : Bool) (c : UInt64 → UInt8) : MonoState → Prop
  | .running (.letBind _ rhs _) env _ mc => AccessMisses A env rhs ∧ SyscallMisses A c env mc rhs
  | _ => True

/-- A step that takes no buffer is the same step with the cell bytes replaced. -/
theorem step_patch (A : Bool) {m : MonoProgram} {ro : MonoRodata} {code : MonoCode} {env : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {t : MonoState} (c : UInt64 → UInt8) (safe : SafeCode code)
    (miss : Misses A c (.running code env k mc)) (live : t ≠ .trapped)
    (h : MonoStep m ro (.running code env k mc) t) :
    MonoStep m ro (.running code env k { mc with mem := patch A c mc.mem }) (patchState A c t) := by
  cases h with
  | letVal he => exact .letVal (evalRhs_patch A c safe miss.1 miss.2 he)
  | letCall he => exact .letCall (evalRhs_call_mem _ he)
  | letTrap _ => exact absurd rfl live
  | jpDef => exact .jpDef
  | jmp he => exact .jmp he
  | jmpTrap _ => exact absurd rfl live
  | casesTake he => exact .casesTake he
  | casesTrap _ => exact absurd rfl live
  | retTop he => exact .retTop he
  | retTopBad _ => exact absurd rfl live
  | retFrame he => exact .retFrame he
  | retFrameBad _ => exact absurd rfl live
  | _ => exact absurd rfl live

/-! ## 2. What the IR run says about the cell -/

/-- Every IR run from `first` reaches `c`, calls included. -/
inductive CursorReach (p : Program) (first : IRCursor) : IRCursor → Prop
  | first : CursorReach p first first
  | step {a b : IRCursor} : CursorReach p first a → IRStep p a b → CursorReach p first b
  | enter {c : IRCursor} {dst : Option VReg} {name : String} {args : Array VReg} {rest : List Stmt} {hf : Func}
      {blk : Block} : CursorReach p first c → c.stmts = .call dst name args :: rest →
      findHelper? p.helpers.toList name = some hf → findBlock? hf.blocks.toList 0 = some blk →
      CursorReach p first (calleeInit c hf blk args)
  | enterTagWord {c : IRCursor} {tag word : VReg} {name : String} {args : Array VReg} {rest : List Stmt} {hf : Func}
      {blk : Block} : CursorReach p first c → c.stmts = .callTagWord tag word name args :: rest →
      findHelper? p.helpers.toList name = some hf → findBlock? hf.blocks.toList 0 = some blk →
      CursorReach p first (calleeInit c hf blk args)

theorem CursorReach.segs {p : Program} {first a b : IRCursor} (h : CursorReach p first a)
    (s : IRSegs p a b) : CursorReach p first b :=
  match s with
  | .refl _ => h
  | .step st rest => CursorReach.segs (.step h st) rest

theorem CursorReach.of_good {p : Program} {first : IRCursor} :
    ∀ (cs : List IRCursor) (c : IRCursor), StackGood p (c :: cs) → IRSegs p first (bottom c cs) →
      CursorReach p first c
  | [], _, _, h => CursorReach.segs .first h
  | c1 :: cs, c, ⟨⟨stmt, _, _, _, _, _, hs, hcl, hh, _, hb, hseg⟩, hg⟩, h => by
    have r1 : CursorReach p first c1 := CursorReach.of_good cs c1 hg h
    refine CursorReach.segs ?_ hseg
    cases stmt
    all_goals simp only [LowerCertificate.callee?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hcl
    all_goals obtain ⟨rfl, rfl⟩ := hcl
    · exact .enter r1 hs hh hb
    · exact .enterTagWord r1 hs hh hb

theorem good_segs {p : Program} {s s' : List IRCursor} (h : StackSegs p s s') :
    ∀ first c cs c' cs', s = c :: cs → s' = c' :: cs' → StackGood p s → IRSegs p first (bottom c cs) →
      StackGood p s' ∧ IRSegs p first (bottom c' cs') := by
  induction h with
  | refl s =>
    intro first c cs c' cs' e e' hg hb
    rw [e] at e'
    cases e'
    exact ⟨hg, hb⟩
  | step st rest ih =>
    intro first c cs c' cs' e e' hg hb
    obtain ⟨d, ds, hm⟩ := st.right_cons
    obtain ⟨hg', hb'⟩ := st.good_bottom hg
    exact ih first d ds c' cs' hm e' hg' (hb.trans (hb' c cs d ds e hm))

/-- The instruction header and the info array of a call to another program miss the stack cell. Their addresses are
arguments of the call, so the static check knows them. -/
def CallHeaderOff (allocates : Bool) (a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  (∀ i < 40, ¬ CellByte allocates (a.1 + UInt64.ofNat i)) ∧
    ∀ i < 56 * a.2.2.1.toNat, ¬ CellByte allocates (a.2.1 + UInt64.ofNat i)

/-- No statement but `alloc`, and no syscall, touches the stack cell, at any cursor the run reaches. -/
structure CellClean (p : Program) (x : Input) : Prop where
  statements : p.allocates = true → ∀ blk c s rest, findBlock? p.entry.blocks.toList 0 = some blk →
    CursorReach p (initCursor p x blk) c → c.stmts = s :: rest → (∀ d n, s ≠ .alloc d n) →
    stmtMemDisjointFromSpills (CellByte p.allocates) c.st s
  syscalls : ∀ blk c dst sym args rest mem, findBlock? p.entry.blocks.toList 0 = some blk →
    CursorReach p (initCursor p x blk) c → c.stmts = .syscall dst sym args :: rest →
    MemAgreeOutside (CellByte p.allocates) c.st.mem mem → ∀ rv mem' env',
    solanaSyscallSem.call sym (evalCallArgs c.st args) mem c.env = some (rv, mem', env') →
    ∃ mem'', solanaSyscallSem.call sym (evalCallArgs c.st args) c.st.mem c.env = some (rv, mem'', env') ∧
      MemAgreeOutside (CellByte p.allocates) mem'' mem' ∧ ∀ a, CellByte p.allocates a → mem'' a = c.st.mem a
  /-- A host call refused with other bytes in the cell is refused here too. -/
  refusals : ∀ blk c dst sym args rest mem, findBlock? p.entry.blocks.toList 0 = some blk →
    CursorReach p (initCursor p x blk) c → c.stmts = .syscall dst sym args :: rest →
    MemAgreeOutside (CellByte p.allocates) c.st.mem mem →
    solanaSyscallSem.call sym (evalCallArgs c.st args) mem c.env = none →
    solanaSyscallSem.call sym (evalCallArgs c.st args) c.st.mem c.env = none
  headers : ∀ blk c dst args rest, findBlock? p.entry.blocks.toList 0 = some blk →
    CursorReach p (initCursor p x blk) c → c.stmts = .syscall dst "sol_invoke_signed_c" args :: rest →
    CallHeaderOff p.allocates (evalCallArgs c.st args)

/-- A program that does not allocate has no private cell. -/
theorem CellClean.of_no_alloc {p : Program} {x : Input} (h : p.allocates = false) : CellClean p x := by
  have empty : ∀ a, ¬ CellByte p.allocates a := fun a ha => by
    have := ha.1
    rw [h] at this
    cases this
  have same : ∀ {m m' : UInt64 → UInt8}, MemAgreeOutside (CellByte p.allocates) m m' → m' = m :=
    fun agree => funext fun a => (agree a (empty a)).symm
  refine ⟨fun on => (Bool.false_ne_true (h.symm.trans on)).elim,
    fun _ c _ _ _ _ _ _ _ _ agree rv mem' env' run => ?_, fun _ _ _ _ _ _ _ _ _ _ agree none_ => ?_,
    fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => empty _, fun _ _ => empty _⟩⟩
  · cases same agree
    exact ⟨mem', run, fun _ _ => rfl, fun a ha => (empty a ha).elim⟩
  · cases same agree
    exact none_

/-! ## 3. The node checks -/

/-- The register written by the `alloc` of a `rawStackAlloc` node, and the immediate it takes. -/
def allocStmt? (ctx : LowerCtx) (n : LowerNode) : Option (VReg × Int32) := do
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let .alloc r size :: _ := b.stmts.toList.drop n.irLoc.stmtIdx | none
  some (r, size)

/-- A `rawStackAlloc` node lowered to `alloc` with the aligned size. The facts are an argument so that they are
computed once. -/
def checkAllocCell (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode, n.succs, allocStmt? ctx n with
  | .letBind dst (.app fn [sizeAtom, stateAtom]) body, [j], some (r, size) =>
    match ctx.cert.nodes[j]?, allocSize? (atLoc ctx.target rf n.irLoc) n.varMap sizeAtom with
    | some s, some bytes =>
      pendingNotAt ctx n.kont.site n.irLoc &&
      decide (fn = `LeanSVM.rawStackAlloc ∧ findDecl ctx.source fn = none ∧ allocErased n.varMap stateAtom = true ∧
        s.srcCode = body ∧ signExt32 size = (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 ∧
        NodePreserves ctx n s dst ⟨0, 0, r, [], []⟩)
    | _, _ => false
  | _, _, _ => false

def isMemOp : MonoCode → Bool
  | .letBind _ (.app fn _) _ => (loadOps.lookup fn).isSome || (storeOps.lookup fn).isSome
  | _ => false

def isExtern : MonoCode → Bool
  | .letBind _ (.externCall _ _) _ => true
  | _ => false

/-- A node is either an `alloc`, or takes no buffer: then a load or store has the memory shape and a syscall the
syscall shape, which give the IR operands, and a checked simulation. `abi` is that last check, in one of its two
forms. -/
def checkCellNodeOf (abi : Bool) (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkAllocCell rf ctx n ||
    (decide (SafeCode n.srcCode) && (!isMemOp n.srcCode || LowerMemory.checkMemory ctx n) &&
      (!isExtern n.srcCode || OrdinaryLift.Effects.checkSyscall ctx n) &&
      (abi || checkSafeSyscallABI ctx n))

def checkCellNode (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  checkCellNodeOf (checkABICoreFactsCert rf nf ctx n) rf ctx n

/-- `checkCellNode` reading the per-program tables instead of scanning all nodes at each node. -/
def checkCellNodeWith (tbl : ABITables) (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  checkCellNodeOf (checkABICoreFactsCertWithTbl tbl rf nf ctx n) rf ctx n

/-- A certificate proves its tables field by field, each in a declaration of its own. -/
theorem ABITables.eq_of_fields {a b : ABITables} (modes : a.modes = b.modes)
    (scalarOk : a.scalarOk = b.scalarOk) (scalarOkBool : a.scalarOkBool = b.scalarOkBool)
    (scalarOkErased : a.scalarOkErased = b.scalarOkErased) (scalarOkUnit : a.scalarOkUnit = b.scalarOkUnit)
    (scalarOkUnitAny : a.scalarOkUnitAny = b.scalarOkUnitAny) (suspended : a.suspended = b.suspended)
    (badBodyNodes : a.badBodyNodes = b.badBodyNodes) : a = b := by
  cases a
  cases b
  simp_all

theorem checkCellNodeWith_build (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) :
    checkCellNodeWith (buildABITables ctx) rf nf ctx = checkCellNode rf nf ctx := by
  funext n
  simp only [checkCellNodeWith, checkCellNode, checkABICoreFactsCertWithTbl_build]

theorem all_checkCellNode_of_tables {rf : RegFactsCert} {nf : NarrowFactsCert} {ctx : LowerCtx}
    {tbl : ABITables} (built : buildABITables ctx = tbl) {nodes : List LowerNode}
    (h : nodes.all (checkCellNodeWith tbl rf nf ctx) = true) :
    nodes.all (checkCellNode rf nf ctx) = true := by
  subst built
  rwa [checkCellNodeWith_build] at h

def checkCellNodes (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) : Bool :=
  checkFunctionKinds ctx.target &&
    ctx.cert.nodes.toList.all (checkCellNode rf nf ctx)

/-- `checkCellNodes` as it runs: the tables are built once and not searched for again at each node. -/
def checkCellNodesFast (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) : Bool :=
  checkFunctionKinds ctx.target &&
    let tbl := buildABITables ctx
    ctx.cert.nodes.toList.all (checkCellNodeWith tbl rf nf ctx)

@[csimp] theorem checkCellNodes_eq_fast : checkCellNodes = checkCellNodesFast := by
  funext rf nf ctx
  simp only [checkCellNodes, checkCellNodesFast, checkCellNodeWith_build]

/-- The relation the certificate's facts give: the ABI frames, and the facts hold on the IR stack. -/
abbrev cellK (rf : RegFactsCert) (nf : NarrowFactsCert) : KontSpec :=
  withNarrowFactsCert nf (withRegFactsCert rf abiK)

/-- No memory is private: the memories of a patched source state and the IR are equal. -/
def noPriv (x : Input) : Input := { x with privateRegion := fun _ => False }

/-! ## 4. The IR run tells that a source step misses the cell -/

private theorem stmts_drop {ctx : LowerCtx} {n : LowerNode} {ic : IRCursor} {f : Func} {b blk : Block}
    (hf : n.irLoc.func? ctx.target = some f) (hb : findBlock? f.blocks.toList n.irLoc.blockId = some b)
    (hf' : n.irLoc.func? ctx.target = some ic.func) (hbid : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) : ic.stmts = b.stmts.toList.drop n.irLoc.stmtIdx := by
  cases hf.symm.trans hf'
  rw [hbid] at hblk
  cases hb.symm.trans hblk
  exact hs

/-- The operands of the node's IR statement give the source's address and arguments. -/
theorem misses_of_ir {K : KontSpec} {ctx : LowerCtx} {n : LowerNode} {ks : List CallFrameRel} {x x0 : Input}
    {blk0 : Block} {env : MonoEnv} {k : MonoKont} {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor}
    (hmem : (!isMemOp n.srcCode || LowerMemory.checkMemory ctx n) = true)
    (hext : (!isExtern n.srcCode || OrdinaryLift.Effects.checkSyscall ctx n) = true)
    (hr : StateRelWith K ctx n ks x0
      (.running n.srcCode env k ⟨patch ctx.target.allocates ic.st.mem mc.mem, ic.env⟩) ic cs)
    (entry : findBlock? ctx.target.entry.blocks.toList 0 = some blk0)
    (reached : CursorReach ctx.target (initCursor ctx.target x blk0) ic)
    (clean : CellClean ctx.target x) (agree : MemAgreeOutside (CellByte ctx.target.allocates) mc.mem ic.st.mem) :
    Misses ctx.target.allocates ic.st.mem (.running n.srcCode env k ⟨mc.mem, ic.env⟩) := by
  obtain ⟨_, _, _, _, hms, _, _, _, hf, hbid, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, _⟩ := hr
  cases hms
  cases hcode : n.srcCode with
  | letBind dst rhs body =>
    cases rhs with
    | app fn args =>
      refine ⟨fun w hw addr haddr i hi => ?_, trivial⟩
      have memop : LowerMemory.checkMemory ctx n = true := by
        have : isMemOp n.srcCode = true := by
          rw [hcode]; rcases hw with hw | hw <;> simp [isMemOp, hw]
        simpa [this] using hmem
      simp only [LowerMemory.checkMemory, Bool.and_eq_true, hcode] at memop
      obtain ⟨_, memop⟩ := memop
      split at memop
      next dst' fn' args' body' j a he hsucc ha =>
        cases he
        split at memop
        next => cases memop
        next s hs =>
          simp only [decide_eq_true_eq] at memop
          obtain ⟨hfn, _, hops, _⟩ := memop
          have width : w = a.width := by
            subst hfn
            rcases a with ⟨ld, wd, base, reg⟩
            cases ld <;> cases wd <;> rcases hw with hw | hw <;>
              first
                | exact Option.some.inj (hw.symm.trans (by rfl))
                | exact absurd (hw.symm.trans (show _ = none by rfl)) (by intro h; cases h)
          have base : args.head?.bind (evalAtom env) = some (.scalar (ic.st.vregs a.base)) := by
            rcases a with ⟨ld, wd, base, reg⟩
            simp only [LowerMemory.Access.operands] at hops
            split at hops
            all_goals try contradiction
            · exact LowerMemory.operand_value hv hops
            · exact LowerMemory.operand_value hv hops.1
            · exact LowerMemory.operand_value hv hops.1
            · exact LowerMemory.operand_value hv hops.1.1
          have addr_eq : addr = ic.st.vregs a.base := by
            rw [base] at haddr; injection haddr with h; injection h with h; exact h.symm
          by_cases on : ctx.target.allocates = true
          case neg => exact fun h => on h.1
          unfold LowerMemory.access? at ha
          cases hfun : n.irLoc.func? ctx.target with
          | none => simp [hfun] at ha
          | some f =>
            cases hfb : findBlock? f.blocks.toList n.irLoc.blockId with
            | none => simp [hfun, hfb] at ha
            | some b =>
              simp only [hfun, hfb, Bind.bind, Option.bind] at ha
              have here := stmts_drop hfun hfb hf hbid hblk hstmts
              split at ha
              next wd d p rest heq =>
                cases ha
                have miss := clean.statements on blk0 ic _ _ entry reached (here.trans heq) (fun _ _ => nofun)
                have this := miss i (by simpa only [width] using hi)
                rw [show signExt16 { toUInt16 := { toBitVec := 0#16 } } = 0 by rfl, UInt64.add_zero] at this
                rw [addr_eq]
                exact this
              next wd p v rest heq =>
                cases ha
                have miss := clean.statements on blk0 ic _ _ entry reached (here.trans heq) (fun _ _ => nofun)
                have this := miss i (by simpa only [width] using hi)
                rw [show signExt16 { toUInt16 := { toBitVec := 0#16 } } = 0 by rfl, UInt64.add_zero] at this
                rw [addr_eq]
                exact this
              next => cases ha
      next => cases memop
    | externCall sym args =>
      refine ⟨trivial, fun xs t rv mem' host' hxs ht hcall => ?_⟩
      have sys : OrdinaryLift.Effects.checkSyscall ctx n = true := by
        simpa [isExtern, hcode] using hext
      unfold OrdinaryLift.Effects.checkSyscall at sys
      simp only [Bool.and_eq_true, hcode] at sys
      obtain ⟨_, _, sys⟩ := sys
      split at sys
      next dst' sym' args' body' j d irSym rs he hsucc hsys =>
        cases he
        split at sys
        next => cases sys
        next s hs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at sys
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hsym⟩, _⟩, hargs⟩, _⟩, _⟩ := sys
          subst irSym
          obtain ⟨heval, hlen⟩ := OrdinaryLift.Effects.arguments_eval hv hargs
          unfold LowerEffects.syscall? at hsys
          cases hfun : n.irLoc.func? ctx.target with
          | none => simp [hfun] at hsys
          | some f =>
            cases hfb : findBlock? f.blocks.toList n.irLoc.blockId with
            | none => simp [hfun, hfb] at hsys
            | some b =>
              simp only [hfun, hfb, Bind.bind, Option.bind] at hsys
              have here := stmts_drop hfun hfb hf hbid hblk hstmts
              split at hsys
              next d' sym'' rs' rest heq =>
                cases hsys
                have hl : rs'.toList.length ≤ 5 := by omega
                cases heval.symm.trans hxs
                rw [OrdinaryLift.Effects.packed ic.st rs'.toList hl, Array.toArray_toList] at ht
                cases ht
                obtain ⟨mem'', hc, hag, hcell⟩ := clean.syscalls blk0 ic _ _ _ _ mc.mem entry reached
                  (here.trans heq) (fun a ha => (agree a ha).symm) rv mem' host' hcall
                have mem_eq : mem'' = patch ctx.target.allocates ic.st.mem mem' := by
                  funext a
                  by_cases ha : CellByte ctx.target.allocates a
                  · simp only [patch, ite_eq_left ha]; exact hcell a ha
                  · simp only [patch, ite_eq_right ha]; exact hag a ha
                show solanaSyscallSem.call sym _ (patch ctx.target.allocates ic.st.mem mc.mem) ic.env =
                  some (rv, patch ctx.target.allocates ic.st.mem mem', host')
                rw [patch_eq _ agree, ← mem_eq]
                exact hc
              next => cases hsys
      next => cases sys
    | atom a => exact ⟨trivial, trivial⟩
    | ctor t a => exact ⟨trivial, trivial⟩
    | proj i s => exact ⟨trivial, trivial⟩
  | _ => trivial

/-! ## 5. One node -/

/-- What holds at a node: the IR is related to the source state patched with the IR's cell, the two memories being
equal there, and the cell counts the bytes the source cursor has moved. -/
def NodeRel (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (x : Input) (n : LowerNode)
    (ks : List CallFrameRel) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor) : Prop :=
  ∃ env k mc, ms = .running n.srcCode env k mc ∧
    StateRelWith (cellK rf nf) ctx n ks (noPriv x)
      (.running n.srcCode env k ⟨patch ctx.target.allocates ic.st.mem mc.mem, ic.env⟩) ic cs ∧
    (ctx.target.allocates = true → loadBytes ic.st.mem stackCell .b8 = stackCell - mc.host.stackSp) ∧
    { mc.host with stackSp := ic.env.stackSp } = ic.env

def NodeStep (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (x : Input) (n : LowerNode) : Prop :=
  ∀ blk0 ks ms ic cs, findBlock? ctx.target.entry.blocks.toList 0 = some blk0 →
    CursorReach ctx.target (initCursor ctx.target x blk0) ic → NodeRel rf nf ctx x n ks ms ic cs →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        CursorObsEqOutside (cellPriv ctx.target.allocates) x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧ NodeRel rf nf ctx x n' ks' (.running code env k mc) ic' cs')

private theorem cell_bytes {A : Bool} (hA : A = true) : ∀ i < memSizeNat .b8, CellByte A (stackCell + UInt64.ofNat i) :=
  fun i hi => ⟨hA, (by decide : ∀ i < memSizeNat .b8, stackCell.toNat ≤ (stackCell + UInt64.ofNat i).toNat ∧
    (stackCell + UInt64.ofNat i).toNat < stackCell.toNat + 8) i hi⟩

theorem load_patch_cell {A : Bool} (hA : A = true) (c m : UInt64 → UInt8) :
    loadBytes (patch A c m) stackCell .b8 = loadBytes c stackCell .b8 :=
  loadBytes_eq_of_mem_agree _ _ _ _ fun i hi => by simp only [patch, ite_eq_left (cell_bytes hA i hi)]

theorem patch_agrees_of_rel {A : Bool} {c m : UInt64 → UInt8}
    (h : MemAgreeOutside (fun _ => False) (patch A c m) c) : MemAgreeOutside (CellByte A) m c := fun a ha => by
  have := h a (fun h => h)
  simpa only [patch, ite_eq_right ha] using this

theorem node_ordinary {rf : RegFactsCert} {nf : NarrowFactsCert} {ctx : LowerCtx} {x : Input} {n : LowerNode}
    (hsim : NodeSimulationWith (cellK rf nf) LowerEndToEnd.EmptyPrivate ctx n) (clean : CellClean ctx.target x)
    (safe : SafeCode n.srcCode) (hmem : (!isMemOp n.srcCode || LowerMemory.checkMemory ctx n) = true)
    (hext : (!isExtern n.srcCode || OrdinaryLift.Effects.checkSyscall ctx n) = true) : NodeStep rf nf ctx x n := by
  intro blk0 ks ms ic cs entry reached ⟨env, k, mc, hms, hr, cell, host⟩
  subst hms
  have agree : MemAgreeOutside (CellByte ctx.target.allocates) mc.mem ic.st.mem := by
    have ⟨_, _, _, _, eq, _, _, _, _, _, _, hm, _⟩ := hr
    cases eq
    exact patch_agrees_of_rel hm
  have miss : Misses ctx.target.allocates ic.st.mem (.running n.srcCode env k ⟨mc.mem, ic.env⟩) :=
    misses_of_ir hmem hext hr entry reached clean agree
  obtain ⟨hh, hnext⟩ := hsim ks (noPriv x) _ ic cs hr (fun _ h => h)
  have moved : ∀ t, t ≠ .trapped → MonoStep ctx.source ctx.rodata (.running n.srcCode env k mc) t →
      MonoStep ctx.source ctx.rodata (.running n.srcCode env k ⟨patch ctx.target.allocates ic.st.mem mc.mem, ic.env⟩)
        (patchState ctx.target.allocates ic.st.mem (rebaseState ic.env.stackSp t)) := by
    intro t live hs
    have based := step_rebase ic.env.stackSp safe hs
    have eq : rebaseMach ic.env.stackSp mc = ⟨mc.mem, ic.env⟩ := by
      show ({ mem := mc.mem, host := { mc.host with stackSp := ic.env.stackSp } } : MonoMach) = _
      rw [host]
    rw [eq] at based
    exact step_patch _ ic.st.mem safe miss (by cases t <;> first | exact absurd rfl live | nofun) based
  constructor
  · intro y hs
    obtain ⟨ic', z, segs, ret, obs⟩ := hh _ (moved (.halted y) nofun hs)
    refine ⟨ic', z, segs, ret, obs.1, congrArg (fun h : SvmMeta => { h with stackSp := 0 }) obs.2.1, ?_⟩
    intro a ha
    show y.finalMem a = z.finalMem a
    have : patch ctx.target.allocates ic.st.mem y.finalMem a = z.finalMem a := obs.2.2 a (fun h => h)
    simpa only [patch, ite_eq_right (show ¬CellByte ctx.target.allocates a from ha)] using this
  · intro code env' k' mc' hs
    obtain ⟨j, hj, n', ks', ic', cs', node, segs, hr'⟩ := hnext _ _ _ _ (moved (.running code env' k' mc') nofun hs)
    have sp : mc'.host.stackSp = mc.host.stackSp := by
      have same := step_rebase mc.host.stackSp safe hs
      have := monoStep_deterministic hs same
      injection this with _ _ _ h
      have := congrArg (fun m : MonoMach => m.host.stackSp) h
      exact this
    have ⟨_, _, _, _, eq, hc, _, _, _, _, _, hm, hh', _⟩ := hr'
    cases eq
    have mem' : ic'.st.mem = patch ctx.target.allocates ic.st.mem mc'.mem := funext fun a => (hm a (fun h => h)).symm
    have host' : ic'.env = { mc'.host with stackSp := ic.env.stackSp } := hh'
    have again : patch ctx.target.allocates ic'.st.mem mc'.mem = patch ctx.target.allocates ic.st.mem mc'.mem := by
      funext a
      rw [mem']
      simp only [patch]
      split <;> rfl
    have spE : ic'.env.stackSp = ic.env.stackSp := by rw [host']
    refine ⟨j, hj, n', ks', ic', cs', node, segs, env', k', mc', by rw [hc], ?_, ?_, ?_⟩
    · rw [again, host', ← hc]
      exact hr'
    · intro hA
      rw [mem', load_patch_cell hA, sp]
      exact cell hA
    · rw [spE, host']

private theorem alloc_unpack {ctx : LowerCtx} {n : LowerNode} (rf : RegFactsCert) (h : checkAllocCell rf ctx n = true) :
    ∃ dst sizeAtom stateAtom body j r size s bytes,
      n.srcCode = .letBind dst (.app `LeanSVM.rawStackAlloc [sizeAtom, stateAtom]) body ∧ n.succs = [j] ∧
      allocStmt? ctx n = some (r, size) ∧ ctx.cert.nodes[j]? = some s ∧
      allocSize? (atLoc ctx.target rf n.irLoc) n.varMap sizeAtom = some bytes ∧
      findDecl ctx.source `LeanSVM.rawStackAlloc = none ∧ allocErased n.varMap stateAtom = true ∧ s.srcCode = body ∧
      signExt32 size = (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 ∧ NodePreserves ctx n s dst ⟨0, 0, r, [], []⟩ ∧
      pendingNotAt ctx n.kont.site n.irLoc = true := by
  unfold checkAllocCell at h
  split at h
  next dst fn sizeAtom stateAtom body j r size hc hs ha =>
    split at h
    next s bytes hn hb =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hpend, rfl, hd, he, hbody, hsize, hp⟩ := h
      exact ⟨dst, sizeAtom, stateAtom, body, j, r, size, s, bytes, hc, hs, ha, hn, hb, hd, he, hbody, hsize, hp,
        hpend⟩
    next => cases h
  next => cases h

/-- The IR statement of an `alloc` node, in the block the cursor is in. -/
private theorem alloc_head {ctx : LowerCtx} {n : LowerNode} {r : VReg} {size : Int32} {ic : IRCursor} {blk : Block}
    (h : allocStmt? ctx n = some (r, size)) (hf : n.irLoc.func? ctx.target = some ic.func)
    (hbid : ic.bid = n.irLoc.blockId) (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ic.stmts = .alloc r size :: blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) := by
  unfold allocStmt? at h
  rw [hbid] at hblk
  simp only [hf, hblk, Bind.bind, Option.bind] at h
  split at h
  next r' size' rest heq =>
    cases h
    rw [hs, heq]
    congr 1
    rw [← List.drop_drop, heq]
    rfl
  next => cases h

/-- A program with an `alloc` at a node allocates. -/
private theorem allocates_of_node {p : Program} {loc : IRLoc} {f : Func} {blk : Block} {bid : BlockId} {r : VReg}
    {size : Int32} (hf : loc.func? p = some f) (hb : findBlock? f.blocks.toList bid = some blk)
    (hs : Stmt.alloc r size ∈ blk.stmts.toList.drop loc.stmtIdx) : p.allocates = true := by
  have hfm : f ∈ p.entry :: p.helpers.toList := by
    unfold IRLoc.func? at hf
    split at hf
    · cases hf; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hf)
  unfold Program.allocates
  exact List.any_eq_true.mpr ⟨f, hfm, List.any_eq_true.mpr ⟨blk, List.mem_of_find?_eq_some hb,
    List.any_eq_true.mpr ⟨_, List.mem_of_mem_drop hs, rfl⟩⟩⟩

theorem node_alloc {ctx : LowerCtx} {x : Input} {n : LowerNode} (rf : CheckedRegFacts ctx.target)
    (nf : CheckedNarrowFacts ctx.target) (h : checkAllocCell rf.cert ctx n = true) :
    NodeStep rf.cert nf.cert ctx x n := by
  intro blk0 ks ms ic cs entry reached ⟨env, k, mc, hms, hr, cell, host⟩
  subst hms
  obtain ⟨dst, sizeAtom, stateAtom, body, j, r, size, s, bytes, hcode, hsucc, hstmt, hnode, hbytes, hdecl,
    herased, hbody, hsize, hpres, hpend⟩ := alloc_unpack rf.cert h
  obtain ⟨hloc, hflow, hjps, hjprot, hresult, hvars⟩ := hpres
  obtain ⟨_, _, _, _, eq, _, hk, hd, hf, hbid, ⟨blk, hblk, hstmts⟩, hm, _, hsp, hro, hv, hj⟩ := hr
  cases eq
  have hA : ctx.target.allocates = true :=
    allocates_of_node hf (hbid ▸ hblk) (by
      rw [← hstmts, alloc_head hstmt hf hbid hblk hstmts]; exact List.mem_cons_self)
  have agree : MemAgreeOutside (CellByte ctx.target.allocates) mc.mem ic.st.mem := patch_agrees_of_rel hm
  have facts : FactsHold (atLoc ctx.target rf.cert n.irLoc) ic.st :=
    cursor_atLoc (hk.1.2 ic List.mem_cons_self) hf hbid hblk hstmts
  have args : evalAtoms env [sizeAtom, stateAtom] = some [.scalar bytes, .erased] :=
    allocArgs_evalAtoms hbytes herased facts hv
  let next := mc.host.stackSp - ((bytes + 7) &&& 0xFFFFFFFFFFFFFFF8)
  let mc1 : MonoMach := { mc with host := { mc.host with stackSp := next } }
  have rhs : evalRhs ctx.source ctx.rodata env mc (.app `LeanSVM.rawStackAlloc [sizeAtom, stateAtom]) =
      .val (okVal (.scalar next)) mc1 := by
    simp only [evalRhs, args, hdecl]
    rfl
  let total := evalBinImm .add64 (loadBytes ic.st.mem stackCell .b8) size
  let ptr := stackCell - total
  have pointer : ptr = next := by
    show stackCell - (loadBytes ic.st.mem stackCell .b8 + signExt32 size) = next
    rw [cell hA, hsize]
    show _ = mc.host.stackSp - ((bytes + 7) &&& 0xFFFFFFFFFFFFFFF8)
    grind
  let ic' : IRCursor :=
    { ic with stmts := blk.stmts.toList.drop (n.irLoc.stmtIdx + 1),
              st := (ic.st.setMem (storeBytes ic.st.mem stackCell .b8 total)).setVReg r ptr }
  have seg : IRSegs ctx.target ic ic' :=
    .single (.plain (alloc_head hstmt hf hbid hblk hstmts) rfl rfl)
  have stack := StackSegs.of_segs seg cs
  have written : ∀ a, ¬CellByte ctx.target.allocates a → storeBytes ic.st.mem stackCell .b8 total a = ic.st.mem a :=
    fun a ha =>
    storeBytes_eq_outside _ _ _ _ _ (fun i hi e => ha (e ▸ cell_bytes hA i hi))
  have guarded : GuardedFuture ctx n.kont.site ic ic' :=
    GuardedFuture.single_checked hpend ⟨hf, hbid, blk, hblk, hstmts⟩
      (.plain (alloc_head hstmt hf hbid hblk hstmts) rfl rfl)
  have frames : abiK ctx s (noPriv x) ic' k ks cs := by
    have label : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hloc]
    change ABIFramesScoped ctx (noPriv x) (LowerHelperABI.modeOf ctx s.irLoc.helperLabel?) ic'
      s.irLoc.helperLabel? s.kont k ks cs
    rw [label, hflow.1]
    exact ABIFramesScoped.transport hk.1.1 guarded
  have mem' : patch ctx.target.allocates ic'.st.mem mc.mem = ic'.st.mem := by
    refine patch_eq _ fun a ha => ?_
    show mc.mem a = storeBytes ic.st.mem stackCell .b8 total a
    rw [written a ha]
    exact agree a ha
  constructor
  · intro y hs
    rw [hcode] at hs
    cases hs
  · intro code' env' k' mc' hs
    rw [hcode] at hs
    cases hs with
    | letCall he => rw [rhs] at he; cases he
    | letVal he =>
      rw [rhs] at he
      cases he
      have same : StackSegs ctx.target (ic :: cs) (ic' :: cs) := stack
      refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, ic', cs, hnode, same, _, k, mc1, by rw [hbody], ?_, ?_, ?_⟩
      · refine ⟨s.srcCode, _, k, _, rfl, rfl,
          ⟨⟨frames, StackSegs_preserves_facts rf.hCheck same hk.1.2⟩,
            StackSegs_preserves_narrowFacts nf.hCheck same hk.2⟩,
          hflow.depth hd, ?_, ?_, ⟨blk, hblk, ?_⟩, ?_, host.symm ▸ rfl, hsp, hro, ?_, ?_⟩
        · simpa [hloc, IRLoc.func?, ic'] using hf
        · simpa [hloc, ic'] using hbid
        · simp only [hloc, ic']
        · show MemAgreeOutside _ (patch ctx.target.allocates ic'.st.mem mc.mem) ic'.st.mem
          rw [mem']
          exact fun _ _ => rfl
        · intro p hp
          by_cases heq : p.1 = dst
          · have hrep := hvars p hp
            simp only [heq, ite_true] at hrep
            refine ⟨okVal (.scalar next), by simp [MonoEnv.bind, heq], ?_⟩
            simp [hrep, okVal, VarRep.Matches, VarRep.MatchesList, ic', IRState.setVReg, pointer]
          · have hsave := hvars p hp
            simp only [heq, ite_false] at hsave
            obtain ⟨v, he, hm⟩ := hv p hsave.1
            refine ⟨v, by simpa [MonoEnv.bind, heq] using he, matches_write _ _ _ _ _ hsave.2 ?_⟩
            exact matches_regs_eq (a := ic.st)
              (b := ic.st.setMem (storeBytes ic.st.mem stackCell .b8 total)) rfl p.2 v hm
        · exact jp_write hjprot
            (jp_regs_eq (a := ic.st)
              (b := ic.st.setMem (storeBytes ic.st.mem stackCell .b8 total)) rfl (jp_subset hjps hj)) ptr
      · intro _
        show loadBytes (storeBytes ic.st.mem stackCell .b8 total) stackCell .b8 = stackCell - next
        rw [loadBytes_storeBytes_b8_same, ← pointer]
        show total = stackCell - (stackCell - total)
        grind
      · show { mc1.host with stackSp := ic.env.stackSp } = ic.env
        exact host

/-! ## 6. The whole run -/

private theorem cell_star {ctx : LowerCtx} {x : Input} {blk0 : Block}
    {rf : RegFactsCert} {nf : NarrowFactsCert} (entry : findBlock? ctx.target.entry.blocks.toList 0 = some blk0)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, NodeStep rf nf ctx x n) :
    ∀ k ms y n ks ic cs, MonoStepN ctx.source ctx.rodata k ms (.halted y) → n ∈ ctx.cert.nodes.toList →
      NodeRel rf nf ctx x n ks ms ic cs → StackGood ctx.target (ic :: cs) →
      IRSegs ctx.target (initCursor ctx.target x blk0) (bottom ic cs) →
      ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        CursorObsEqOutside (cellPriv ctx.target.allocates) x y z := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ms y n ks ic cs hsteps hn hr hg hb
    have reached := CursorReach.of_good cs ic hg hb
    obtain ⟨hh, hnext⟩ := hsim n hn blk0 ks ms ic cs entry reached hr
    cases hsteps with
    | zero =>
      obtain ⟨_, _, _, hms, _⟩ := hr
      cases hms
    | @succ k' _ mid _ hs hrest =>
      cases mid with
      | halted o =>
        have ho : o = y := by
          cases hrest with
          | zero => rfl
          | succ h _ => cases h
        subst o
        have hcs : cs = [] := by
          obtain ⟨env, kont, mc, hms, hsr, _⟩ := hr
          obtain ⟨_, _, _, _, he, _, hk, _⟩ := hsr
          cases he
          subst hms
          have : kont = [] := by
            generalize hc : n.srcCode = code at hs
            cases hs
            rfl
          subst this
          exact (LowerABIEndToEnd.abi_empty hk.1.1).2
        subst cs
        exact hh y hs
      | trapped =>
        cases hrest with
        | succ h _ => cases h
      | running code env kont mc =>
        obtain ⟨j, _, n', ks', ic', cs', hn', hseg, hr'⟩ := hnext code env kont mc hs
        have hmem : n' ∈ ctx.cert.nodes.toList := NodeTable.mem_of_getElem? hn'
        obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
        have down := hbot ic cs ic' cs' rfl rfl
        obtain ⟨last, z, hrun, hret, ho⟩ := ih k' (Nat.lt_succ_self k') _ y n' ks' ic' cs' hrest hmem hr' hg'
          (hb.trans down)
        exact ⟨last, z, down.trans hrun, hret, ho⟩

/-- The relation at the first node. -/
private theorem entry_rel {ctx : LowerCtx} {x : Input} {rf : RegFactsCert} {nf : NarrowFactsCert} {n : LowerNode}
    {blk : Block} {code : MonoCode} {env : MonoEnv} {k : MonoKont} {mc : MonoMach}
    (initial : mc.mem = x.initMem ∧ mc.host = x.hostState) (start : x.hostState.stackSp = stackCell)
    (zero : loadBytes x.initMem stackCell .b8 = 0)
    (hr : StateRelWith (cellK rf nf) ctx n [] (noPriv x) (.running code env k mc)
      (initCursor ctx.target (noPriv x) blk) []) :
    NodeRel rf nf ctx x n [] (.running code env k mc) (initCursor ctx.target (noPriv x) blk) [] := by
  have ⟨_, _, _, _, eq, hc, _⟩ := hr
  cases eq
  have same : patch ctx.target.allocates (initCursor ctx.target (noPriv x) blk).st.mem mc.mem = mc.mem := by
    have : (initCursor ctx.target (noPriv x) blk).st.mem = mc.mem := by
      rw [initial.1]
      exact bindParallelVals_mem ..
    rw [this]
    exact patch_eq _ fun _ _ => rfl
  have cursor : (initCursor ctx.target (noPriv x) blk).env = mc.host := by
    rw [initial.2]
    rfl
  refine ⟨env, k, mc, by rw [hc], ?_, ?_, ?_⟩
  · rw [same, cursor, ← hc]
    exact hr
  · intro _
    have : (initCursor ctx.target (noPriv x) blk).st.mem = x.initMem := bindParallelVals_mem ..
    rw [this, zero, initial.2, start]
    rfl
  · rw [cursor]

/-- The source program refines the IR. The cell is the only private memory, and only for a program that allocates. -/
theorem replay_with_cell {ctx : LowerCtx} {x : Input} (rf : CheckedRegFacts ctx.target)
    (nf : CheckedNarrowFacts ctx.target)
    (root : checkRootBindingABI ctx.source ctx.rodata ctx.target ctx.cert = true)
    (nodes : ∀ n ∈ ctx.cert.nodes.toList, NodeStep rf.cert nf.cert ctx x n) (start : x.hostState.stackSp = stackCell)
    (zero : loadBytes x.initMem stackCell .b8 = 0) :
    LowerRefinesCursorAt (cellPriv ctx.target.allocates) ctx.source ctx.rodata ctx.target x := by
  intro y hy
  unfold MonoHalts at hy
  generalize hinit : MonoState.init ctx.source x = s at hy
  cases s with
  | halted o =>
    unfold MonoState.init at hinit
    split at hinit
    · split at hinit
      all_goals cases hinit
    · cases hinit
  | trapped =>
    cases hy with
    | step h _ => cases h
  | running code env k mc =>
    have initial : mc.mem = x.initMem ∧ mc.host = x.hostState := by
      unfold MonoState.init at hinit
      split at hinit
      · split at hinit
        all_goals cases hinit
        all_goals exact ⟨rfl, rfl⟩
      · cases hinit
    have entry : EntryRelWith (cellK rf.cert nf.cert) ctx :=
      nf.lift_entry (rf.lift_entry
        (checkRootBindingABI_sound ctx.source ctx.rodata ctx.target ctx.cert root))
    obtain ⟨blk, hb, n, hn, hr⟩ := entry (noPriv x) code env k mc hinit
    have hm : n ∈ ctx.cert.nodes.toList := NodeTable.mem_of_getElem? hn
    obtain ⟨steps, hsteps⟩ := monoStepN_of_star hy
    obtain ⟨last, z, hrun, hret, ho⟩ := cell_star (x := x) hb nodes steps _ y n [] _ [] hsteps hm
      (entry_rel initial start zero hr)
      trivial (.refl _)
    exact ⟨z, irRun_to_halts ⟨blk, hb, last, hrun, hret⟩, ho⟩

/-! ## 7. A refused run (#173) -/

open LowerRefusal

/-- The statement a checked host call lowers to, and its arguments. -/
private theorem syscall_at {ctx : LowerCtx} {n : LowerNode} {ic : IRCursor} {f : Func} {b blk : Block}
    {env : MonoEnv} {dst : MonoVar} {sym : String} {args : List MonoAtom} {body : MonoCode}
    (sys : OrdinaryLift.Effects.checkSyscall ctx n = true)
    (hcode : n.srcCode = .letBind dst (.externCall sym args) body)
    (hv : ∀ p ∈ n.varMap, ∃ v, env.vars p.1 = some v ∧ p.2.Matches ic.st v)
    (hf : n.irLoc.func? ctx.target = some f) (hb : findBlock? f.blocks.toList n.irLoc.blockId = some b)
    (hf' : n.irLoc.func? ctx.target = some ic.func) (hbid : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hstmts : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ∃ d rs rest, ic.stmts = .syscall d sym rs :: rest ∧
      ∃ xs, evalAtoms env args = some xs ∧ sysArgs xs = some (evalCallArgs ic.st rs) := by
  unfold OrdinaryLift.Effects.checkSyscall at sys
  simp only [Bool.and_eq_true, hcode] at sys
  obtain ⟨_, _, sys⟩ := sys
  split at sys
  next dst' sym' args' body' j d irSym rs he hsucc hsys =>
    cases he
    split at sys
    next => cases sys
    next s hs =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at sys
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hsym⟩, hlen'⟩, hargs⟩, _⟩, _⟩ := sys
      subst irSym
      obtain ⟨heval, hlen⟩ := OrdinaryLift.Effects.arguments_eval hv hargs
      unfold LowerEffects.syscall? at hsys
      simp only [hf, hb, Bind.bind, Option.bind] at hsys
      have here := stmts_drop hf hb hf' hbid hblk hstmts
      split at hsys
      next d' sym'' rs' rest heq =>
        cases hsys
        have hl : rs'.toList.length ≤ 5 := by omega
        refine ⟨_, _, _, here.trans heq, _, heval, ?_⟩
        rw [OrdinaryLift.Effects.packed ic.st rs'.toList hl, Array.toArray_toList]
      next => cases hsys
  next => cases sys

/-- The refused source state `st` and the IR cursor that refuses the same call: reached by IR steps from the entry,
    with the arguments of the source call, its memory outside the cell and its host up to `stackSp`. -/
def RefusedSource (p : Program) (x : Input) (blk0 : Block) (st : MonoState) : Prop :=
  ∃ v sym args body e kont mach xs t c d rs rest,
    st = .running (.letBind v (.externCall sym args) body) e kont mach ∧
    LowerSemantics.evalAtoms e args = some xs ∧ LowerSemantics.sysArgs xs = some t ∧
    CursorReach p (initCursor p x blk0) c ∧ c.stmts = .syscall d sym rs :: rest ∧ evalCallArgs c.st rs = t ∧
    MemAgreeOutside (CellByte p.allocates) c.st.mem mach.mem ∧ c.env = { mach.host with stackSp := c.env.stackSp } ∧
    solanaSyscallSem.call sym t c.st.mem c.env = none

/-- At a node whose source state refuses a host call, the IR refuses it too. -/
private theorem cell_refuses_node {ctx : LowerCtx} {x : Input} {blk0 : Block} {rf : RegFactsCert}
    {nf : NarrowFactsCert} {n : LowerNode} (entry : findBlock? ctx.target.entry.blocks.toList 0 = some blk0)
    (clean : CellClean ctx.target x) (hn : n ∈ ctx.cert.nodes.toList) (hext : checkExternNodes ctx = true)
    {ks ms ic cs} (reached : CursorReach ctx.target (initCursor ctx.target x blk0) ic)
    (hr : NodeRel rf nf ctx x n ks ms ic cs) (href : Refusing ctx.source ctx.rodata ms) :
    Refuses ctx.target ic ∧ RefusedSource ctx.target x blk0 ms := by
  obtain ⟨env, k, mc, hms, hsr, _, host⟩ := hr
  obtain ⟨v', sym, args, body, env', k', mc', hat, htrap⟩ := href
  subst ms
  injection hat with hcode he hk hmc
  subst he hk hmc
  obtain ⟨hrRF, _⟩ := withNarrowFactsCert_rel.mp hsr
  obtain ⟨hrC, _⟩ := withRegFactsCert_rel.mp hrRF
  have hnode := List.all_eq_true.mp hext n hn
  rw [hcode] at hnode
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnode
  obtain ⟨_, _, _, _, hms, _, _, _, hf, hbid, ⟨blk, hblk, hstmts⟩, hm0, _, _, _, hv, _⟩ := hrC
  cases hms
  obtain ⟨d, rs, rest, here, xs, hxs, ht⟩ :=
    syscall_at hnode.1 hcode hv hf (hbid ▸ hblk) hf hbid hblk hstmts
  have agree : MemAgreeOutside (CellByte ctx.target.allocates) ic.st.mem mc.mem := fun a ha => by
    have h := hm0 a id
    simp only [patch, ite_eq_right ha] at h
    exact h.symm
  have refused : solanaSyscallSem.call sym (evalCallArgs ic.st rs) ic.st.mem ic.env = none := by
    refine clean.refusals blk0 ic d sym rs rest mc.mem entry reached here agree ?_
    have hnone : solanaSyscallSem.call sym (evalCallArgs ic.st rs) mc.mem mc.host = none := by
      simp only [evalRhs, hxs, ht] at htrap
      cases hcall : solanaSyscallSem.call sym (evalCallArgs ic.st rs) mc.mem mc.host with
      | none => rfl
      | some res => simp [hcall] at htrap
    rw [← host, syscall_rebase sym _ mc.mem mc.host ic.env.stackSp hnode.2, hnone]
    rfl
  refine ⟨⟨0, ⟨sym, evalCallArgs ic.st rs, ic.st.mem, ic.env⟩, ?_⟩, v', sym, args, body, _, _, _, xs, _, ic, d, rs, rest, by rw [hcode], hxs, ht, reached, here, rfl,
    agree, ?_, refused⟩
  · unfold runCursor
    rw [here]
    simp only [runIRBlocks.runIRStmts, refused]
  · rw [← host]

private theorem cell_star_refuses {ctx : LowerCtx} {x : Input} {blk0 : Block} {rf : RegFactsCert}
    {nf : NarrowFactsCert} (entry : findBlock? ctx.target.entry.blocks.toList 0 = some blk0)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, NodeStep rf nf ctx x n) (clean : CellClean ctx.target x)
    (hext : checkExternNodes ctx = true) :
    ∀ k ms s n ks ic cs, MonoStepN ctx.source ctx.rodata k ms s → Refusing ctx.source ctx.rodata s →
      n ∈ ctx.cert.nodes.toList → NodeRel rf nf ctx x n ks ms ic cs → StackGood ctx.target (ic :: cs) →
      IRSegs ctx.target (initCursor ctx.target x blk0) (bottom ic cs) →
      Refuses ctx.target (bottom ic cs) ∧ RefusedSource ctx.target x blk0 s := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ms s n ks ic cs hsteps href hn hr hg hb
    have reached := CursorReach.of_good cs ic hg hb
    cases hsteps with
    | zero =>
      have here := cell_refuses_node entry clean hn hext reached hr href
      exact ⟨stack_refuses hg here.1, here.2⟩
    | @succ k' _ mid _ hs hrest =>
      have stops : ∀ o, mid = o → (∀ code env k mc, o ≠ .running code env k mc) → False := by
        intro o ho no
        subst ho
        cases hrest with
        | zero =>
          obtain ⟨_, _, _, _, _, _, _, hat, _⟩ := href
          exact no _ _ _ _ hat
        | succ h _ =>
          cases h <;> exact no _ _ _ _ rfl
      cases mid with
      | halted o => exact (stops _ rfl fun _ _ _ _ h => nomatch h).elim
      | trapped => exact (stops _ rfl fun _ _ _ _ h => nomatch h).elim
      | running code env kont mc =>
        obtain ⟨_, hnext⟩ := hsim n hn blk0 ks ms ic cs entry reached hr
        obtain ⟨j, _, n', ks', ic', cs', hn', hseg, hr'⟩ := hnext code env kont mc hs
        have hmem : n' ∈ ctx.cert.nodes.toList := NodeTable.mem_of_getElem? hn'
        obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
        have down := hbot ic cs ic' cs' rfl rfl
        have rest := ih k' (Nat.lt_succ_self k') _ s n' ks' ic' cs' hrest href hmem hr' hg' (hb.trans down)
        exact ⟨segs_refuses down rest.1, rest.2⟩

/-- A source run that reaches a refused host call is a refused IR run, and the refusing IR call is that call. -/
theorem refused_with_cell {ctx : LowerCtx} {x : Input} (rf : CheckedRegFacts ctx.target)
    (nf : CheckedNarrowFacts ctx.target)
    (root : checkRootBindingABI ctx.source ctx.rodata ctx.target ctx.cert = true)
    (nodes : ∀ n ∈ ctx.cert.nodes.toList, NodeStep rf.cert nf.cert ctx x n) (start : x.hostState.stackSp = stackCell)
    (zero : loadBytes x.initMem stackCell .b8 = 0) (clean : CellClean ctx.target x)
    (hext : checkExternNodes ctx = true) {s : MonoState}
    (hstar : MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s)
    (hs : Refusing ctx.source ctx.rodata s) :
    (∃ fuel call, ProgramRefinement.runIRProg ctx.target solanaSyscallSem fuel x.ptr x.initMem x.initStackSp
      x.rodataBase x.hostState = .refused call) ∧
    ∃ blk, findBlock? ctx.target.entry.blocks.toList 0 = some blk ∧ RefusedSource ctx.target x blk s := by
  generalize hinit : MonoState.init ctx.source x = s0 at hstar
  cases s0 with
  | halted o =>
    unfold MonoState.init at hinit
    split at hinit
    · split at hinit
      all_goals cases hinit
    · cases hinit
  | trapped =>
    cases hstar with
    | refl =>
      obtain ⟨_, _, _, _, _, _, _, hat, _⟩ := hs
      cases hat
    | step h _ => cases h
  | running code env k mc =>
    have initial : mc.mem = x.initMem ∧ mc.host = x.hostState := by
      unfold MonoState.init at hinit
      split at hinit
      · split at hinit
        all_goals cases hinit
        all_goals exact ⟨rfl, rfl⟩
      · cases hinit
    have entry : EntryRelWith (cellK rf.cert nf.cert) ctx :=
      nf.lift_entry (rf.lift_entry (checkRootBindingABI_sound ctx.source ctx.rodata ctx.target ctx.cert root))
    obtain ⟨blk, hb, n, hn, hr⟩ := entry (noPriv x) code env k mc hinit
    have hm : n ∈ ctx.cert.nodes.toList := NodeTable.mem_of_getElem? hn
    obtain ⟨steps, hsteps⟩ := monoStepN_of_star hstar
    have done := cell_star_refuses hb nodes clean hext steps _ s n [] _ [] hsteps hs hm
      (entry_rel initial start zero hr) trivial (.refl _)
    exact ⟨refuses_entry ctx.target x blk hb done.1, blk, hb, done.2⟩

/-- A source run that reaches a refused host call is a refused IR run, with the cell as the only private memory. -/
theorem refuses_with_cell {ctx : LowerCtx} {x : Input} (rf : CheckedRegFacts ctx.target)
    (nf : CheckedNarrowFacts ctx.target)
    (root : checkRootBindingABI ctx.source ctx.rodata ctx.target ctx.cert = true)
    (nodes : ∀ n ∈ ctx.cert.nodes.toList, NodeStep rf.cert nf.cert ctx x n) (start : x.hostState.stackSp = stackCell)
    (zero : loadBytes x.initMem stackCell .b8 = 0) (clean : CellClean ctx.target x)
    (hext : checkExternNodes ctx = true) (href : SourceRefuses ctx.source ctx.rodata x) :
    ∃ fuel call, ProgramRefinement.runIRProg ctx.target solanaSyscallSem fuel x.ptr x.initMem x.initStackSp x.rodataBase
      x.hostState = .refused call := by
  obtain ⟨v, sym, args, body, e, kont, mach, hstar, htrap⟩ := href
  exact (refused_with_cell rf nf root nodes start zero clean hext hstar ⟨_, _, _, _, _, _, _, rfl, htrap⟩).1

/-! ## Whole-program check (what `--certify` runs) -/

/-- The whole-program preamble and `checkCellNodes`, for facts that are checked already. -/
def validateCellFacts (rf : RegFactsCert) (nf : NarrowFactsCert) (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) : Bool :=
  let ctx : LowerCtx := ⟨m, ro, p, cert⟩
  checkMonoProgram m && checkProgramCFG p &&
    OptimizeProofs.certifyLoweredProg p && checkRodataCert p p.rodataTables && checkRootBindingABI m ro p cert &&
    LowerHelperABI.checkNodeLinksABI ctx && checkCellNodes rf nf ctx

/-- The facts checked, and `validateCellFacts`. Sound by `validateCell_sound`. -/
def validateCellWith (rf : RegFactsCert) (nf : NarrowFactsCert) (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) : Bool :=
  checkRegFacts p rf && checkNarrowFacts p nf && validateCellFacts rf nf m ro p cert

def validateCell (m : MonoProgram) (ro : MonoRodata) (p : Program) (cert : LowerCert) : Bool :=
  validateCellWith (computeRegFacts p) (computeNarrowFacts p) m ro p cert

/-- Computed facts have been checked where they were computed. -/
theorem validateCell_eq_facts (m : MonoProgram) (ro : MonoRodata) (p : Program) (cert : LowerCert) :
    validateCell m ro p cert = validateCellFacts (computeRegFacts p) (computeNarrowFacts p) m ro p cert := by
  rw [validateCell, validateCellWith, LowerRegFacts.compute_checked, LowerNarrowMask.computeNarrow_checked]
  rfl

end LeanSVM.Compiler.LowerStackCell

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerStackCell."

#print axioms LeanSVM.Compiler.LowerStackCell.replay_with_cell
