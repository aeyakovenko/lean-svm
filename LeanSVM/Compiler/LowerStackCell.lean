/-
  The replay with the stack cell (lean-svm#173).

  `Stmt.alloc` keeps the bytes taken in the eight bytes at `stackCell`; the source keeps them in `host.stackSp`.
  Everywhere else the two memories agree. A node that allocates nothing is simulated on the source state whose cell
  holds the IR's count: the two memories are then equal, and the relation after the node shows that the cell is
  unchanged.
-/
import LeanSVM.Compiler.LowerABIEndToEnd

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerStackCell

open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics LowerProofs LowerCertificate
open LowerIRBridge ProgramRefinement LowerValue Proofs CompileProofs LowerABIEndToEnd LowerCursorDisplaced
open LowerStackAlloc LowerStackAlloc.Cursor LowerEffects LowerRegFacts LowerNarrowMask LowerEndToEnd LeanSVM.Compiler.LowerScratchObs

/-- The eight bytes of the stack cell. -/
def CellByte (a : UInt64) : Prop := stackCell.toNat ≤ a.toNat ∧ a.toNat < stackCell.toNat + 8

instance : DecidablePred CellByte := fun a => by unfold CellByte; infer_instance

def cellPriv (_ : Input) (a : Ptr) : Prop := CellByte a

/-- `m` with the cell bytes of `c`. -/
def patch (c m : UInt64 → UInt8) : UInt64 → UInt8 := fun a => if CellByte a then c a else m a

theorem patch_agrees (c m : UInt64 → UInt8) : MemAgreeOutside CellByte (patch c m) m := by
  intro a ha
  simp only [patch, ite_eq_right ha]

theorem patch_eq {c m : UInt64 → UInt8} (h : MemAgreeOutside CellByte m c) : patch c m = c := by
  funext a
  by_cases ha : CellByte a
  · simp only [patch, ite_eq_left ha]
  · simp only [patch, ite_eq_right ha]; exact h a ha

/-- A source state with the cell bytes of `c`. -/
def patchState (c : UInt64 → UInt8) : MonoState → MonoState
  | .running code env k mc => .running code env k { mc with mem := patch c mc.mem }
  | .halted y => .halted { y with finalMem := patch c y.finalMem }
  | .trapped => .trapped

/-! ## 1. A source step does not depend on the cell -/

/-- The operand a load or store op takes as its address stays off the cell. -/
def AccessMisses (env : MonoEnv) : MonoRhs → Prop
  | .app fn args => ∀ w, loadOps.lookup fn = some w ∨ storeOps.lookup fn = some w →
      ∀ addr, args.head?.bind (evalAtom env) = some (.scalar addr) →
        ∀ i < memSizeNat w, ¬ CellByte (addr + UInt64.ofNat i)
  | _ => True

/-- The syscall gives the same answer when the cell holds the bytes of `c`, and writes no cell byte. -/
def SyscallMisses (c : UInt64 → UInt8) (env : MonoEnv) (mc : MonoMach) : MonoRhs → Prop
  | .externCall sym args => ∀ xs t rv mem' host', evalAtoms env args = some xs → sysArgs xs = some t →
      solanaSyscallSem.call sym t mc.mem mc.host = some (rv, mem', host') →
      solanaSyscallSem.call sym t (patch c mc.mem) mc.host = some (rv, patch c mem', host')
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

private theorem evalMemPrim_patch {ro : MonoRodata} {fn : Lean.Name} {xs : List MonoVal} {mc mc' : MonoMach}
    {v : MonoVal} (c : UInt64 → UInt8) (safe : fn ≠ `LeanSVM.rawStackAlloc)
    (miss : ∀ w, loadOps.lookup fn = some w ∨ storeOps.lookup fn = some w →
      ∀ addr rest, xs = .scalar addr :: rest → ∀ i < memSizeNat w, ¬ CellByte (addr + UInt64.ofNat i))
    (h : evalMemPrim ro fn xs mc = .val v mc') :
    evalMemPrim ro fn xs { mc with mem := patch c mc.mem } = .val v { mc' with mem := patch c mc'.mem } := by
  unfold evalMemPrim at h ⊢
  cases hl : loadOps.lookup fn with
  | some sz =>
    simp only [hl] at h ⊢
    split at h
    next a hr =>
      cases h
      have off : ∀ i < memSizeNat sz, ¬ CellByte (a + UInt64.ofNat i) := by
        obtain ⟨rest, hx⟩ := rtArgs_head hr rfl
        exact miss sz (.inl hl) a rest hx
      rw [loadBytes_eq_of_mem_agree (patch c mc.mem) mc.mem a sz
        (fun i hi => patch_agrees c mc.mem _ (off i hi))]
    next => cases h
  | none =>
    simp only [hl] at h ⊢
    cases hs : storeOps.lookup fn with
    | some sz =>
      simp only [hs] at h ⊢
      split at h
      next a b hr =>
        cases h
        have off : ∀ i < memSizeNat sz, ¬ CellByte (a + UInt64.ofNat i) := by
          obtain ⟨rest, hx⟩ := rtArgs_head hr rfl
          exact miss sz (.inr hs) a rest hx
        have same : storeBytes (patch c mc.mem) a sz b = patch c (storeBytes mc.mem a sz b) := by
          funext q
          by_cases hq : CellByte q
          · rw [storeBytes_eq_outside _ a sz b q (fun i hi e => off i hi (e ▸ hq))]
            simp only [patch, ite_eq_left hq]
          · rw [LowerMemory.store_agree (patch_agrees c mc.mem) a sz b q hq]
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

private theorem evalPrim_patch {ro : MonoRodata} {fn : Lean.Name} {xs : List MonoVal} {mc mc' : MonoMach}
    {v : MonoVal} (c : UInt64 → UInt8) (safe : fn ≠ `LeanSVM.rawStackAlloc)
    (miss : ∀ w, loadOps.lookup fn = some w ∨ storeOps.lookup fn = some w →
      ∀ addr rest, xs = .scalar addr :: rest → ∀ i < memSizeNat w, ¬ CellByte (addr + UInt64.ofNat i))
    (h : evalPrim ro fn xs mc = .val v mc') :
    evalPrim ro fn xs { mc with mem := patch c mc.mem } = .val v { mc' with mem := patch c mc'.mem } := by
  unfold evalPrim at h ⊢
  repeat' split at h
  all_goals first
    | exact evalMemPrim_patch c safe miss h
    | (cases h; simp only [*])
    | cases h

theorem evalRhs_patch {m : MonoProgram} {ro : MonoRodata} {env : MonoEnv} {mc mc' : MonoMach} {rhs : MonoRhs}
    {v : MonoVal} (c : UInt64 → UInt8) (safe : SafeRhs rhs) (miss : AccessMisses env rhs)
    (sys : SyscallMisses c env mc rhs) (h : evalRhs m ro env mc rhs = .val v mc') :
    evalRhs m ro env { mc with mem := patch c mc.mem } rhs = .val v { mc' with mem := patch c mc'.mem } := by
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
        exact evalPrim_patch c safe (fun w hw addr rest hx => miss w hw addr (evalAtom_scalar_head ha hx)) h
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
def Misses (c : UInt64 → UInt8) : MonoState → Prop
  | .running (.letBind _ rhs _) env _ mc => AccessMisses env rhs ∧ SyscallMisses c env mc rhs
  | _ => True

/-- A step that takes no buffer is the same step with the cell bytes replaced. -/
theorem step_patch {m : MonoProgram} {ro : MonoRodata} {code : MonoCode} {env : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {t : MonoState} (c : UInt64 → UInt8) (safe : SafeCode code)
    (miss : Misses c (.running code env k mc)) (live : t ≠ .trapped)
    (h : MonoStep m ro (.running code env k mc) t) :
    MonoStep m ro (.running code env k { mc with mem := patch c mc.mem }) (patchState c t) := by
  cases h with
  | letVal he => exact .letVal (evalRhs_patch c safe miss.1 miss.2 he)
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

theorem CursorReach.segs {p : Program} {first a b : IRCursor} (h : CursorReach p first a)
    (s : IRSegs p a b) : CursorReach p first b :=
  match s with
  | .refl _ => h
  | .step st rest => CursorReach.segs (.step h st) rest

theorem CursorReach.of_good {p : Program} {first : IRCursor} :
    ∀ (cs : List IRCursor) (c : IRCursor), StackGood p (c :: cs) → IRSegs p first (bottom c cs) →
      CursorReach p first c
  | [], _, _, h => CursorReach.segs .first h
  | c1 :: cs, c, ⟨⟨_, _, _, _, _, _, hs, hh, _, hb, hseg⟩, hg⟩, h => by
    have r1 : CursorReach p first c1 := CursorReach.of_good cs c1 hg h
    exact CursorReach.segs (.enter r1 hs hh hb) hseg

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

/-- No statement but `alloc`, and no syscall, touches the stack cell, at any cursor the run reaches. -/
structure CellClean (p : Program) (x : Input) : Prop where
  statements : ∀ blk c s rest, findBlock? p.entry.blocks.toList 0 = some blk →
    CursorReach p (initCursor p x blk) c → c.stmts = s :: rest → (∀ d n, s ≠ .alloc d n) →
    stmtMemDisjointFromSpills CellByte c.st s
  syscalls : ∀ blk c dst sym args rest mem, findBlock? p.entry.blocks.toList 0 = some blk →
    CursorReach p (initCursor p x blk) c → c.stmts = .syscall dst sym args :: rest →
    MemAgreeOutside CellByte c.st.mem mem → ∀ rv mem' env',
    solanaSyscallSem.call sym (evalCallArgs c.st args) mem c.env = some (rv, mem', env') →
    ∃ mem'', solanaSyscallSem.call sym (evalCallArgs c.st args) c.st.mem c.env = some (rv, mem'', env') ∧
      MemAgreeOutside CellByte mem'' mem' ∧ ∀ a, CellByte a → mem'' a = c.st.mem a

/-! ## 3. The node checks -/

/-- The register written by the `alloc` of a `rawStackAlloc` node, and the immediate it takes. -/
def allocStmt? (ctx : LowerCtx) (n : LowerNode) : Option (VReg × Int32) := do
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let .alloc r size :: _ := b.stmts.toList.drop n.irLoc.stmtIdx | none
  some (r, size)

/-- A `rawStackAlloc` node lowered to `alloc` with the aligned size. -/
def checkAllocCell (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode, n.succs, allocStmt? ctx n with
  | .letBind dst (.app fn [sizeAtom, stateAtom]) body, [j], some (r, size) =>
    match ctx.cert.nodes[j]?, allocSize? (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) n.varMap sizeAtom with
    | some s, some bytes =>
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
syscall shape, which give the IR operands, and a checked simulation. -/
def checkCellNode (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkAllocCell ctx n ||
    (decide (SafeCode n.srcCode) && (!isMemOp n.srcCode || LowerMemory.checkMemory ctx n) &&
      (!isExtern n.srcCode || OrdinaryLift.Effects.checkSyscall ctx n) &&
      (checkABICoreFacts ctx n || checkSafeSyscallABI ctx n))

def checkCellNodes (ctx : LowerCtx) : Bool :=
  checkFunctionKinds ctx.target && checkNoScratch ctx && ctx.cert.nodes.toList.all (checkCellNode ctx)

/-- No memory is private: the memories of a patched source state and the IR are equal. -/
def noPriv (x : Input) : Input := { x with privateRegion := fun _ => False }

/-- The exact simulation of a node that takes no buffer. -/
theorem ordinary_sim {ctx : LowerCtx} {n : LowerNode} (hkind : checkFunctionKinds ctx.target = true)
    (hscratch : checkNoScratch ctx = true) (hn : n ∈ ctx.cert.nodes.toList)
    (h : (checkABICoreFacts ctx n || checkSafeSyscallABI ctx n) = true) :
    NodeSimulationWith certifiedNarrowK LowerEndToEnd.EmptyPrivate ctx n := by
  obtain core | sys := Bool.or_eq_true_iff.mp h
  · intro ks x ms ic cs hr he
    exact checkABICoreFacts_sound ctx n hkind hn core ks x ms ic cs hr
      ⟨checkNoScratch_sound hscratch x ms, LowerMemory.loadsOutsidePrivate_no_private x he ms⟩
  · have base : NodeSimulationWith (withFacts abiK) LowerEndToEnd.EmptyPrivate ctx n := by
      apply lift_simulation (compute_checked ctx.target)
      intro ks x ms ic cs hr he
      refine OrdinaryLift.Effects.checkSyscall_sound_framed (Bool.and_eq_true_iff.mp sys).1 x ks ms ic cs ?_ hr
      intro _ _ _ _ _ _ mc _ _ _ mem _ mem2 _ _ _ hm hcall
      have same : mc.mem = mem2 := funext fun a => hm a (he a)
      exact ⟨mem, same ▸ hcall, fun _ _ => rfl⟩
    exact narrow_lift_simulation (computeNarrow_checked ctx.target) base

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
theorem misses_of_ir {ctx : LowerCtx} {n : LowerNode} {ks : List CallFrameRel} {x x0 : Input} {blk0 : Block}
    {env : MonoEnv} {k : MonoKont} {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor}
    (hmem : (!isMemOp n.srcCode || LowerMemory.checkMemory ctx n) = true)
    (hext : (!isExtern n.srcCode || OrdinaryLift.Effects.checkSyscall ctx n) = true)
    (hr : StateRelWith certifiedNarrowK ctx n ks x0
      (.running n.srcCode env k ⟨patch ic.st.mem mc.mem, ic.env⟩) ic cs)
    (entry : findBlock? ctx.target.entry.blocks.toList 0 = some blk0)
    (reached : CursorReach ctx.target (initCursor ctx.target x blk0) ic)
    (clean : CellClean ctx.target x) (agree : MemAgreeOutside CellByte mc.mem ic.st.mem) :
    Misses ic.st.mem (.running n.srcCode env k ⟨mc.mem, ic.env⟩) := by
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
                have miss := clean.statements blk0 ic _ _ entry reached (here.trans heq) (fun _ _ => nofun)
                have this := miss i (by simpa only [width] using hi)
                rw [show signExt16 { toUInt16 := { toBitVec := 0#16 } } = 0 by rfl, UInt64.add_zero] at this
                rw [addr_eq]
                exact this
              next wd p v rest heq =>
                cases ha
                have miss := clean.statements blk0 ic _ _ entry reached (here.trans heq) (fun _ _ => nofun)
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
                have mem_eq : mem'' = patch ic.st.mem mem' := by
                  funext a
                  by_cases ha : CellByte a
                  · simp only [patch, ite_eq_left ha]; exact hcell a ha
                  · simp only [patch, ite_eq_right ha]; exact hag a ha
                show solanaSyscallSem.call sym _ (patch ic.st.mem mc.mem) ic.env =
                  some (rv, patch ic.st.mem mem', host')
                rw [patch_eq agree, ← mem_eq]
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
def NodeRel (ctx : LowerCtx) (x : Input) (n : LowerNode) (ks : List CallFrameRel) (ms : MonoState)
    (ic : IRCursor) (cs : List IRCursor) : Prop :=
  ∃ env k mc, ms = .running n.srcCode env k mc ∧
    StateRelWith certifiedNarrowK ctx n ks (noPriv x)
      (.running n.srcCode env k ⟨patch ic.st.mem mc.mem, ic.env⟩) ic cs ∧
    loadBytes ic.st.mem stackCell .b8 = stackCell - mc.host.stackSp ∧
    { mc.host with stackSp := ic.env.stackSp } = ic.env

def NodeStep (ctx : LowerCtx) (x : Input) (n : LowerNode) : Prop :=
  ∀ blk0 ks ms ic cs, findBlock? ctx.target.entry.blocks.toList 0 = some blk0 →
    CursorReach ctx.target (initCursor ctx.target x blk0) ic → NodeRel ctx x n ks ms ic cs →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        CursorObsEqOutside cellPriv x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧ NodeRel ctx x n' ks' (.running code env k mc) ic' cs')

private theorem cell_bytes : ∀ i < memSizeNat .b8, CellByte (stackCell + UInt64.ofNat i) := by decide

theorem load_patch_cell (c m : UInt64 → UInt8) :
    loadBytes (patch c m) stackCell .b8 = loadBytes c stackCell .b8 :=
  loadBytes_eq_of_mem_agree _ _ _ _ fun i hi => by simp only [patch, ite_eq_left (cell_bytes i hi)]

theorem patch_agrees_of_rel {c m : UInt64 → UInt8} (h : MemAgreeOutside (fun _ => False) (patch c m) c) :
    MemAgreeOutside CellByte m c := fun a ha => by
  have := h a (fun h => h)
  simpa only [patch, ite_eq_right ha] using this

theorem node_ordinary {ctx : LowerCtx} {x : Input} {n : LowerNode} (hkind : checkFunctionKinds ctx.target = true)
    (hscratch : checkNoScratch ctx = true) (hn : n ∈ ctx.cert.nodes.toList) (clean : CellClean ctx.target x)
    (safe : SafeCode n.srcCode) (hmem : (!isMemOp n.srcCode || LowerMemory.checkMemory ctx n) = true)
    (hext : (!isExtern n.srcCode || OrdinaryLift.Effects.checkSyscall ctx n) = true)
    (hsim : (checkABICoreFacts ctx n || checkSafeSyscallABI ctx n) = true) : NodeStep ctx x n := by
  intro blk0 ks ms ic cs entry reached ⟨env, k, mc, hms, hr, cell, host⟩
  subst hms
  have agree : MemAgreeOutside CellByte mc.mem ic.st.mem := by
    have ⟨_, _, _, _, eq, _, _, _, _, _, _, hm, _⟩ := hr
    cases eq
    exact patch_agrees_of_rel hm
  have miss : Misses ic.st.mem (.running n.srcCode env k ⟨mc.mem, ic.env⟩) :=
    misses_of_ir hmem hext hr entry reached clean agree
  obtain ⟨hh, hnext⟩ := ordinary_sim hkind hscratch hn hsim ks (noPriv x) _ ic cs hr (fun _ h => h)
  have moved : ∀ t, t ≠ .trapped → MonoStep ctx.source ctx.rodata (.running n.srcCode env k mc) t →
      MonoStep ctx.source ctx.rodata (.running n.srcCode env k ⟨patch ic.st.mem mc.mem, ic.env⟩)
        (patchState ic.st.mem (rebaseState ic.env.stackSp t)) := by
    intro t live hs
    have based := step_rebase ic.env.stackSp safe hs
    have eq : rebaseMach ic.env.stackSp mc = ⟨mc.mem, ic.env⟩ := by
      show ({ mem := mc.mem, host := { mc.host with stackSp := ic.env.stackSp } } : MonoMach) = _
      rw [host]
    rw [eq] at based
    exact step_patch ic.st.mem safe miss (by cases t <;> first | exact absurd rfl live | nofun) based
  constructor
  · intro y hs
    obtain ⟨ic', z, segs, ret, obs⟩ := hh _ (moved (.halted y) nofun hs)
    refine ⟨ic', z, segs, ret, obs.1, congrArg (fun h : SvmMeta => { h with stackSp := 0 }) obs.2.1, ?_⟩
    intro a ha
    show y.finalMem a = z.finalMem a
    have : patch ic.st.mem y.finalMem a = z.finalMem a := obs.2.2 a (fun h => h)
    simpa only [patch, ite_eq_right (show ¬CellByte a from ha)] using this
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
    have mem' : ic'.st.mem = patch ic.st.mem mc'.mem := funext fun a => (hm a (fun h => h)).symm
    have host' : ic'.env = { mc'.host with stackSp := ic.env.stackSp } := hh'
    have again : patch ic'.st.mem mc'.mem = patch ic.st.mem mc'.mem := by
      funext a
      rw [mem']
      simp only [patch]
      split <;> rfl
    have spE : ic'.env.stackSp = ic.env.stackSp := by rw [host']
    refine ⟨j, hj, n', ks', ic', cs', node, segs, env', k', mc', by rw [hc], ?_, ?_, ?_⟩
    · rw [again, host', ← hc]
      exact hr'
    · rw [mem', load_patch_cell, sp]
      exact cell
    · rw [spE, host']

end LeanSVM.Compiler.LowerStackCell

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerStackCell."
