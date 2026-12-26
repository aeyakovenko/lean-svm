import LeanSVM.Compiler.StackHostFree
import LeanSVM.Compiler.LowerRefusal
import LeanSVM.Compiler.LowerStackCell
import LeanSVM.Compiler.LowerScratchCore
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Compiler.CellCheck
import LeanSVM.Compiler.CpiContract

/-!
# A source run whose calls are clear gives an IR run whose calls are clear (`lean-svm#173`)

`C mem inv` says what a call to another program may be shown, for example that it reads no private byte. `guard C`
answers like the handler where `C` holds and fails elsewhere. A source run whose calls all satisfy `C` runs the same
under the guarded handler, so the refinement theorem, taken at that input, gives an IR run that halts under it. Such a
run meets no call outside `C`: the guarded call fails there and a failed call ends the run.

No step relation changes. Halting source runs: `ir_clear_of_source_clear`. Source runs that end at a refused host
call: `ir_refused_clear_of_source_clear`.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.CpiClear

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerRefusal LeanSVM.Compiler.LowerStackCell
open LeanSVM.Compiler.LowerSyscallFraming LeanSVM.Compiler.StackHostFree LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.CellCheck LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerFactsReplay
open LeanSVM.Compiler.LowerProofs (IRState)
open LeanSVM.Compiler.LowerCertificate (calleeInit)

/-- What a call may be shown: the caller's memory and the decoded call. -/
abbrev Clear := (UInt64 → UInt8) → CpiInvocation → Prop

abbrev Args := UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- The code with which the guarded handler fails a call. A theorem about the guard holds for every one. -/
class GuardCode where
  code : UInt64
  ne : code ≠ 0

instance : GuardCode := ⟨1, by decide⟩

variable [G : GuardCode]

open Classical in
/-- The handler where `C` holds, a failed call elsewhere. -/
noncomputable def guardHandler (C : Clear) (h : Handler) : Handler :=
  fun m inv => if C m inv then h m inv else (G.code, m)

noncomputable def guardHost (C : Clear) (h : SvmMeta) : SvmMeta :=
  { h with cpiHandler := guardHandler C h.cpiHandler }

/-- The arguments of a call that the syscall refuses before it reads memory. -/
def Rejected (a : Args) : Prop := (a.1 == 0 || (a.2.2.1 != 0 && a.2.1 == 0) || a.2.2.1 > 255) = true

/-- The host call `sym` satisfies `C`, if it is a call to another program that the syscall does not refuse on its
    arguments. -/
def ClearCall (C : Clear) (sym : String) (a : Args) (mem : UInt64 → UInt8) (host : SvmMeta) : Prop :=
  sym = "sol_invoke_signed_c" → ¬ Rejected a → C mem (invocation mem host a)

omit [GuardCode] in
private theorem rejected_err {a : Args} (h : Rejected a) (s : SvmState) :
    sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 s = .err 1 s := by
  unfold sysInvokeSignedC Rejected at *
  rw [ite_eq_left h]

/-! ## The host call -/

def setHandler {α : Type} (g : Handler) : SvmStep α → SvmStep α
  | .ok rc s => .ok rc { s with cpiHandler := g }
  | .err c s => .err c { s with cpiHandler := g }

omit [GuardCode] in
/-- The call asks its handler once, about the memory and the decoded call. -/
theorem invoke_same (a b c d e : UInt64) (g : Handler) (s : SvmState)
    (same : g s.mem (invocation s.mem s.toMeta (a, b, c, d, e)) =
      s.cpiHandler s.mem (invocation s.mem s.toMeta (a, b, c, d, e))) :
    sysInvokeSignedC a b c d e { s with cpiHandler := g } = setHandler g (sysInvokeSignedC a b c d e s) := by
  change g s.mem (decodeCpiInvocation s.mem a b c d e s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlots) =
    s.cpiHandler s.mem (decodeCpiInvocation s.mem a b c d e s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlots) at same
  unfold sysInvokeSignedC
  dsimp only
  generalize decodeCpiInvocation s.mem a b c d e s.callerProgramId s.txDataAllocated s.callerSlotPrivileges s.slot
    s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlots = inv at same ⊢
  have hmode : cpiModeOf { s with cpiHandler := g } inv = cpiModeOf s inv := rfl
  have hcode : cpiRefusalCode { s with cpiHandler := g } inv = cpiRefusalCode s inv := by
    unfold cpiRefusalCode
    rw [show ({ s with cpiHandler := g } : SvmState).cpiHandler = g from rfl, same]
  rw [hmode, hcode, same]
  repeat' split
  all_goals rfl

private theorem invoke_refused (a b c d e : UInt64) (g : Handler) (s : SvmState)
    (taken : ¬ Rejected (a, b, c, d, e))
    (fails : (g s.mem (invocation s.mem s.toMeta (a, b, c, d, e))).1 = G.code) :
    ∃ t, sysInvokeSignedC a b c d e { s with cpiHandler := g } = .err G.code t := by
  change (g s.mem (decodeCpiInvocation s.mem a b c d e s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlots)).1
    = G.code at fails
  unfold sysInvokeSignedC
  rw [ite_eq_right (show ¬ (a == 0 || (c != 0 && b == 0) || c > 255) = true from taken)]
  dsimp only
  generalize decodeCpiInvocation s.mem a b c d e s.callerProgramId s.txDataAllocated s.callerSlotPrivileges s.slot
    s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlots = inv at fails ⊢
  have nonzero : ((g s.mem inv).1 != 0) = true := by
    rw [fails]
    exact bne_iff_ne.mpr G.ne
  have code : cpiRefusalCode { s with cpiHandler := g } inv = G.code := by
    unfold cpiRefusalCode
    rw [show ({ s with cpiHandler := g } : SvmState).cpiHandler = g from rfl,
      show (({ s with cpiHandler := g } : SvmState).mem) = s.mem from rfl, fails]
    exact ite_eq_right (fun h => G.ne (beq_iff_eq.mp h))
  split
  · exact ⟨_, by rw [code]⟩
  split
  · exact ⟨_, by rw [code]⟩
  exact ⟨_, by rw [fails]⟩

omit [GuardCode] in
private theorem invoke_keeps {a b c d e : UInt64} {s t : SvmState} {rc : UInt64}
    (run : sysInvokeSignedC a b c d e s = .ok rc t) : t.cpiHandler = s.cpiHandler := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat' split at run
  all_goals first
    | (cases run; done)
    | (injection run with _ h; subst h; rfl)

omit [GuardCode] in
/-- No host call changes the handler. -/
theorem call_keeps {sym : String} {a : Args} {mem mem' : UInt64 → UInt8} {host host' : SvmMeta} {r : UInt64}
    (run : solanaSyscallSem.call sym a mem host = some (r, mem', host')) : host'.cpiHandler = host.cpiHandler := by
  by_cases invoke : sym = "sol_invoke_signed_c"
  · subst invoke
    change (match sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (SvmState.ofMemMeta mem host) with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _ => none) = _ at run
    cases h : sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (SvmState.ofMemMeta mem host) with
    | err => rw [h] at run; cases run
    | ok rc t =>
      rw [h] at run
      injection run with run
      cases run
      exact invoke_keeps h
  · have moved := StackHostFree.call_other sym a mem host host.stackSp host.cpiHandler invoke
    rw [show ({ host with cpiHandler := host.cpiHandler } : SvmMeta) = host from rfl, run] at moved
    exact congrArg (fun o => (o.map (·.2.2.cpiHandler)).getD host.cpiHandler) moved

/-- A clear call answers under the guard as without it. -/
theorem call_guard {C : Clear} {sym : String} {a : Args} {mem : UInt64 → UInt8} {host : SvmMeta}
    (clear : ClearCall C sym a mem host) :
    solanaSyscallSem.call sym a mem (guardHost C host) =
      (solanaSyscallSem.call sym a mem host).map
        fun (r : UInt64 × (UInt64 → UInt8) × SvmMeta) => (r.1, r.2.1, guardHost C r.2.2) := by
  by_cases invoke : sym = "sol_invoke_signed_c"
  · subst invoke
    by_cases rejected : Rejected a
    · change (match sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
            (SvmState.ofMemMeta mem (guardHost C host)) with
          | .ok rc s' => some (rc, s'.mem, s'.toMeta)
          | .err _ _ => none) =
        (match sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (SvmState.ofMemMeta mem host) with
          | .ok rc s' => some (rc, s'.mem, s'.toMeta)
          | .err _ _ => none).map fun (r : UInt64 × (UInt64 → UInt8) × SvmMeta) => (r.1, r.2.1, guardHost C r.2.2)
      rw [rejected_err rejected, rejected_err rejected]
      rfl
    have same := invoke_same a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (guardHandler C host.cpiHandler)
      (SvmState.ofMemMeta mem host) (by
        simp only [guardHandler]
        exact ite_eq_left (clear rfl rejected))
    change (match sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
          { SvmState.ofMemMeta mem host with cpiHandler := guardHandler C host.cpiHandler } with
        | .ok rc s' => some (rc, s'.mem, s'.toMeta)
        | .err _ _ => none) =
      (match sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (SvmState.ofMemMeta mem host) with
        | .ok rc s' => some (rc, s'.mem, s'.toMeta)
        | .err _ _ => none).map fun (r : UInt64 × (UInt64 → UInt8) × SvmMeta) => (r.1, r.2.1, guardHost C r.2.2)
    rw [same]
    cases h : sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (SvmState.ofMemMeta mem host) with
    | err => rfl
    | ok rc t =>
      have kept : t.cpiHandler = host.cpiHandler := invoke_keeps h
      simp only [setHandler, Option.map_some, guardHost, ← kept]
      rfl
  · rw [show guardHost C host = { host with stackSp := host.stackSp, cpiHandler := guardHandler C host.cpiHandler }
        from rfl, StackHostFree.call_other sym a mem host host.stackSp _ invoke]
    cases run : solanaSyscallSem.call sym a mem host with
    | none => rfl
    | some r =>
      obtain ⟨rv, mem', host'⟩ := r
      simp only [rebaseBoth, Option.map_some, guardHost, call_keeps run, ← StackHostFree.call_stackSp run]

/-- A call that is not clear is refused under the guard. -/
theorem call_unclear {C : Clear} {sym : String} {a : Args} {mem : UInt64 → UInt8} {host : SvmMeta}
    (unclear : ¬ ClearCall C sym a mem host) : solanaSyscallSem.call sym a mem (guardHost C host) = none := by
  obtain ⟨invoke, rest⟩ := Classical.not_imp.mp unclear
  obtain ⟨taken, not⟩ := Classical.not_imp.mp rest
  subst invoke
  obtain ⟨t, h⟩ := invoke_refused a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (guardHandler C host.cpiHandler)
    (SvmState.ofMemMeta mem host) taken (by
      exact congrArg Prod.fst (ite_eq_right (show ¬ C mem (invocation mem (SvmState.ofMemMeta mem host).toMeta a) by
        rwa [SvmState.toMeta_ofMemMeta])))
  change (match sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
        { SvmState.ofMemMeta mem host with cpiHandler := guardHandler C host.cpiHandler } with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _ => none) = none
  rw [h]

/-! ## The IR run -/

noncomputable def guardCursor (C : Clear) (c : IRCursor) : IRCursor := { c with env := guardHost C c.env }

/-- The call at the cursor, if there is one, is clear. -/
def ClearAt (C : Clear) (c : IRCursor) : Prop :=
  ∀ dst sym args rest, c.stmts = .syscall dst sym args :: rest →
    ClearCall C sym (evalCallArgs c.st args) c.st.mem c.env

/-- The IR run from this cursor ends at this refused call. -/
def RefusedAt (p : Program) (c : IRCursor) (call : RefusedCall SvmMeta) : Prop := ∃ n, runCursor p n c = .refused call

/-- The IR run from this cursor ends at a refused call that is not clear. -/
def Culprit (C : Clear) (p : Program) (c : IRCursor) : Prop :=
  ∃ call, RefusedAt p c call ∧ ¬ ClearCall C call.sym call.args call.mem call.env

omit [GuardCode] in
private theorem refusedAt_unique {p : Program} {c : IRCursor} {a b : RefusedCall SvmMeta} (ha : RefusedAt p c a)
    (hb : RefusedAt p c b) : a = b := by
  obtain ⟨n, ha⟩ := ha
  obtain ⟨m, hb⟩ := hb
  have first := runCursor_mono p (Nat.le_max_left n m) ha
  rw [runCursor_mono p (Nat.le_max_right n m) hb] at first
  injection first with same
  exact same.symm

omit [GuardCode] in
/-- A call that the host refuses at the cursor is the refused call of the run from it. -/
private theorem refusedAt_call {p : Program} {c : IRCursor} {dst sym args rest}
    (head : c.stmts = .syscall dst sym args :: rest)
    (none : solanaSyscallSem.call sym (evalCallArgs c.st args) c.st.mem c.env = none) :
    RefusedAt p c ⟨sym, evalCallArgs c.st args, c.st.mem, c.env⟩ := by
  refine ⟨0, ?_⟩
  unfold runCursor
  simp only [head, runIRBlocks.runIRStmts, none]

private theorem culprit_unclear {C : Clear} {p : Program} {c : IRCursor} {dst sym args rest}
    (head : c.stmts = .syscall dst sym args :: rest)
    (unclear : ¬ ClearCall C sym (evalCallArgs c.st args) c.st.mem c.env) : Culprit C p (guardCursor C c) :=
  ⟨_, refusedAt_call (c := guardCursor C c) head (call_unclear unclear), unclear⟩

omit [GuardCode] in
/-- A refusal in the callee of a `call` refuses the caller. -/
private theorem enter_refuses {p : Program} {c : IRCursor} {dst name args rest} {hf : Func} {blk : Block}
    {call : RefusedCall SvmMeta}
    (head : c.stmts = .call dst name args :: rest) (helper : findHelper? p.helpers.toList name = some hf)
    (size : (args.size == hf.params.size) = true) (entry : findBlock? hf.blocks.toList 0 = some blk)
    (refused : RefusedAt p (calleeInit c hf blk args) call) : RefusedAt p c call := by
  obtain ⟨n, hn⟩ := refused
  have run : runIRBlocks p solanaSyscallSem hf (n + 1) 0
      (initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096) c.st.rodataBase
        c.st.rodataBytes) c.env = .refused call := (runBlocks_succ p hf n 0 _ _ blk entry).trans hn
  refine ⟨n + 1, ?_⟩
  unfold runCursor
  simp only [head, runIRBlocks.runIRStmts, helper, size, run, ite_true]

omit [GuardCode] in
private theorem enterTagWord_refuses {p : Program} {c : IRCursor} {tag word name args rest} {hf : Func}
    {blk : Block} {call : RefusedCall SvmMeta} (head : c.stmts = .callTagWord tag word name args :: rest)
    (helper : findHelper? p.helpers.toList name = some hf) (size : (args.size == hf.params.size) = true)
    (entry : findBlock? hf.blocks.toList 0 = some blk) (refused : RefusedAt p (calleeInit c hf blk args) call) :
    RefusedAt p c call := by
  obtain ⟨n, hn⟩ := refused
  have run : runIRBlocks p solanaSyscallSem hf (n + 1) 0
      (initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096) c.st.rodataBase
        c.st.rodataBytes) c.env = .refused call := (runBlocks_succ p hf n 0 _ _ blk entry).trans hn
  refine ⟨n + 1, ?_⟩
  unfold runCursor
  simp only [head, runIRBlocks.runIRStmts, helper, size, run, ite_true]

omit [GuardCode] in
private theorem culprit_step {C : Clear} {p : Program} {c c' : IRCursor} (s : IRStep p c c')
    (h : Culprit C p c') : Culprit C p c :=
  let ⟨call, at', unclear⟩ := h
  ⟨call, step_refused_call s at', unclear⟩

mutual

/-- A step of the run from a cursor: the guarded run takes the same step, or ends at a call that is not clear. -/
private theorem guard_step {C : Clear} {p : Program} {c c' : IRCursor} :
    IRStep p c c' → IRStep p (guardCursor C c) (guardCursor C c') ∨ Culprit C p (guardCursor C c)
  | .plain head plain run => .inl (.plain (c := guardCursor C c) head plain run)
  | .syscall (dst? := dst) (sym := sym) (args := args) head run => by
    by_cases clear : ClearCall C sym (evalCallArgs c.st args) c.st.mem c.env
    · have guarded := call_guard clear
      rw [run] at guarded
      exact .inl (.syscall (c := guardCursor C c) head guarded)
    · exact .inr (culprit_unclear head clear)
  | .call head helper size entry segs ret =>
    match guard_segs segs with
    | .inl guarded =>
      .inl (.call (c := guardCursor C c) head helper size entry guarded
        ⟨ret.1, ret.2.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, congrArg (guardHost C) h.2.2.2⟩⟩)
    | .inr ⟨call, refused, unclear⟩ =>
      .inr ⟨call, enter_refuses (c := guardCursor C c) head helper size entry refused, unclear⟩
  | .callTagWord head helper size entry segs ret =>
    match guard_segs segs with
    | .inl guarded =>
      .inl (.callTagWord (c := guardCursor C c) head helper size entry guarded
        ⟨ret.1, ret.2.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, congrArg (guardHost C) h.2.2.2⟩⟩)
    | .inr ⟨call, refused, unclear⟩ =>
      .inr ⟨call, enterTagWord_refuses (c := guardCursor C c) head helper size entry refused, unclear⟩
  | .jump done found term target size => .inl (.jump (c := guardCursor C c) done found term target size)

private theorem guard_segs {C : Clear} {p : Program} {a b : IRCursor} :
    IRSegs p a b → IRSegs p (guardCursor C a) (guardCursor C b) ∨ Culprit C p (guardCursor C a)
  | .refl _ => .inl (.refl _)
  | .step s r =>
    match guard_step s, guard_segs r with
    | .inr refused, _ => .inr refused
    | .inl s', .inl r' => .inl (.step s' r')
    | .inl s', .inr refused => .inr (culprit_step s' refused)

end

/-! ### Every cursor that the run reaches -/

/-- The cursor is in a function of the program, at a suffix of one of its blocks. -/
private def InProg (p : Program) (c : IRCursor) : Prop :=
  c.func ∈ p.entry :: p.helpers.toList ∧ ∃ b ∈ c.func.blocks.toList, ∀ s ∈ c.stmts, s ∈ b.stmts.toList

omit [GuardCode] in
private theorem inProg_block {p : Program} {f : Func} {bid : BlockId} {blk : Block} {st : IRState} {env : SvmMeta}
    (inside : f ∈ p.entry :: p.helpers.toList) (found : findBlock? f.blocks.toList bid = some blk) :
    InProg p { func := f, bid := bid, stmts := blk.stmts.toList, st := st, env := env } :=
  ⟨inside, blk, List.mem_of_find?_eq_some found, fun _ h => h⟩

omit [GuardCode] in
private theorem inProg_tail {p : Program} {c : IRCursor} {s : Stmt} {rest : List Stmt} {st : IRState}
    {env : SvmMeta} (h : InProg p c) (head : c.stmts = s :: rest) :
    InProg p { c with stmts := rest, st := st, env := env } := by
  obtain ⟨inside, b, hb, sub⟩ := h
  exact ⟨inside, b, hb, fun t ht => sub t (head ▸ List.mem_cons_of_mem _ ht)⟩

omit [GuardCode] in
private theorem inProg_step {p : Program} {c c' : IRCursor} (h : InProg p c) (s : IRStep p c c') : InProg p c' := by
  cases s with
  | plain head => exact inProg_tail (st := _) (env := c.env) h head
  | syscall head => exact inProg_tail (st := _) (env := _) h head
  | call head => exact inProg_tail (st := _) (env := _) h head
  | callTagWord head => exact inProg_tail (st := _) (env := _) h head
  | jump _ _ _ target => exact inProg_block h.1 target

omit [GuardCode] in
private theorem sized {p : Program} {c : IRCursor} {s : Stmt} {rest : List Stmt} {name : String}
    {args : Array VReg} {hf : Func} (arity : CellCheck.checkArity p = true) (h : InProg p c)
    (head : c.stmts = s :: rest) (helper : findHelper? p.helpers.toList name = some hf)
    (isCall : (∃ dst, s = .call dst name args) ∨ ∃ t w, s = .callTagWord t w name args) :
    (args.size == hf.params.size) = true := by
  obtain ⟨inside, b, hb, sub⟩ := h
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 arity _ inside) b hb)
    s (sub _ (head ▸ List.mem_cons_self))
  rcases isCall with ⟨dst, rfl⟩ | ⟨t, w, rfl⟩ <;> simpa only [helper] using this

omit [GuardCode] in
/-- A refused call of the run from a reached cursor is one of the run from the first. -/
private theorem reach_back {p : Program} {first c : IRCursor} (arity : CellCheck.checkArity p = true)
    (start : InProg p first) (reach : CursorReach p first c) :
    InProg p c ∧ ∀ call, RefusedAt p c call → RefusedAt p first call := by
  induction reach with
  | first => exact ⟨start, fun _ h => h⟩
  | step _ s ih => exact ⟨inProg_step ih.1 s, fun call h => ih.2 call (step_refused_call s h)⟩
  | enter _ head helper entry ih =>
    exact ⟨inProg_block (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some helper)) entry, fun call h =>
      ih.2 call (enter_refuses head helper (sized arity ih.1 head helper (.inl ⟨_, rfl⟩)) entry h)⟩
  | enterTagWord _ head helper entry ih =>
    exact ⟨inProg_block (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some helper)) entry, fun call h =>
      ih.2 call (enterTagWord_refuses head helper (sized arity ih.1 head helper (.inr ⟨_, _, rfl⟩)) entry h)⟩

/-- The guarded run reaches what the run reaches, or ends at a call that is not clear. -/
private theorem guard_reach {C : Clear} {p : Program} {first c : IRCursor} (arity : CellCheck.checkArity p = true)
    (start : InProg p first) (reach : CursorReach p first c) :
    CursorReach p (guardCursor C first) (guardCursor C c) ∨ Culprit C p (guardCursor C first) := by
  induction reach with
  | first => exact .inl .first
  | step reached s ih =>
    rcases ih with guarded | culprit
    · rcases guard_step (C := C) s with s' | ⟨call, refused, unclear⟩
      · exact .inl (.step guarded s')
      · exact .inr ⟨call, (reach_back (first := guardCursor C first) arity start guarded).2 call refused, unclear⟩
    · exact .inr culprit
  | @enter c dst name args rest hf blk _ head helper entry ih =>
    rcases ih with guarded | culprit
    · exact .inl (.enter (c := guardCursor C c) guarded head helper entry)
    · exact .inr culprit
  | @enterTagWord c tag word name args rest hf blk _ head helper entry ih =>
    rcases ih with guarded | culprit
    · exact .inl (.enterTagWord (c := guardCursor C c) guarded head helper entry)
    · exact .inr culprit

omit [GuardCode] in
omit [GuardCode] in
/-- Every statement that the run has ahead of it, at any cursor, is in a block of the program. -/
theorem reach_stmts {p : Program} {x : Input} {blk : Block} {c : IRCursor}
    (entry : findBlock? p.entry.blocks.toList 0 = some blk) (reach : CursorReach p (initCursor p x blk) c) :
    ∀ s ∈ c.stmts, ∃ f ∈ p.entry :: p.helpers.toList, ∃ b ∈ f.blocks.toList, s ∈ b.stmts.toList := by
  have inside : InProg p c := by
    induction reach with
    | first => exact inProg_block (p := p) List.mem_cons_self entry
    | step _ s ih => exact inProg_step ih s
    | enter _ _ helper entry _ =>
      exact inProg_block (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some helper)) entry
    | enterTagWord _ _ helper entry _ =>
      exact inProg_block (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some helper)) entry
  intro s h
  obtain ⟨inFunc, b, hb, sub⟩ := inside
  exact ⟨c.func, inFunc, b, hb, sub s h⟩

/-! ## The certificate's reachability -/

/-- A block or a rest of one that `IRReach` covers is at a cursor of the run. `hostSafe` speaks of `IRReach`
    (through `ReachD`), `CallsClear` of cursors. -/
def AtCursor (p : Program) (x : Input) (blk : Block) (f : Func) (st : IRState) (env : SvmMeta) :
    CertifiedAdmissibility.Location → Prop
  | .block bid => ∀ b, findBlock? f.blocks.toList bid = some b →
      CursorReach p (initCursor p x blk) { func := f, bid := bid, stmts := b.stmts.toList, st := st, env := env }
  | .stmts ss => ∃ bid,
      CursorReach p (initCursor p x blk) { func := f, bid := bid, stmts := ss, st := st, env := env }

omit [GuardCode] in
private theorem callee_ends {p : Program} {hf : Func} {fuel : Nat} {st : IRState} {env : SvmMeta}
    {o : IRProgOutcome SvmMeta} (some_ : o ≠ .stuck)
    (run : evalIRProgBlocks p solanaSyscallSem hf fuel 0 st env = o) :
    ∃ b ce, findBlock? hf.blocks.toList 0 = some b ∧
      IRSegs p { func := hf, bid := 0, stmts := b.stmts.toList, st := st, env := env } ce ∧ ce.Ends o := by
  cases fuel with
  | zero =>
    rw [evalIRProgBlocks] at run
    exact absurd run.symm some_
  | succ n =>
    cases found : findBlock? hf.blocks.toList 0 with
    | none =>
      rw [evalIRProgBlocks, found] at run
      exact absurd run.symm some_
    | some b =>
      rw [evalBlocks_succ p hf n 0 st env b found] at run
      obtain ⟨ce, segs, ends⟩ := cursor_sound p n _ o some_ run
      exact ⟨b, ce, rfl, segs, ends⟩

omit [GuardCode] in
theorem irReach_cursor {p : Program} {x : Input} {blk : Block}
    (entry : findBlock? p.entry.blocks.toList 0 = some blk) {f : Func} {loc : CertifiedAdmissibility.Location}
    {st : IRState} {env : SvmMeta} (reach : SpillReachability.IRReach p x f loc st env) :
    AtCursor p x blk f st env loc := by
  induction reach with
  | entry =>
    intro b found
    cases entry.symm.trans found
    exact .first
  | body _ found ih => exact ⟨_, ih _ found⟩
  | @plain f s ss ir env ir' _ run ih =>
    obtain ⟨bid, at'⟩ := ih
    have plain : isPlainStmt s = true := by
      cases s <;> first | rfl | (simp [LowerProofs.evalIRStmt] at run)
    exact ⟨bid, .step at' (.plain (c := ⟨f, bid, s :: ss, ir, env⟩) rfl plain run)⟩
  | @syscall f dst sym args ss ir env rv mem' env' _ run ih =>
    obtain ⟨bid, at'⟩ := ih
    exact ⟨bid, .step at' (.syscall (c := ⟨f, bid, _, ir, env⟩) rfl run)⟩
  | @callee f dst name args ss ir env hf _ found size ih =>
    obtain ⟨bid, at'⟩ := ih
    intro b entry'
    exact .enter (c := ⟨f, bid, _, ir, env⟩) at' rfl found entry'
  | @resume f dst name args ss ir env hf fuel rv mem' env' _ found size run ih =>
    obtain ⟨bid, at'⟩ := ih
    obtain ⟨b, ce, entry', segs, ends⟩ := callee_ends (by simp) run
    exact ⟨bid, .step at' (.call (c := ⟨f, bid, _, ir, env⟩) rfl found (beq_iff_eq.2 size) entry' segs ends)⟩
  | @calleeTagWord f t w name args ss ir env hf _ found size ih =>
    obtain ⟨bid, at'⟩ := ih
    intro b entry'
    exact .enterTagWord (c := ⟨f, bid, _, ir, env⟩) at' rfl found entry'
  | @resumeTagWord f t w name args ss ir env hf fuel a b mem' env' _ found size run ih =>
    obtain ⟨bid, at'⟩ := ih
    obtain ⟨blk0, ce, entry', segs, ends⟩ := callee_ends (by simp) run
    exact ⟨bid, .step at' (.callTagWord (c := ⟨f, bid, _, ir, env⟩) rfl found (beq_iff_eq.2 size) entry' segs ends)⟩
  | @jump f bid ir env b fuel ir' env' tgt args tb _ found run term target size ih =>
    intro tb' target'
    cases target.symm.trans target'
    have at' := (ih b found).segs
      (stmts_sound p fuel (fun k _ => cursor_sound p k) b.stmts.toList ir env ir' env' f bid run)
    exact .step at' (.jump (c := ⟨f, bid, [], ir', env'⟩) rfl found term target (beq_iff_eq.2 size))

/-! ## Back to the run without the guard -/

theorem clear_of_call {C : Clear} {sym : String} {a : Args} {mem : UInt64 → UInt8} {host : SvmMeta}
    {r : UInt64 × (UInt64 → UInt8) × SvmMeta} (run : solanaSyscallSem.call sym a mem (guardHost C host) = some r) :
    ClearCall C sym a mem host := by
  refine Classical.byContradiction fun unclear => ?_
  rw [call_unclear unclear] at run
  cases run

/-- The cursor with the handler `h` in place of the one it carries. -/
private def withHandler (h : Handler) (c : IRCursor) : IRCursor := { c with env := { c.env with cpiHandler := h } }

private theorem guard_withHandler {C : Clear} {h : Handler} {c : IRCursor} (g : c.env.cpiHandler = guardHandler C h) :
    guardCursor C (withHandler h c) = c := by
  unfold guardCursor withHandler guardHost
  dsimp only
  rw [← g]

mutual

private theorem unguard_step {C : Clear} {p : Program} {h : Handler} {a b : IRCursor} :
    IRStep p a b → a.env.cpiHandler = guardHandler C h →
      IRStep p (withHandler h a) (withHandler h b) ∧ b.env.cpiHandler = guardHandler C h
  | .plain head plain run, g => ⟨.plain (c := withHandler h a) head plain run, g⟩
  | .syscall (sym := sym) (args := args) (rv := rv0) (mem' := mem0) (env' := env') head run, g => by
    have kept := (call_keeps run).trans g
    have run' : solanaSyscallSem.call sym (evalCallArgs a.st args) a.st.mem (guardHost C (withHandler h a).env) =
        some (rv0, mem0, env') := by
      rw [show guardHost C (withHandler h a).env = a.env from congrArg IRCursor.env (guard_withHandler g)]
      exact run
    have clear := clear_of_call run'
    rw [call_guard clear] at run'
    obtain ⟨⟨rv, mem, env⟩, plain, eq⟩ := Option.map_eq_some_iff.1 run'
    cases eq
    have envEq : env = (withHandler h { a with env := guardHost C env }).env := by
      have := call_keeps plain
      change env = { env with cpiHandler := h }
      rw [show h = env.cpiHandler from this.symm]
    refine ⟨?_, kept⟩
    exact .syscall (c := withHandler h a) head (envEq ▸ plain)
  | .call head helper size entry segs ret, g => by
    obtain ⟨segs', kept⟩ := unguard_segs (h := h) segs g
    obtain ⟨done, blk, found, term, mem, env⟩ := ret
    subst env
    exact ⟨.call (c := withHandler h a) head helper size entry segs' ⟨done, blk, found, term, mem, rfl⟩, kept⟩
  | .callTagWord head helper size entry segs ret, g => by
    obtain ⟨segs', kept⟩ := unguard_segs (h := h) segs g
    obtain ⟨done, blk, found, term, mem, env⟩ := ret
    subst env
    exact ⟨.callTagWord (c := withHandler h a) head helper size entry segs' ⟨done, blk, found, term, mem, rfl⟩, kept⟩
  | .jump done found term target size, g => ⟨.jump (c := withHandler h a) done found term target size, g⟩

private theorem unguard_segs {C : Clear} {p : Program} {h : Handler} {a b : IRCursor} :
    IRSegs p a b → a.env.cpiHandler = guardHandler C h →
      IRSegs p (withHandler h a) (withHandler h b) ∧ b.env.cpiHandler = guardHandler C h
  | .refl _, g => ⟨.refl _, g⟩
  | .step s r, g =>
    have first := unguard_step (h := h) s g
    have rest := unguard_segs (h := h) r first.2
    ⟨.step first.1 rest.1, rest.2⟩

end

/-- What the guarded run reaches, the run reaches. -/
theorem unguard_reach {C : Clear} {p : Program} {first d : IRCursor}
    (reach : CursorReach p (guardCursor C first) d) : ∃ c, d = guardCursor C c ∧ CursorReach p first c := by
  suffices done : d.env.cpiHandler = guardHandler C first.env.cpiHandler ∧
      CursorReach p first (withHandler first.env.cpiHandler d) from
    ⟨_, (guard_withHandler done.1).symm, done.2⟩
  induction reach with
  | first => exact ⟨rfl, .first⟩
  | step _ s ih =>
    obtain ⟨s', kept⟩ := unguard_step (h := first.env.cpiHandler) s ih.1
    exact ⟨kept, .step ih.2 s'⟩
  | enter _ head helper entry ih => exact ⟨ih.1, .enter (c := withHandler _ _) ih.2 head helper entry⟩
  | enterTagWord _ head helper entry ih => exact ⟨ih.1, .enterTagWord (c := withHandler _ _) ih.2 head helper entry⟩

/-! ## The guarded input -/

noncomputable def guardInput (C : Clear) (x : Input) : Input := { x with hostState := guardHost C x.hostState }

/-! ## The transport -/

/-- If no refused call of the guarded run is unclear, every cursor of the run is clear. -/
private theorem clear_of_guard {C : Clear} {p : Program} {x : Input} {blk : Block}
    (entry : findBlock? p.entry.blocks.toList 0 = some blk) (arity : CellCheck.checkArity p = true)
    (none : ¬ Culprit C p (guardCursor C (initCursor p x blk))) :
    ∀ c, CursorReach p (initCursor p x blk) c → ClearAt C c := by
  intro c reach dst sym args rest head
  have start : InProg p (initCursor p x blk) := inProg_block (p := p) List.mem_cons_self entry
  have guarded := (guard_reach (C := C) arity start reach).resolve_right none
  refine Classical.byContradiction fun unclear => ?_
  obtain ⟨call, refused, notClear⟩ := culprit_unclear (p := p) head unclear
  exact none ⟨call, (reach_back (first := guardCursor C (initCursor p x blk)) arity start guarded).2 call refused, notClear⟩

/-- **An IR run that halts under the guarded handler meets no call outside `C`**, without the guard. -/
theorem clear_of_halts {C : Clear} {p : Program} {x : Input} {z : LowerObservation.Output} {blk : Block}
    (entry : findBlock? p.entry.blocks.toList 0 = some blk) (arity : CellCheck.checkArity p = true)
    (halts : IRHalts p (guardInput C x) z) :
    ∀ c, CursorReach p (initCursor p x blk) c → ClearAt C c := by
  refine clear_of_guard entry arity fun ⟨call, ⟨n, hn⟩, _⟩ => ?_
  obtain ⟨n, call', hn⟩ := refuses_entry p (guardInput C x) blk entry ⟨n, call, hn⟩
  obtain ⟨m, hm⟩ := halts
  have long := (runIRBlocks_fuel_mono p solanaSyscallSem n (max n m) (Nat.le_max_left _ _)).1
    _ _ _ _ (.refused call') (by simp) hn
  have also := evalIRProg_fuel_mono p solanaSyscallSem (Nat.le_max_right n m) hm
  unfold evalIRProg at also
  rw [← runIRBlocks_outcome, long] at also
  cases also

/-- The same when the guarded run ends at a refused call that is clear: it is the only one. -/
theorem clear_of_refused {C : Clear} {p : Program} {x : Input} {blk : Block} {call : RefusedCall SvmMeta}
    (entry : findBlock? p.entry.blocks.toList 0 = some blk) (arity : CellCheck.checkArity p = true)
    (refused : RefusedAt p (guardCursor C (initCursor p x blk)) call)
    (clear : ClearCall C call.sym call.args call.mem call.env) :
    ∀ c, CursorReach p (initCursor p x blk) c → ClearAt C c :=
  clear_of_guard entry arity fun ⟨_, other, unclear⟩ => unclear (refusedAt_unique other refused ▸ clear)

omit [GuardCode] in
/-- A refused run of the program is a refused run from its entry cursor, with the same call. -/
theorem refused_entry_iff {p : Program} {x : Input} {blk : Block} {call : RefusedCall SvmMeta}
    (entry : findBlock? p.entry.blocks.toList 0 = some blk) :
    (∃ fuel, runIRProg p solanaSyscallSem fuel x.ptr x.initMem x.initStackSp x.rodataBase x.hostState = .refused call) ↔
      RefusedAt p (initCursor p x blk) call := by
  constructor
  · rintro ⟨fuel, run⟩
    cases fuel with
    | zero =>
      unfold runIRProg at run
      rw [runIRBlocks.eq_1] at run
      cases run
    | succ n =>
      unfold runIRProg at run
      rw [runBlocks_succ p p.entry n 0 _ _ blk entry] at run
      exact ⟨n, run⟩
  · rintro ⟨n, run⟩
    refine ⟨n + 1, ?_⟩
    unfold runIRProg
    rw [runBlocks_succ p p.entry n 0 _ _ blk entry]
    exact run

/-! ## The source run -/

noncomputable def guardMach (C : Clear) (mc : MonoMach) : MonoMach := { mc with host := guardHost C mc.host }

private noncomputable def guardRhs (C : Clear) : RhsOut → RhsOut
  | .val v mc => .val v (guardMach C mc)
  | .call b e => .call b e
  | .trap => .trap

noncomputable def guardState (C : Clear) : MonoState → MonoState
  | .running code e k mc => .running code e k (guardMach C mc)
  | .halted out => .halted { out with finalHost := guardHost C out.finalHost }
  | .trapped => .trapped

private theorem mem_guard (C : Clear) (ro : MonoRodata) (fn : Lean.Name) (vs : List MonoVal) (mc : MonoMach) :
    evalMemPrim ro fn vs (guardMach C mc) = guardRhs C (evalMemPrim ro fn vs mc) := by
  unfold evalMemPrim
  repeat' split
  all_goals first
    | rfl
    | (dsimp only [guardMach, guardHost, guardRhs] at *; simp_all)

private theorem prim_guard (C : Clear) (ro : MonoRodata) (fn : Lean.Name) (vs : List MonoVal) (mc : MonoMach) :
    evalPrim ro fn vs (guardMach C mc) = guardRhs C (evalPrim ro fn vs mc) := by
  unfold evalPrim
  repeat' split
  all_goals first
    | rfl
    | exact mem_guard C ro fn _ mc

/-- The host call that the right-hand side makes, if it makes one, is clear. -/
def ClearRhs (C : Clear) (e : MonoEnv) (mc : MonoMach) (rhs : MonoRhs) : Prop :=
  ∀ sym args xs t, rhs = .externCall sym args → evalAtoms e args = some xs → sysArgs xs = some t →
    ClearCall C sym t mc.mem mc.host

private theorem rhs_guard {C : Clear} (m : MonoProgram) (ro : MonoRodata) (e : MonoEnv) (mc : MonoMach)
    (rhs : MonoRhs) (clear : ClearRhs C e mc rhs) :
    evalRhs m ro e (guardMach C mc) rhs = guardRhs C (evalRhs m ro e mc rhs) := by
  cases rhs with
  | atom a =>
    simp only [evalRhs]
    split <;> rfl
  | ctor tag args =>
    simp only [evalRhs]
    split <;> rfl
  | proj idx src =>
    simp only [evalRhs]
    repeat' split
    all_goals rfl
  | app fn args =>
    simp only [evalRhs]
    split
    · rfl
    · split
      · split <;> rfl
      · exact prim_guard C ro fn _ mc
  | externCall sym args =>
    simp only [evalRhs]
    cases atoms : evalAtoms e args with
    | none => rfl
    | some xs =>
      cases scalars : sysArgs xs with
      | none => simp only [scalars]; rfl
      | some t =>
        have guarded := call_guard (clear sym args xs t rfl atoms scalars)
        change solanaSyscallSem.call sym t mc.mem (guardHost C mc.host) = _ at guarded
        simp only [scalars, guardMach]
        rw [guarded]
        cases solanaSyscallSem.call sym t mc.mem mc.host <;> rfl

/-- The source state is about to make only a clear call. -/
def ClearState (C : Clear) : MonoState → Prop
  | .running (.letBind _ rhs _) e _ mc => ClearRhs C e mc rhs
  | _ => True

/-- Every call of the source run of `m` on `x` satisfies `C`. -/
def SourceCallsClear (C : Clear) (m : MonoProgram) (ro : MonoRodata) (x : Input) : Prop :=
  ∀ s, MonoStepStar m ro (MonoState.init m x) s → ClearState C s

private theorem source_step {C : Clear} {m : MonoProgram} {ro : MonoRodata} {a b : MonoState}
    (clear : ClearState C a) (h : MonoStep m ro a b) : MonoStep m ro (guardState C a) (guardState C b) := by
  cases h with
  | letVal he =>
    refine .letVal (mc' := guardMach C _) ?_
    rw [rhs_guard _ _ _ _ _ clear, he]
    rfl
  | letCall he =>
    refine .letCall ?_
    rw [rhs_guard _ _ _ _ _ clear, he]
    rfl
  | letTrap he =>
    refine .letTrap ?_
    rw [rhs_guard _ _ _ _ _ clear, he]
    rfl
  | jpDef => exact .jpDef
  | jmp he => exact .jmp he
  | jmpTrap he => exact .jmpTrap he
  | casesTake he => exact .casesTake he
  | casesTrap he => exact .casesTrap he
  | retTop he => exact .retTop he
  | retTopBad he => exact .retTopBad he
  | retFrame he => exact .retFrame he
  | retFrameBad he => exact .retFrameBad he
  | unreach => exact .unreach

private theorem source_run {C : Clear} {m : MonoProgram} {ro : MonoRodata} {a b : MonoState}
    (h : MonoStepStar m ro a b) (clear : ∀ s, MonoStepStar m ro a s → ClearState C s) :
    MonoStepStar m ro (guardState C a) (guardState C b) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih =>
    exact .step (source_step (clear _ (.refl _)) s) (ih fun t reach => clear t (.step s reach))

theorem init_guard (C : Clear) (m : MonoProgram) (x : Input) :
    MonoState.init m (guardInput C x) = guardState C (MonoState.init m x) := by
  unfold MonoState.init
  repeat' split
  all_goals simp_all [guardState, guardMach, guardInput]

/-! ## A source run with a call that is not clear -/

/-- Up to the first call that is not clear, a source run is also a run under the guarded handler. -/
theorem source_reach {C : Clear} {m : MonoProgram} {ro : MonoRodata} {a u : MonoState} (h : MonoStepStar m ro a u) :
    ∃ w, MonoStepStar m ro (guardState C a) (guardState C w) ∧ (w = u ∨ ¬ ClearState C w) := by
  induction h with
  | refl => exact ⟨_, .refl _, .inl rfl⟩
  | @step a b c s _ ih =>
    by_cases clear : ClearState C a
    · obtain ⟨w, run, last⟩ := ih
      exact ⟨w, .step (source_step clear s) run, last⟩
    · exact ⟨a, .refl _, .inr clear⟩

/-- A state that is not clear makes a call that the guarded handler fails with its code. -/
theorem unclear_call {C : Clear} {m : MonoProgram} {ro : MonoRodata} {w : MonoState} (h : ¬ ClearState C w) :
    ∃ v sym args body e k mc xs t, w = .running (.letBind v (.externCall sym args) body) e k mc ∧
      evalAtoms e args = some xs ∧ sysArgs xs = some t ∧ ¬ ClearCall C sym t mc.mem mc.host ∧
      evalRhs m ro e (guardMach C mc) (.externCall sym args) = .trap ∧
      ∃ s, sysInvokeSignedC t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (SvmState.ofMemMeta mc.mem (guardHost C mc.host))
        = .err G.code s := by
  unfold ClearState at h
  split at h
  case h_2 => exact absurd trivial h
  case h_1 v rhs body e k mc =>
    unfold ClearRhs at h
    obtain ⟨sym, h⟩ := Classical.not_forall.mp h
    obtain ⟨args, h⟩ := Classical.not_forall.mp h
    obtain ⟨xs, h⟩ := Classical.not_forall.mp h
    obtain ⟨t, h⟩ := Classical.not_forall.mp h
    obtain ⟨rhsEq, h⟩ := Classical.not_imp.mp h
    obtain ⟨atoms, h⟩ := Classical.not_imp.mp h
    obtain ⟨scalars, unclear⟩ := Classical.not_imp.mp h
    subst rhsEq
    refine ⟨_, _, _, _, _, _, _, xs, t, rfl, atoms, scalars, unclear, ?_, ?_⟩
    · simp only [evalRhs, atoms, scalars, guardMach]
      rw [call_unclear unclear]
    · obtain ⟨_, rest⟩ := Classical.not_imp.mp unclear
      obtain ⟨taken, not⟩ := Classical.not_imp.mp rest
      exact invoke_refused t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (guardHandler C mc.host.cpiHandler)
        (SvmState.ofMemMeta mc.mem mc.host) taken (by
          exact congrArg Prod.fst (ite_eq_right (show ¬ C mc.mem
              (invocation mc.mem (SvmState.ofMemMeta mc.mem mc.host).toMeta t) by
            rwa [SvmState.toMeta_ofMemMeta])))

/-- A clear source run halts the same way under the guarded handler. -/
theorem halts_guard {C : Clear} {m : MonoProgram} {ro : MonoRodata} {x : Input} {y : LowerObservation.Output}
    (clear : SourceCallsClear C m ro x) (halts : MonoHalts m ro x y) :
    MonoHalts m ro (guardInput C x) { y with finalHost := guardHost C y.finalHost } := by
  have start : MonoState.init m (guardInput C x) = guardState C (MonoState.init m x) := by
    unfold MonoState.init
    repeat' split
    all_goals simp_all [guardState, guardMach, guardInput]
  unfold MonoHalts
  rw [start]
  exact source_run halts clear

/-- The guard keeps what the refinement asks of the handler, if `C` does not depend on private bytes. -/
theorem guard_respects {C : Clear} {priv : Ptr → Prop} {h : Handler} {r : RuntimeCpiPrivacy.CpiReturnDataHandler}
    (stable : ∀ m₁ m₂ inv, MemAgreeOutside priv m₁ m₂ → RuntimeCpiPrivacy.CpiInputsVisible priv m₁ m₂ inv →
      (C m₁ inv ↔ C m₂ inv))
    (keeps : RuntimeCpiPrivacy.HostRespectsPrivate priv h r) :
    RuntimeCpiPrivacy.HostRespectsPrivate priv (guardHandler C h) r := by
  refine ⟨fun m₁ m₂ inv agree visible => ?_, keeps.retData⟩
  have same := stable m₁ m₂ inv agree visible
  unfold guardHandler
  by_cases clear : C m₁ inv
  · rw [ite_eq_left clear, ite_eq_left (same.1 clear)]
    exact keeps.cpi m₁ m₂ inv agree visible
  · rw [ite_eq_right clear, ite_eq_right (mt same.2 clear)]
    exact ⟨rfl, agree⟩

/-! ## Reading nothing private -/

/-- The spans that `CpiInputsVisible` lists (program key, data, metas, what the infos point to) and the infos
    themselves are all outside `priv`. Not asked here: the 40-byte instruction header, which the decoded call does
    not remember. -/
def Unread (priv : Ptr → Prop) : Clear := fun m inv =>
  RuntimeCpiPrivacy.CpiInputsVisible priv m m inv ∧ ∀ info ∈ inv.infos, RuntimeCpiPrivacy.SpanVis priv info.infoPtr 56

omit [GuardCode] in
private theorem metas_agree {priv : Ptr → Prop} {m₁ m₂ : UInt64 → UInt8} (agree : MemAgreeOutside priv m₁ m₂)
    (p : UInt64) (n : Nat) (seen : RuntimeCpiPrivacy.SpanVis priv p (n * 16)) :
    decodeCpiMetas m₁ p n = decodeCpiMetas m₂ p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    have byte : ∀ off < (k + 1) * 16, m₁ (p + UInt64.ofNat off) = m₂ (p + UInt64.ofNat off) :=
      fun off h => agree _ (seen off h)
    have word : memReadU64 m₁ p = memReadU64 m₂ p := by
      exact RuntimeCpiPrivacy.eqU64 agree (RuntimeCpiPrivacy.vsh0 8 seen (by omega))
    have w : m₁ (p + 8) = m₂ (p + 8) := byte 8 (by omega)
    have sg : m₁ (p + 9) = m₂ (p + 9) := byte 9 (by omega)
    have rest := ih (p + 16) (RuntimeCpiPrivacy.vsh 16 (k * 16) seen (by
      have : (16 : UInt64).toNat = 16 := rfl
      omega))
    simp only [decodeCpiMetas, word, w, sg, rest]

omit [GuardCode] in
/-- `Unread` does not depend on private bytes, so `guard_respects` applies to it. -/
theorem unread_stable {priv : Ptr → Prop} (m₁ m₂ : UInt64 → UInt8) (inv : CpiInvocation)
    (agree : MemAgreeOutside priv m₁ m₂) (visible : RuntimeCpiPrivacy.CpiInputsVisible priv m₁ m₂ inv) :
    Unread priv m₁ inv ↔ Unread priv m₂ inv := by
  obtain ⟨key, data, metas, metaKeys, infos, slots⟩ := visible
  have same := metas_agree agree inv.metasPtr inv.metasLen.toNat metas
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  all_goals
    have both : RuntimeCpiPrivacy.CpiInputsVisible priv m₁ m₁ inv ∧
        RuntimeCpiPrivacy.CpiInputsVisible priv m₂ m₂ inv := by
      refine ⟨⟨key, data, metas, metaKeys, fun idx info h => ?_, fun cs h => ?_⟩,
        ⟨key, data, metas, same ▸ metaKeys, fun idx info h => ?_, fun cs h => ?_⟩⟩
      · obtain ⟨_, _, k, o, l, d⟩ := infos idx info h
        exact ⟨rfl, rfl, k, o, l, d⟩
      · obtain ⟨k, exec⟩ := slots cs h
        exact ⟨k, fun e idx => let ⟨_, o, l, d⟩ := exec e idx; ⟨fun _ _ => ⟨rfl, rfl⟩, o, l, d⟩⟩
      · obtain ⟨_, _, k, o, l, d⟩ := infos idx info h
        exact ⟨rfl, rfl, k, o, l, d⟩
      · obtain ⟨k, exec⟩ := slots cs h
        exact ⟨k, fun e idx => let ⟨_, o, l, d⟩ := exec e idx; ⟨fun _ _ => ⟨rfl, rfl⟩, o, l, d⟩⟩
  · exact both.2
  · exact both.1

/-! ## One call, both runs -/

/-- **A source run whose calls are clear gives an IR run whose calls are clear.** The refinement theorem is asked
    at the input itself and at the guarded one. -/
theorem ir_clear_of_source_clear {C : Clear} {priv : Input → Ptr → Prop} {m : MonoProgram} {ro : MonoRodata}
    {p : Program} {x : Input} {y : LowerObservation.Output} {blk : Block}
    (refines : LowerRefinesCursorAt priv m ro p x)
    (guarded : LowerRefinesCursorAt priv m ro p (guardInput C x))
    (entry : findBlock? p.entry.blocks.toList 0 = some blk) (arity : CellCheck.checkArity p = true)
    (clear : SourceCallsClear C m ro x) (halts : MonoHalts m ro x y) :
    (∃ z, IRHalts p x z ∧ CursorObsEqOutside priv x y z) ∧
      ∀ c, CursorReach p (initCursor p x blk) c → ClearAt C c := by
  obtain ⟨z, run, _⟩ := guarded _ (halts_guard clear halts)
  exact ⟨refines y halts, clear_of_halts entry arity run⟩

/-- The same for a source run that ends at a refused host call: the guarded IR run is refused at a call that is
    clear. `stable` says that the bytes of the stack cell do not decide whether a call is clear; `cellClean.headers`
    keeps the header and the info array of a reached call off that cell, so the decoded call is the same. `nodes` and
    `cellClean` are hypotheses of the refinement, asked here at the guarded input. -/
theorem ir_refused_clear_of_source_clear {C : Clear} {ctx : LowerCertificate.LowerCtx} {x : Input}
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (root : LowerABIEndToEnd.checkRootBindingABI ctx.source ctx.rodata ctx.target ctx.cert = true)
    (nodes : ∀ n ∈ ctx.cert.nodes.toList, NodeStep rf.cert nf.cert ctx (guardInput C x) n)
    (start : x.hostState.stackSp = stackCell) (zero : loadBytes x.initMem stackCell .b8 = 0)
    (cellClean : CellClean ctx.target (guardInput C x)) (externs : checkExternNodes ctx = true)
    (arity : CellCheck.checkArity ctx.target = true)
    (stable : ∀ m₁ m₂ inv, MemAgreeOutside (CellByte ctx.target.allocates) m₁ m₂ → C m₁ inv → C m₂ inv)
    (clear : SourceCallsClear C ctx.source ctx.rodata x) (refuses : SourceRefuses ctx.source ctx.rodata x) :
    ∃ blk call, findBlock? ctx.target.entry.blocks.toList 0 = some blk ∧
      RefusedAt ctx.target (guardCursor C (initCursor ctx.target x blk)) call ∧
      ClearCall C call.sym call.args call.mem call.env := by
  obtain ⟨v, sym, args, body, e, kont, mach, run, trap⟩ := refuses
  have callClear := clear _ run
  have guardedRun := source_run run clear
  have start' : MonoState.init ctx.source (guardInput C x) = guardState C (MonoState.init ctx.source x) := by
    unfold MonoState.init
    repeat' split
    all_goals simp_all [guardState, guardMach, guardInput]
  have refusing : Refusing ctx.source ctx.rodata
      (.running (.letBind v (.externCall sym args) body) e kont (guardMach C mach)) :=
    ⟨_, _, _, _, _, _, _, rfl, by rw [rhs_guard _ _ _ _ _ callClear, trap]; rfl⟩
  rw [← start'] at guardedRun
  obtain ⟨_, blk, found, v', sym', args', body', e', kont', mach', xs, t, c, d, rs, rest, same, atoms, scalars,
    reached, head, argsEq, agree, env, stops⟩ :=
    refused_with_cell (x := guardInput C x) rf nf root nodes start zero cellClean externs guardedRun refusing
  cases same
  have reachedGuard : CursorReach ctx.target (guardCursor C (initCursor ctx.target x blk)) c := reached
  obtain ⟨c0, rfl, plain⟩ := unguard_reach reachedGuard
  change c0.stmts = _ at head
  change evalCallArgs c0.st rs = t at argsEq
  have envEq : guardHost C c0.env = { guardMach C mach |>.host with stackSp := (guardCursor C c0).env.stackSp } := env
  have inv : ∀ mem, invocation mem c0.env t = invocation mem mach.host t := fun mem => by
    change invocation mem (guardHost C c0.env) t = _
    rw [envEq]
    rfl
  have atSource : ClearCall C sym t mach.mem c0.env := by
    intro invoke taken
    rw [inv]
    exact callClear sym args xs t rfl atoms scalars invoke taken
  have at0 : ClearCall C sym (evalCallArgs c0.st rs) c0.st.mem c0.env := by
    intro invoke taken
    have off := cellClean.headers blk (guardCursor C c0) d rs rest found reached (invoke ▸ head)
    change LowerStackCell.CallHeaderOff ctx.target.allocates (evalCallArgs c0.st rs) at off
    rw [argsEq] at off taken ⊢
    have back : MemAgreeOutside (CellByte ctx.target.allocates) mach.mem c0.st.mem := fun a h => (agree a h).symm
    have same : invocation c0.st.mem c0.env t = invocation mach.mem c0.env t :=
      CpiContract.invocation_agree off.1 off.2 agree
    exact stable _ _ _ back (same ▸ atSource invoke taken)
  have none : solanaSyscallSem.call sym t c0.st.mem (guardHost C c0.env) = .none := stops
  refine ⟨blk, _, found, (reach_back arity (inProg_block (p := ctx.target) List.mem_cons_self found) reached).2 _
    (refusedAt_call (c := guardCursor C c0) head ?_), ?_⟩
  · change solanaSyscallSem.call sym (evalCallArgs c0.st rs) c0.st.mem (guardHost C c0.env) = .none
    rw [argsEq]
    exact none
  · exact at0

end LeanSVM.Compiler.CpiClear
