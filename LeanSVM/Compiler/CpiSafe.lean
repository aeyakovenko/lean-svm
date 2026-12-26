import LeanSVM.Compiler.CpiClear
import LeanSVM.Compiler.CpiContract
import LeanSVM.Compiler.EndToEndRefusal
import LeanSVM.Compiler.Meaning
import LeanSVM.Compiler.CertifiedIR

/-!
# What the certificate takes about calls to other programs (`lean-svm#173`), statements

One definition, `CallsClear C p x`: every call that `p` reaches from `x` is clear. `hostSafe` takes it. `cellClean`
takes the weaker `AnsweredClear`, only of the calls that the host answers.

The one thing a program owes is about its source: under the handler that fails every call outside `C`, the entry
runs as without it (`RunsSameGuarded`). It says nothing about how a run ends.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.CpiSafe

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerRefusal LeanSVM.Compiler.LowerStackCell
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.RuntimeCpiPrivacy LeanSVM.Compiler.StackHostFree
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CellInvoke
open LeanSVM.Compiler.Meaning (SourceRefusesWith refusal)
open LeanSVM.Compiler.StrictElfDischargeCursor LeanSVM.SBPF
open LeanSVM.Compiler.OptimizeProofs LeanSVM.Compiler.LowerProgramReplay LeanSVM.Verify

/-! ## What a call may be shown -/

/-- `Seen` for a program: the private bytes and the stack cell that the lowering may differ on. -/
def seenBy (priv : Ptr → Prop) (p : Program) : Clear := Seen fun a => priv a ∨ CellByte p.allocates a

<<<<<<< HEAD
=======
/-- A call that is clear of a region is clear of every part of it. -/
theorem Seen.mono {priv part : Ptr → Prop} (sub : ∀ a, part a → priv a) {m : UInt64 → UInt8} {inv : CpiInvocation}
    (seen : Seen priv m inv) : Seen part m inv := by
  have vis : ∀ {p n}, SpanVis priv p n → SpanVis part p n := fun h off lt no => h off lt (sub _ no)
  exact { seen with
    program := vis seen.program
    data := vis seen.data
    metas := vis seen.metas
    metaKeys := fun k hk => vis (seen.metaKeys k hk) }

/-- Every account of a clear call has a record, and the record has the room the account may grow by. -/
theorem Seen.room {priv : Ptr → Prop} {m : UInt64 → UInt8} {inv : CpiInvocation} (seen : Seen priv m inv) :
    ∀ i ∈ inv.infos, ∃ cs, cpiSlotAt inv.callerSlots i.lamportsPtr = some cs ∧
      i.lamportsPtr.toNat + 16 + cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64 := by
  intro i hi
  obtain ⟨cs, found⟩ := seen.recorded i hi
  have same : cs.info.lamportsPtr = i.lamportsPtr := by
    have := List.find?_some found
    simpa using this
  have room := (seen.slots cs (List.mem_of_find?_eq_some found)).room
  rw [same] at room
  exact ⟨cs, found, room⟩

>>>>>>> origin/wrefuse-slots
/-- The bytes of the stack cell do not decide `seenBy`: it looks only at the decoded call and at bytes outside the
private region, the cell among them. -/
theorem seenBy_stable {priv : Ptr → Prop} {p : Program} {C : Clear} (h : seenBy priv p = C) (m₁ m₂ : UInt64 → UInt8)
    (inv : CpiInvocation) (agree : MemAgreeOutside (CellByte p.allocates) m₁ m₂) (seen : C m₁ inv) : C m₂ inv := by
  subst h
  have wider : MemAgreeOutside (fun a => priv a ∨ CellByte p.allocates a) m₁ m₂ := fun a no => agree a (no ∘ Or.inr)
  exact { seen with metaKeys := fun k hk => seen.metaKeys k (eqDecodeCpiMetas wider seen.metas ▸ hk) }

/-! ## The premise, in two strengths -/

/-- **Every call that `p` reaches from `x` is clear.** -/
def CallsClear (C : Clear) (p : Program) (x : Input) : Prop :=
  ∀ blk c, findBlock? p.entry.blocks.toList 0 = some blk → CursorReach p (initCursor p x blk) c → ClearAt C c

/-- Every call that `p` reaches from `x` and that the host answers is clear. `cellClean` takes this one and not
    `CallsClear`: it is used at the input under the guarded handler to get `CallsClear`, where only this is free. -/
def AnsweredClear (C : Clear) (p : Program) (x : Input) : Prop :=
  ∀ blk c, findBlock? p.entry.blocks.toList 0 = some blk → CursorReach p (initCursor p x blk) c →
    ∀ dst sym args rest, c.stmts = .syscall dst sym args :: rest →
      solanaSyscallSem.call sym (evalCallArgs c.st args) c.st.mem c.env ≠ none →
      ClearCall C sym (evalCallArgs c.st args) c.st.mem c.env

theorem CallsClear.answered {C : Clear} {p : Program} {x : Input} (h : CallsClear C p x) : AnsweredClear C p x :=
  fun blk c entry reach dst sym args rest head _ => h blk c entry reach dst sym args rest head

/-- Under the guarded handler an answered call is clear: the others are refused. -/
theorem answeredClear_guard (C : Clear) (p : Program) (x : Input) : AnsweredClear C p (guardInput C x) := by
  intro blk c _ reach dst sym args rest _ answered
  obtain ⟨c0, rfl, _⟩ := unguard_reach (first := initCursor p x blk) reach
  cases run : solanaSyscallSem.call sym (evalCallArgs c0.st args) c0.st.mem (guardHost C c0.env) with
  | none => exact absurd run answered
  | some r =>
    have clear := clear_of_call (host := c0.env) run
    exact clear

/-- Under the guard the handler keeps the stack cell private if it did before: `Seen` says nothing of the cell, and a
call that is not seen fails without reading memory. -/
private theorem guard_respects [GuardCode] {priv : Ptr → Prop} {p : Program} {h : CpiHandler}
    {r : CpiReturnDataHandler} (allocates : p.allocates = true) (respects : HostRespectsPrivate (CellByte true) h r) :
    HostRespectsPrivate (CellByte true) (guardHandler (seenBy priv p) h) r := by
  refine ⟨fun m₁ m₂ inv agree visible => ?_, respects.retData⟩
  have one : MemAgreeOutside (CellByte p.allocates) m₁ m₂ := allocates.symm ▸ agree
  have two : MemAgreeOutside (CellByte p.allocates) m₂ m₁ := fun a no => (one a no).symm
  have both : seenBy priv p m₁ inv ↔ seenBy priv p m₂ inv :=
    ⟨seenBy_stable rfl m₁ m₂ inv one, seenBy_stable rfl m₂ m₁ inv two⟩
  by_cases seen : seenBy priv p m₁ inv
  · simp only [guardHandler, seen, both.1 seen, ↓reduceIte]
    exact respects.cpi m₁ m₂ inv agree visible
  · simp only [guardHandler, seen, mt both.2 seen, ↓reduceIte]
    exact ⟨trivial, agree⟩

/-- A call that the host answers is not one that the syscall refuses on its arguments. -/
private theorem not_rejected {a : Args} {mem mem' : UInt64 → UInt8} {host env' : SvmMeta} {rv : UInt64}
    (run : solanaSyscallSem.call "sol_invoke_signed_c" a mem host = some (rv, mem', env')) : ¬ Rejected a := by
  intro rejected
  change (match sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (SvmState.ofMemMeta mem host) with
    | .ok rc s' => some (rc, s'.mem, s'.toMeta)
    | .err _ _ => none) = _ at run
  have refused : sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (SvmState.ofMemMeta mem host) =
      .err 1 (SvmState.ofMemMeta mem host) := by
    unfold sysInvokeSignedC Rejected at *
    rw [ite_eq_left rejected]
  rw [refused] at run
  cases run

/-- Under the guarded handler a call that is answered on any memory reads nothing of the cell there. -/
theorem cellCalls_guard [GuardCode] (priv : Ptr → Prop) (p : Program) {x : Input}
    (respects : HostRespectsPrivate (CellByte true) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (baseline : x.hostState.cpiBaselineMem = none) :
    CellInvoke.CellCalls p (guardInput (seenBy priv p) x) := by
  intro allocates blk c dst args rest _ reach _
  refine ⟨guard_respects allocates respects, baseline, fun mem agree answered => ⟨mem, agree, ?_⟩⟩
  obtain ⟨c0, rfl, _⟩ := unguard_reach (first := initCursor p x blk) reach
  cases run : solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs c0.st args) mem
      (guardHost (seenBy priv p) c0.env) with
  | none => exact absurd run answered
  | some r =>
    have clear : seenBy priv p mem (LowerSyscallFraming.invocation mem c0.env (evalCallArgs c0.st args)) :=
      clear_of_call (host := c0.env) run rfl (not_rejected run)
    exact clear.mono fun a cell => .inr (allocates.symm ▸ cell)

/-- If every call that `p` reaches from `x` is clear of a region that holds the cell, the cell has what it asks. -/
theorem cellCalls_of_callsClear {priv : Ptr → Prop} {p : Program} {x : Input}
    (cell : ∀ a, CellByte true a → priv a) (clear : CallsClear (Seen priv) p x)
    (respects : HostRespectsPrivate (CellByte true) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (baseline : x.hostState.cpiBaselineMem = none) : CellInvoke.CellCalls p x := by
  intro _ blk c dst args rest entry reach head
  refine ⟨respects, baseline, fun mem _ answered => ⟨c.st.mem, fun _ _ => rfl, ?_⟩⟩
  cases run : solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs c.st args) mem c.env with
  | none => exact absurd run answered
  | some r => exact (clear blk c entry reach _ _ _ _ head rfl (not_rejected run)).mono cell

/-! ## What a program owes -/

/-- **The program's obligation.** On every input of the runtime contract the entry runs the same under the guarded
    handler, whatever the guard's code. -/
def RunsSameGuarded (C : Input → Clear) (f : Entrypoint) : Prop :=
  ∀ (x : Input) (s : SvmState), RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp → ∀ [GuardCode],
    f ACC_MEM_LO { s with cpiHandler := guardHandler (C x) s.cpiHandler } =
      setHandler (guardHandler (C x) s.cpiHandler) (f ACC_MEM_LO s)

/-- The source correspondence with the code of a refusal, as `Meaning.entry_runs_code` gives it. -/
def CorrespondenceWithCode (f : Entrypoint) (m : MonoProgram) (ro : MonoRodata) : Prop :=
  ∀ (x : Input) (s : SvmState), InputRep x s → RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    ∀ (code : UInt64) (s' : SvmState), SolanaM.runEntry (f x.ptr) s = (code, s') →
      (∃ y, MonoHalts m ro x y ∧ OutputRep x y code s') ∨
        (code ≠ 0 ∧ ∃ c s₁, f ACC_MEM_LO s = .err c s₁ ∧ SourceRefusesWith m ro x c)

private theorem contract_guard [GuardCode] (C : Clear) {x : Input} {s : SvmState} (h : RuntimeInputContract x s) :
    RuntimeInputContract (guardInput C x) { s with cpiHandler := guardHandler C s.cpiHandler } where
  inputRep := ⟨h.inputRep.1, by
    change guardHost C x.hostState = _
    rw [h.inputRep.2]
    rfl⟩
  ptrEq := h.ptrEq
  stackGeometry := h.stackGeometry
  observableAccounts := h.observableAccounts
  cleanReturnData := h.cleanReturnData
  supportedHostOps := h.supportedHostOps
  cpiBaselineNone := h.cpiBaselineNone
  stackZero := h.stackZero
  modelStackStart := h.modelStackStart
  callerSlotsValid :=
    let ⟨specs, ixLen, valid, records⟩ := h.callerSlotsValid
    ⟨specs, ixLen, valid.of_mem_eq (show _ = s.mem from rfl), records⟩

/-- A state whose call is refused only goes to the trapped state. -/
private theorem stuck {m : MonoProgram} {ro : MonoRodata} {v sym args body e k mc s}
    (trap : evalRhs m ro e mc (.externCall sym args) = .trap)
    (run : MonoStepStar m ro (.running (.letBind v (.externCall sym args) body) e k mc) s) :
    s = .running (.letBind v (.externCall sym args) body) e k mc ∨ s = .trapped := by
  cases run with
  | refl => exact .inl rfl
  | step first rest =>
    cases monoStep_deterministic first (.letTrap trap)
    cases rest with
    | refl => exact .inr rfl
    | step h _ => cases h

private theorem linear {m : MonoProgram} {ro : MonoRodata} {a b c : MonoState} (h : MonoStepStar m ro a b)
    (g : MonoStepStar m ro a c) : MonoStepStar m ro b c ∨ MonoStepStar m ro c b := by
  induction h generalizing c with
  | refl => exact .inl g
  | step s rest ih =>
    cases g with
    | refl => exact .inr (.step s rest)
    | step s' rest' =>
      cases monoStep_deterministic s s'
      exact ih rest'

/-- From the obligation to the calls of the lowered source, halting and refusing runs both. -/
theorem sourceCallsClear_of_runsSame {C : Input → Clear} {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    (corr : CorrespondenceWithCode f m ro) (same : RunsSameGuarded C f)
    (x : Input) (s : SvmState) (contract : RuntimeInputContract x s) (stack : x.initStackSp = sbpfInitStackSp) :
    SourceCallsClear (C x) m ro x := by
  intro u reach
  refine Classical.byContradiction fun unclearU => ?_
  /- A code that the entry does not answer at `s`. -/
  obtain ⟨n, hn, other⟩ : ∃ n : UInt64, n ≠ 0 ∧ ∀ t, f ACC_MEM_LO s ≠ .err n t := by
    cases run : f ACC_MEM_LO s with
    | ok => exact ⟨1, by decide, fun _ h => nomatch h⟩
    | err c t =>
      by_cases one : c = 1
      · refine ⟨2, by decide, fun _ h => ?_⟩
        injection h with code _
        exact absurd (one.symm.trans code) (by decide)
      · refine ⟨1, by decide, fun _ h => ?_⟩
        injection h with code _
        exact one code
  let code : GuardCode := ⟨n, hn⟩
  obtain ⟨w, guarded, last⟩ := source_reach (C := C x) reach
  have unclear : ¬ ClearState (C x) w := by
    rcases last with rfl | h
    · exact unclearU
    · exact h
  obtain ⟨v, sym, args, body, e, k, mc, xs, t, rfl, atoms, scalars, notClear, trap, s₀, refused⟩ :=
    unclear_call (m := m) (ro := ro) unclear
  rw [← init_guard] at guarded
  simp only [guardState] at guarded
  have contract' := contract_guard (C x) contract
  have rep : InputRep (guardInput (C x) x) _ := contract'.inputRep
  have runs := same x s contract stack
  have entry := corr (guardInput (C x) x) _ rep contract' stack
  rw [show (guardInput (C x) x).ptr = ACC_MEM_LO from contract'.ptrEq] at entry
  rcases entry _ _ rfl with ⟨y, halts, _⟩ | ⟨_, c, s₁, answer, v', sym', args', body', e', k', mc', reach', trap',
    xs', s', atoms', refusal'⟩
  · rcases linear guarded halts with run | run
    · rcases stuck trap run with h | h <;> cases h
    · cases run with
      | step h _ => exact absurd h monoStep_halted_stuck
  · have here : MonoState.running (.letBind v' (.externCall sym' args') body') e' k' mc' =
        .running (.letBind v (.externCall sym args) body) e k (guardMach (C x) mc) := by
      rcases linear guarded reach' with run | run
      · rcases stuck trap run with h | h
        · exact h
        · cases h
      · rcases stuck trap' run with h | h
        · exact h.symm
        · cases h
    injection here with codeEq envEq _ machEq
    injection codeEq with _ rhsEq _
    injection rhsEq with symEq argsEq
    subst envEq machEq symEq argsEq
    cases atoms.symm.trans atoms'
    have invoke : sym' = "sol_invoke_signed_c" := (Classical.not_imp.mp notClear).1
    subst invoke
    have answered : c = n := by
      unfold refusal at refusal'
      split at refusal'
      · cases refusal'
      split at refusal'
      all_goals first
        | (cases refusal'; done)
        | skip
      all_goals try contradiction
      cases scalars
      erw [refused] at refusal'
      injection refusal' with h
      exact (Prod.mk.inj h).1.symm
    rw [answered] at answer
    rw [answer] at runs
    cases run : f ACC_MEM_LO s with
    | ok a t' =>
      rw [run] at runs
      cases runs
    | err c' t' =>
      rw [run] at runs
      simp only [setHandler] at runs
      injection runs with codeEq _
      exact other t' (codeEq ▸ run)

/-! ## The supplier -/

/--
Order, so there is no circle: source (under the guard) -> lowered and optimized IR, by the refinements, at the
guarded input -> `CallsClear` at the input itself. The step from the optimized IR to the ELF comes after this and
takes `CallsClear` from here; nothing here uses it. That the header and the info array of a reached call miss the
stack cell is `CellClean.headers`, which the certificate's `cellClean` proves from the spill check alone
(`reach_invoke_header`), so it asks for no call to be clear.
-/
theorem callsClear_of_source (c : FullCursorReplayCertificate) (f : Entrypoint) (tcb : NamedFrontendTcb c f)
    (externs : checkExternNodes c.lowerReplay.ctx = true)
    (arity : CellCheck.checkArity c.lowerReplay.target = true)
    (arityOpt : CellCheck.checkArity c.optReplay.optProg = true)
    (x : Input) (s : SvmState) (contract : RuntimeInputContract x s) (stack : x.initStackSp = sbpfInitStackSp)
    (rodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (roBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (priv : Ptr → Prop)
    (respects : HostRespectsPrivate (CellByte true) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (clear : SourceCallsClear (seenBy priv c.lowerReplay.target) c.lowerReplay.monoProg c.lowerReplay.rodata x) :
    CallsClear (seenBy priv c.lowerReplay.target) c.lowerReplay.target x ∧
      CallsClear (seenBy priv c.lowerReplay.target) c.optReplay.optProg x := by
  generalize hC : seenBy priv c.lowerReplay.target = C at clear ⊢
  have contract' := contract_guard C contract
  have clean : CellClean c.lowerReplay.target (guardInput C x) :=
    c.cellClean (guardInput C x) _ contract'.serializedValid contract'.ptrEq contract'.inputRep.1
      contract'.stackZero stack rodata roBound
      (hC ▸ cellCalls_guard priv c.lowerReplay.target respects contract.cpiBaselineNone)
  have start : x.hostState.stackSp = stackCell := stackStart_of contract.inputRep.2 contract.modelStackStart
  have zero : Proofs.loadBytes x.initMem stackCell .b8 = 0 := contract.stackZero
  have opt := validateOptProgram_endings solanaSyscallSem solanaSyscallSem_memsetSpec
    _ _ _ (c.hOptLink ▸ c.optReplay.validate)
  rcases tcb.sourceCorrespondence x s contract.inputRep ⟨contract, stack⟩ _ _ rfl with ⟨y, halts, _⟩ | ⟨_, refuses⟩
  · obtain ⟨z, run, _⟩ := c.lowerReplay.cell_sound (guardInput C x) clean start zero _ (halts_guard clear halts)
    have runOpt := (CertifiedIR.IRHalts.opt_of_raw (c.hOptLink ▸ c.optReplay.validate) run).1
    exact ⟨fun blk d entry reach => clear_of_halts entry arity run d reach,
      fun blk d entry reach => clear_of_halts entry arityOpt runOpt d reach⟩
  · have hcov : checkNodeCoverage c.lowerReplay.cert
        ((c.lowerReplay.entryReplay :: c.lowerReplay.helperReplays).map (·.label?)) = true := by
      simpa only [List.map_cons, c.lowerReplay.hEntryLabel] using c.lowerReplay.hCoverage
    have hall := List.all_eq_true.mp
      (LowerProgramReplay.all_nodes_of_replays (c.lowerReplay.entryReplay :: c.lowerReplay.helperReplays) hcov)
    obtain ⟨blk, call, found, refused, clearCall⟩ :=
      ir_refused_clear_of_source_clear (ctx := c.lowerReplay.ctx) c.lowerReplay.regFacts c.lowerReplay.narrowFacts
        c.lowerReplay.hRoot
        (fun n hn => checkCellNode_sound c.lowerReplay.ctx n (guardInput C x) c.lowerReplay.regFacts
          c.lowerReplay.narrowFacts c.lowerReplay.hKinds clean (hall n hn))
        start zero clean externs arity (seenBy_stable hC) clear refuses
    refine ⟨fun blk' d entry reach => ?_, fun blk' d entry reach => ?_⟩
    · cases found.symm.trans entry
      exact clear_of_refused entry arity refused clearCall d reach
    · obtain ⟨fuel, run⟩ := (refused_entry_iff (x := guardInput C x) found).2 refused
      obtain ⟨fuel', runOpt⟩ := opt.1 fuel _ _ _ _ _ (.refused call) (by simp) run
      exact clear_of_refused (C := C) (x := x) entry arityOpt ((refused_entry_iff (x := guardInput C x) entry).1 ⟨fuel', runOpt⟩)
        clearCall d reach

/-! ## A program without calls to other programs -/

def noInvokeStmt : Stmt → Bool
  | .syscall _ sym _ => sym != "sol_invoke_signed_c"
  | _ => true

def noInvokeFunc (f : Func) : Bool := f.blocks.toList.all fun b => b.stmts.toList.all noInvokeStmt

def noInvoke (p : Program) : Bool := noInvokeFunc p.entry && p.helpers.toList.all noInvokeFunc

theorem callsClear_of_noInvoke (C : Clear) {p : Program} (h : noInvoke p = true) (x : Input) : CallsClear C p x := by
  intro blk c entry reach dst sym args rest head invoke
  obtain ⟨f, inFunc, b, hb, inBlock⟩ := reach_stmts entry reach _ (head ▸ List.mem_cons_self)
  have func : noInvokeFunc f = true := by
    simp only [noInvoke, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.1 inFunc with rfl | helper
    · exact h.1
    · exact h.2 f helper
  have stmt := List.all_eq_true.1 (List.all_eq_true.1 func b hb) _ inBlock
  subst invoke
  simp [noInvokeStmt] at stmt

end LeanSVM.Compiler.CpiSafe
