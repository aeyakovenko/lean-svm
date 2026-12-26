import LeanSVM.Compiler.CpiClear
import LeanSVM.Compiler.CpiContract
import LeanSVM.Compiler.EndToEndRefusal
import LeanSVM.Compiler.Meaning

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
open LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract
open LeanSVM.Compiler.Meaning (SourceRefusesWith)
open LeanSVM.Compiler.StrictElfDischargeCursor

/-! ## What a call may be shown -/

/-- What the decoded call points to is outside `priv`, and the accounts it names lie in the account input. The call's
    header and its info array are not here: their addresses are arguments, and the static check has them. -/
structure Seen (priv : Ptr → Prop) (m : UInt64 → UInt8) (inv : CpiInvocation) : Prop where
  program : SpanVis priv inv.progKeyPtr 32
  data : SpanVis priv inv.dataPtr inv.dataLen.toNat
  metas : SpanVis priv inv.metasPtr (inv.metasLen.toNat * 16)
  metaKeys : ∀ k ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, SpanVis priv k.pubkeyPtr 32
  infos : ∀ i ∈ inv.infos, Account i
  slots : ∀ cs ∈ inv.callerSlots, Account cs.info

/-- `Seen` for a program: the private bytes and the stack cell that the lowering may differ on. -/
def seenBy (priv : Ptr → Prop) (p : Program) : Clear := Seen fun a => priv a ∨ CellByte p.allocates a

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

/-! ## What a program owes -/

/-- The guard with its own error code: `C`'s calls go to `h`, the others fail with `n`. -/
noncomputable def guardCode (n : UInt64) (C : Clear) (h : Handler) : Handler := by
  classical exact fun m inv => if C m inv then h m inv else (n, m)

/-- The step with the handler of its state replaced. -/
def onHandler {α : Type} (g : Handler) : SvmStep α → SvmStep α
  | .ok a t => .ok a { t with cpiHandler := g }
  | .err c t => .err c { t with cpiHandler := g }

/-- **The program's obligation.** On every input of the runtime contract the entry runs the same under the guarded
    handler, whatever the guard's code. -/
def RunsSameGuarded (C : Input → Clear) (f : Entrypoint) : Prop :=
  ∀ (x : Input) (s : SvmState), RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    ∀ n : UInt64, n ≠ 0 →
      f ACC_MEM_LO { s with cpiHandler := guardCode n (C x) s.cpiHandler } =
        onHandler (guardCode n (C x) s.cpiHandler) (f ACC_MEM_LO s)

/-- The source correspondence with the code of a refusal, as `Meaning.entry_runs_code` gives it. -/
def CorrespondenceWithCode (f : Entrypoint) (m : MonoProgram) (ro : MonoRodata) : Prop :=
  ∀ (x : Input) (s : SvmState), InputRep x s → RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    ∀ (code : UInt64) (s' : SvmState), SolanaM.runEntry (f x.ptr) s = (code, s') →
      (∃ y, MonoHalts m ro x y ∧ OutputRep x y code s') ∨
        (code ≠ 0 ∧ ∃ c s₁, f ACC_MEM_LO s = .err c s₁ ∧ SourceRefusesWith m ro x c)

/-- From the obligation to the calls of the lowered source, halting and refusing runs both. -/
theorem sourceCallsClear_of_runsSame {C : Input → Clear} {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    (corr : CorrespondenceWithCode f m ro) (same : RunsSameGuarded C f)
    (x : Input) (s : SvmState) (contract : RuntimeInputContract x s) (stack : x.initStackSp = sbpfInitStackSp) :
    SourceCallsClear (C x) m ro x := by
  sorry

/-! ## The supplier -/

/--
Order, so there is no circle: source (under the guard) -> lowered and optimized IR, by the refinements, at the
guarded input -> `CallsClear` at the input itself. The step from the optimized IR to the ELF comes after this and
takes `CallsClear` from here; nothing here uses it.
-/
theorem callsClear_of_source (c : FullCursorReplayCertificate) (f : Entrypoint) (tcb : NamedFrontendTcb c f)
    (externs : checkExternNodes c.lowerReplay.ctx = true)
    (x : Input) (s : SvmState) (contract : RuntimeInputContract x s) (stack : x.initStackSp = sbpfInitStackSp)
    (priv : Ptr → Prop) (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat)
    (clear : SourceCallsClear (seenBy priv c.lowerReplay.target) c.lowerReplay.monoProg c.lowerReplay.rodata x) :
    CallsClear (seenBy priv c.lowerReplay.target) c.lowerReplay.target x ∧
      CallsClear (seenBy priv c.lowerReplay.target) c.optReplay.optProg x := by
  sorry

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
