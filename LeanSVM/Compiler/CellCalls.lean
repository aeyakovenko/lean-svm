/-
  What the stack cell asks of the calls to other programs (`lean-svm#173`).

  A program with `alloc` counts the allocated bytes in one stack cell, which the compiled frames keep as it is. A call
  to another program runs on a memory that may differ in that cell, so it must read nothing of it.
-/
import LeanSVM.Compiler.LowerStackCell
import LeanSVM.Compiler.CpiContract
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.CellInvoke

open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics LowerProofs LowerCertificate
open LowerIRBridge LowerStackCell CompileProofs ExecutionContract ProgramEndToEnd ProgramCallRefinement
open LeanSVM.Compiler.Proofs CertifiedAdmissibility
open ProgramRefinement ProgramMachine HostSafeCert RuntimeHostSafety LowerSyscallFraming

/-- **What the cell asks of the calls to other programs.** At every one that `p` reaches from `x`, the handler keeps
the stack cell private, and, where the info array is not in the cell, a call that is answered on some memory differing in the cell only reads nothing of the cell
on one such memory. A program without such calls has this trivially (`of_free`). -/
def CellCalls (p : Program) (x : Input) : Prop :=
  p.allocates = true → ∀ blk c dst args rest, findBlock? p.entry.blocks.toList 0 = some blk →
    CursorReach p (initCursor p x blk) c → c.stmts = .syscall dst "sol_invoke_signed_c" args :: rest →
    HostRespectsPrivate (CellByte true) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler ∧
      x.hostState.cpiBaselineMem = none ∧
      (RuntimeCpiPrivacy.SpanVis (CellByte true) (evalCallArgs c.st args).2.1
          (56 * (evalCallArgs c.st args).2.2.1.toNat) →
      ∀ mem, MemAgreeOutside (CellByte true) c.st.mem mem →
        solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs c.st args) mem c.env ≠ none →
        ∃ m, MemAgreeOutside (CellByte true) c.st.mem m ∧
          CpiSafe.Seen (CellByte true) m (invocation m c.env (evalCallArgs c.st args)))

/-! ### Every cursor that the run reaches -/

/-- The cursor is in a function of the program, at a suffix of one of its blocks. -/
def InProg (p : Program) (c : IRCursor) : Prop :=
  c.func ∈ p.entry :: p.helpers.toList ∧ ∃ b ∈ c.func.blocks.toList, ∀ s ∈ c.stmts, s ∈ b.stmts.toList

theorem inProg_block {p : Program} {f : Func} {bid : BlockId} {blk : Block} {st : IRState} {env : SvmMeta}
    (inside : f ∈ p.entry :: p.helpers.toList) (found : findBlock? f.blocks.toList bid = some blk) :
    InProg p { func := f, bid := bid, stmts := blk.stmts.toList, st := st, env := env } :=
  ⟨inside, blk, List.mem_of_find?_eq_some found, fun _ h => h⟩

private theorem inProg_tail {p : Program} {c : IRCursor} {s : Stmt} {rest : List Stmt} {st : IRState}
    {env : SvmMeta} (h : InProg p c) (head : c.stmts = s :: rest) :
    InProg p { c with stmts := rest, st := st, env := env } := by
  obtain ⟨inside, b, hb, sub⟩ := h
  exact ⟨inside, b, hb, fun t ht => sub t (head ▸ List.mem_cons_of_mem _ ht)⟩

theorem inProg_step {p : Program} {c c' : IRCursor} (h : InProg p c) (s : IRStep p c c') : InProg p c' := by
  cases s with
  | plain head => exact inProg_tail (st := _) (env := c.env) h head
  | syscall head => exact inProg_tail (st := _) (env := _) h head
  | call head => exact inProg_tail (st := _) (env := _) h head
  | callTagWord head => exact inProg_tail (st := _) (env := _) h head
  | jump _ _ _ target => exact inProg_block h.1 target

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

/-- A program whose frames keep no cell, or that calls no other program, has nothing to show. -/
def Free (p : Program) : Prop := p.allocates = false ∨ programUsesSyscall p "sol_invoke_signed_c" = false

instance (p : Program) : Decidable (Free p) := by unfold Free; infer_instance

theorem of_free {p : Program} {x : Input} (free : Free p) : CellCalls p x := by
  intro allocates blk c dst args rest found reach head
  rcases free with free | none
  · rw [allocates] at free
    cases free
  obtain ⟨f, inFunc, b, hb, inBlock⟩ := reach_stmts found reach _ (head ▸ List.mem_cons_self)
  have used : programUsesSyscall p "sol_invoke_signed_c" = true :=
    List.any_eq_true.2 ⟨f, inFunc, List.any_eq_true.2 ⟨b, hb, List.any_eq_true.2 ⟨_, inBlock, beq_self_eq_true _⟩⟩⟩
  rw [none] at used
  cases used

end LeanSVM.Compiler.CellInvoke

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CellInvoke."
