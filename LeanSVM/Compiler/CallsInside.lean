/-
  Where the accounts of a call to another program lie, along a run (lean-svm#173).

  A program with `alloc` owes this of every call it makes: the accounts lie below `2 ^ 64` with all the data they may
  have. It is stated over the cursors of a run, the form in which the other obligations on calls are stated. Here it is
  carried to the rewrite that the cell check runs on, and to the form the spill check's argument uses.
-/
import LeanSVM.Compiler.CellNormalSound
import LeanSVM.Compiler.LowerStackCell
import LeanSVM.Compiler.SpillReachability
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.CallsInside

open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics LowerProofs LowerIRBridge
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramCallRefinement CertifiedAdmissibility
open ExecutionContract LowerStackCell LowerCertificate CompileProofs SpillReachability CellNormal
open LeanSVM.Compiler.Proofs

/-- The accounts of every call to another program that the run of `p` reaches, and that the host answers, lie below
`2 ^ 64` with all the data they may have. -/
def CursorInside (p : Program) (x : Input) : Prop :=
  ∀ blk c dst args rest, findBlock? p.entry.blocks.toList 0 = some blk → CursorReach p (initCursor p x blk) c →
    c.stmts = .syscall dst "sol_invoke_signed_c" args :: rest →
    solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs c.st args) c.st.mem c.env ≠ none →
    CallInside c.st.mem (evalCallArgs c.st args)

private theorem entry_block {p : Program} {x : Input} {f : Func} {loc : Location} {ir : IRState} {env : SvmMeta}
    (h : IRReach p x f loc ir env) :
    (f = p.entry ∧ loc = .block 0) ∨ ∃ blk, findBlock? p.entry.blocks.toList 0 = some blk := by
  induction h with
  | entry => exact .inl ⟨rfl, rfl⟩
  | body _ found ih =>
    rcases ih with ⟨rfl, at_⟩ | ih
    · cases at_
      exact .inr ⟨_, found⟩
    · exact .inr ih
  | jump _ found _ _ _ _ ih =>
    rcases ih with ⟨rfl, at_⟩ | ih
    · cases at_
      exact .inr ⟨_, found⟩
    · exact .inr ih
  | plain _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)
  | syscall _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)
  | callee _ _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)
  | resume _ _ _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)
  | calleeTagWord _ _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)
  | resumeTagWord _ _ _ _ ih => exact .inr (ih.resolve_left fun h => nomatch h.2)

/-- Every state of `IRReach` is at a cursor of the run. -/
private theorem cursor_of_irReach {p : Program} {x : Input} {blk : Block}
    (entry : findBlock? p.entry.blocks.toList 0 = some blk) {f : Func} {loc : Location} {ir : IRState} {env : SvmMeta}
    (h : IRReach p x f loc ir env) :
    match loc with
    | .block bid => ∀ b, findBlock? f.blocks.toList bid = some b →
        CursorReach p (initCursor p x blk) ⟨f, bid, b.stmts.toList, ir, env⟩
    | .stmts ss => ∃ bid, CursorReach p (initCursor p x blk) ⟨f, bid, ss, ir, env⟩ := by
  induction h with
  | entry =>
    intro b found
    rw [entry] at found
    cases found
    exact .first
  | body _ found ih => exact ⟨_, ih _ found⟩
  | @plain f s ss ir env ir' _ run ih =>
    obtain ⟨bid, ih⟩ := ih
    have plain : isPlainStmt s = true := by
      cases s <;> first | rfl | (simp [evalIRStmt] at run)
    exact ⟨bid, .step ih (IRStep.plain rfl plain run)⟩
  | @syscall f dst sym args ss ir env rv mem' env' _ run ih =>
    obtain ⟨bid, ih⟩ := ih
    have same : retState ir dst rv mem' = hostResult ir dst rv mem' := by cases dst <;> rfl
    exact ⟨bid, same ▸ .step ih (IRStep.syscall rfl run)⟩
  | callee _ helper _ ih =>
    obtain ⟨bid, ih⟩ := ih
    intro b found
    exact .enter ih rfl helper found
  | @resume f dst name args ss ir env hf fuel rv mem' env' _ helper size run ih =>
    obtain ⟨bid, ih⟩ := ih
    have same : retState ir dst rv mem' = hostResult ir dst rv mem' := by cases dst <;> rfl
    cases fuel with
    | zero => simp only [evalIRProgBlocks] at run; cases run
    | succ k =>
      cases found : findBlock? hf.blocks.toList 0 with
      | none => simp only [evalIRProgBlocks, found] at run; cases run
      | some blk0 =>
        rw [evalBlocks_succ p hf k 0 _ _ blk0 found] at run
        obtain ⟨ce, segs, ret⟩ := cursor_sound p k _ _ (by simp) run
        exact ⟨bid, same ▸ .step ih (IRStep.call rfl helper (beq_iff_eq.mpr size) found segs ret)⟩
  | calleeTagWord _ helper _ ih =>
    obtain ⟨bid, ih⟩ := ih
    intro b found
    exact .enterTagWord ih rfl helper found
  | @resumeTagWord f t w name args ss ir env hf fuel a b mem' env' _ helper size run ih =>
    obtain ⟨bid, ih⟩ := ih
    cases fuel with
    | zero => simp only [evalIRProgBlocks] at run; cases run
    | succ k =>
      cases found : findBlock? hf.blocks.toList 0 with
      | none => simp only [evalIRProgBlocks, found] at run; cases run
      | some blk0 =>
        rw [evalBlocks_succ p hf k 0 _ _ blk0 found] at run
        obtain ⟨ce, segs, ret⟩ := cursor_sound p k _ _ (by simp) run
        exact ⟨bid, .step ih (IRStep.callTagWord rfl helper (beq_iff_eq.mpr size) found segs ret)⟩
  | @jump f bid ir env b fuel ir' env' tgt args tb _ found run term target size ih =>
    intro b' found'
    rw [target] at found'
    cases found'
    have body := (ih b found).segs (stmts_sound p fuel (fun k _ => cursor_sound p k) _ _ _ _ _ f bid run)
    exact .step body (IRStep.jump rfl found term target (beq_iff_eq.mpr size))

theorem callsInside_of_cursor {p : Program} {x : Input} (h : CursorInside p x) : CallsInside p x := by
  intro f dst args ss ir env reach answered
  obtain ⟨blk, entry⟩ := (entry_block reach).resolve_left fun h => nomatch h.2
  obtain ⟨_, cursor⟩ := cursor_of_irReach entry reach
  exact h blk _ dst args ss entry cursor rfl answered

/-- The rewrite of the cell check makes the same calls. -/
theorem cursorInside_normal {facts : List FuncFacts} {raw norm : Program} {x : Input}
    (ok : checkNormal facts raw norm = true) (h : CursorInside raw x) : CursorInside norm x := by
  intro blk' c' dst args rest found' reach' head answered
  obtain ⟨blk, found, rel⟩ := Rel.init_back ok (x := x) found'
  have follow : ∀ c', CursorReach norm (initCursor norm x blk') c' →
      ∃ c, CursorReach raw (initCursor raw x blk) c ∧ Rel c c' := by
    intro c' reach'
    induction reach' with
    | first => exact ⟨_, .first, rel⟩
    | step _ one ih =>
      obtain ⟨a, reach, rel⟩ := ih
      obtain ⟨b, step, rel'⟩ := sim_step_back ok rel one
      exact ⟨b, .step reach step, rel'⟩
    | @enter c' dst name args rest hg blk2 _ head helper entry ih =>
      obtain ⟨a, reach, rel⟩ := ih
      obtain ⟨s, ss, f, head', one, holds, _⟩ := rel.next_back head
      obtain rfl : _ = s := (checkStmt_sound holds one).resolve_right fun w => by cases w.2.1
      obtain ⟨hf, blk1, helper', entry', _, inner⟩ := Rel.call_back ok (vals := args.toList.map c'.st.vregs)
        (mem := c'.st.mem) (sp := c'.st.stackPtr + 4096) (ro := c'.st.rodataBase) (bytes := c'.st.rodataBytes)
        (env := c'.env) helper entry
      refine ⟨calleeInit a hf blk1 args, .enter reach head' helper' entry', ?_⟩
      unfold calleeInit
      rw [show a.st = c'.st from rel.st.symm, show a.env = c'.env from rel.env.symm]
      exact inner
    | @enterTagWord c' tag word name args rest hg blk2 _ head helper entry ih =>
      obtain ⟨a, reach, rel⟩ := ih
      obtain ⟨s, ss, f, head', one, holds, _⟩ := rel.next_back head
      obtain rfl : _ = s := (checkStmt_sound holds one).resolve_right fun w => by cases w.2.1
      obtain ⟨hf, blk1, helper', entry', _, inner⟩ := Rel.call_back ok (vals := args.toList.map c'.st.vregs)
        (mem := c'.st.mem) (sp := c'.st.stackPtr + 4096) (ro := c'.st.rodataBase) (bytes := c'.st.rodataBytes)
        (env := c'.env) helper entry
      refine ⟨calleeInit a hf blk1 args, .enterTagWord reach head' helper' entry', ?_⟩
      unfold calleeInit
      rw [show a.st = c'.st from rel.st.symm, show a.env = c'.env from rel.env.symm]
      exact inner
  obtain ⟨c, reach, rel'⟩ := follow c' reach'
  obtain ⟨s, ss, f, head', one, holds, _⟩ := rel'.next_back head
  obtain rfl : _ = s := (checkStmt_sound holds one).resolve_right fun w => by cases w.2.1
  rw [rel'.st, rel'.env] at answered
  rw [rel'.st]
  exact h blk c dst args ss found reach head' answered

end LeanSVM.Compiler.CallsInside

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CallsInside."
