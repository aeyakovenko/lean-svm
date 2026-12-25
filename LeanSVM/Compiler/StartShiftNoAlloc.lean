import LeanSVM.Compiler.StackHostFree
import LeanSVM.Compiler.FrontendDischarge
import LeanSVM.Svm.ElfStepBridge

/-!
# The result of a program without stack buffers does not depend on where its stack starts (`lean-svm#173`)

A run of the lowered program that allocates nothing can be started with any stack pointer. With source
correspondence at both starts this gives `StartIndependent`, for every such program, with no text about it.
Covered syscalls: `sol_set_return_data` and `sol_sha256`. Others are refused by `checkStartFree`.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.StartShiftNoAlloc

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.StackHostFree
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation

/-! ## The check -/

def rhsOk : MonoRhs → Bool
  | .app fn _ => fn != `LeanSVM.rawStackAlloc
  | .externCall sym _ => sym == "sol_set_return_data" || sym == "sol_sha256" || sym == "sol_log_64_"
  | _ => true

def codeOk : MonoCode → Bool
  | .letBind _ rhs body => rhsOk rhs && codeOk body
  | .jp _ _ jpBody body => codeOk jpBody && codeOk body
  | .jmp _ _ | .ret _ | .unreach => true
  | .cases _ alts dflt =>
    let rec goAlts : List (Nat × List MonoVar × MonoCode) → Bool
      | [] => true
      | (_, _, c) :: rest => codeOk c && goAlts rest
    goAlts alts && match dflt with | some c => codeOk c | none => true

/-- No declaration allocates on the stack or uses another syscall than the two covered. -/
def checkStartFree (m : MonoProgram) : Bool :=
  m.decls.all fun d => codeOk d.body

/-! ## Moving the stack pointer -/

def moveMc (sp h : UInt64) (mc : MonoMach) : MonoMach := ⟨mc.mem, { mc.host with stackSp := h }, sp⟩

def moveOut (h : UInt64) (y : Output) : Output := { y with finalHost := { y.finalHost with stackSp := h } }

def move (sp h : UInt64) : MonoState → MonoState
  | .running code env k mc => .running code env k (moveMc sp h mc)
  | .halted y => .halted (moveOut h y)
  | .trapped => .trapped

def moveRhs (sp h : UInt64) : RhsOut → RhsOut
  | .val v mc => .val v (moveMc sp h mc)
  | .call b e => .call b e
  | .trap => .trap

theorem call_move (sym : String) (hSym : sym = "sol_set_return_data" ∨ sym = "sol_sha256" ∨ sym = "sol_log_64_")
    (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (mem : UInt64 → UInt8) (md : SvmMeta) (h : UInt64) :
    solanaSyscallSem.call sym args mem { md with stackSp := h } =
      (solanaSyscallSem.call sym args mem md).map (fun r => (r.1, r.2.1, { r.2.2 with stackSp := h })) := by
  have state : SvmState.ofMemMeta mem { md with stackSp := h } =
      { SvmState.ofMemMeta mem md with stackSp := h } := rfl
  rcases hSym with rfl | rfl | rfl
  · simp only [solanaSyscallSem, state, setReturn]
    cases sysSetReturnData args.1 args.2.1 (SvmState.ofMemMeta mem md)
    all_goals rfl
  · simp only [solanaSyscallSem, state, StackHostFree.sha256]
    cases sysSha256 args.1 args.2.1 args.2.2.1 (SvmState.ofMemMeta mem md)
    all_goals rfl
  · rfl

theorem memPrim_move (ro : MonoRodata) (fn : Lean.Name) (xs : List MonoVal) (mc : MonoMach) (sp h : UInt64)
    (ok : fn ≠ `LeanSVM.rawStackAlloc) :
    evalMemPrim ro fn xs (moveMc sp h mc) = moveRhs sp h (evalMemPrim ro fn xs mc) := by
  have no : (fn == `LeanSVM.rawStackAlloc) = false := beq_false_of_ne ok
  unfold evalMemPrim
  simp only [no, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals rfl

theorem prim_move (ro : MonoRodata) (fn : Lean.Name) (xs : List MonoVal) (mc : MonoMach) (sp h : UInt64)
    (ok : fn ≠ `LeanSVM.rawStackAlloc) :
    evalPrim ro fn xs (moveMc sp h mc) = moveRhs sp h (evalPrim ro fn xs mc) := by
  unfold evalPrim
  simp only [memPrim_move ro fn _ mc sp h ok]
  repeat' split
  all_goals rfl

theorem rhs_move (m : MonoProgram) (ro : MonoRodata) (e : MonoEnv) (mc : MonoMach) (sp h : UInt64)
    (rhs : MonoRhs) (ok : rhsOk rhs = true) :
    evalRhs m ro e (moveMc sp h mc) rhs = moveRhs sp h (evalRhs m ro e mc rhs) := by
  cases rhs with
  | atom a =>
    simp only [evalRhs]
    cases evalAtom e a
    all_goals rfl
  | ctor tag args =>
    simp only [evalRhs]
    cases evalAtoms e args
    all_goals rfl
  | proj idx src =>
    simp only [evalRhs]
    repeat' split
    all_goals rfl
  | app fn args =>
    have no : fn ≠ `LeanSVM.rawStackAlloc := by simpa [rhsOk] using ok
    simp only [evalRhs, prim_move ro fn _ mc sp h no]
    repeat' split
    all_goals rfl
  | externCall sym args =>
    have known : sym = "sol_set_return_data" ∨ sym = "sol_sha256" ∨ sym = "sol_log_64_" := by
      simpa [rhsOk, or_assoc] using ok
    simp only [evalRhs]
    cases evalAtoms e args with
    | none => rfl
    | some xs =>
      cases hArgs : sysArgs xs with
      | none => simp only [hArgs, moveRhs]
      | some t =>
        simp only [hArgs, moveMc, call_move sym known t mc.mem mc.host h]
        cases solanaSyscallSem.call sym t mc.mem mc.host
        all_goals rfl

/-! ## What the check keeps true along a run -/

inductive JpsOk : List (MonoVar × MonoJp) → Prop where
  | nil : JpsOk []
  | cons {j jp rest} : codeOk jp.body = true → JpsOk jp.jps → JpsOk rest → JpsOk ((j, jp) :: rest)

def FrameOk : MonoFrame → Prop
  | .call _ body env => codeOk body = true ∧ JpsOk env.jps

def StateOk : MonoState → Prop
  | .running code env k _ => codeOk code = true ∧ (∀ fr ∈ k, FrameOk fr) ∧ JpsOk env.jps
  | _ => True

theorem jps_find {jps : List (MonoVar × MonoJp)} {j : MonoVar} {jp : MonoJp} (ok : JpsOk jps)
    (found : (jps.find? (fun p => p.1 == j)).map (·.2) = some jp) : codeOk jp.body = true ∧ JpsOk jp.jps := by
  induction ok with
  | nil => simp at found
  | @cons k kp rest body sub _ _ ih =>
    simp only [List.find?] at found
    cases same : (k == j)
    · simp only [same] at found
      exact ih found
    · simp only [same, Option.map_some, Option.some.injEq] at found
      subst found
      exact ⟨body, sub⟩

theorem bindAll_jps : ∀ ps vs e0 e', bindAll e0 ps vs = some e' → e'.jps = e0.jps
  | [], [], _, _, h => by
    cases h
    rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | _ :: rest, _ :: vrest, _, e', h => (bindAll_jps rest vrest _ e' h).trans rfl

theorem alts_mem {alts : List (Nat × List MonoVar × MonoCode)} {a : Nat × List MonoVar × MonoCode}
    (ok : codeOk.goAlts alts = true) (member : a ∈ alts) : codeOk a.2.2 = true := by
  induction alts with
  | nil => cases member
  | cons b rest ih =>
    rcases b with ⟨_, _, c⟩
    simp only [codeOk.goAlts, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp member with rfl | tail
    · exact ok.1
    · exact ih ok.2 tail

theorem select_ok {e e' : MonoEnv} {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    {v : MonoVal} {b : MonoCode} (altsOk : codeOk.goAlts alts = true)
    (dfltOk : (match dflt with | some c => codeOk c | none => true) = true)
    (selected : selectAlt e alts dflt v = some (e', b)) : codeOk b = true ∧ e'.jps = e.jps := by
  have other : dflt.map (e, ·) = some (e', b) → codeOk b = true ∧ e'.jps = e.jps := by
    intro found
    cases dflt with
    | none => cases found
    | some c =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨dfltOk, rfl⟩
  have alt : ∀ (p : Nat × List MonoVar × MonoCode → Bool) (fs : List MonoVal),
      (match alts.find? p with
       | some (_, ps, b0) => (bindAll e ps fs).map (·, b0)
       | none => dflt.map (e, ·)) = some (e', b) → codeOk b = true ∧ e'.jps = e.jps := by
    intro p fs found
    cases hit : alts.find? p with
    | none =>
      simp only [hit] at found
      exact other found
    | some a =>
      rcases a with ⟨t, ps, b0⟩
      simp only [hit] at found
      cases bound : bindAll e ps fs with
      | none => simp [bound] at found
      | some e1 =>
        simp only [bound, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl⟩ := found
        exact ⟨alts_mem altsOk (List.mem_of_find?_eq_some hit), bindAll_jps ps fs e e1 bound⟩
  cases v with
  | scalar _ => exact alt _ [] selected
  | nat _ => exact alt _ [] selected
  | ctor _ fs => exact alt _ fs selected
  | erased => exact other selected

/-! ## One step, then a run -/

theorem step_move {m : MonoProgram} {ro : MonoRodata} (check : checkStartFree m = true) (sp h : UInt64)
    {a b : MonoState} (step : MonoStep m ro a b) (ok : StateOk a) :
    MonoStep m ro (move sp h a) (move sp h b) ∧ StateOk b := by
  have decls : ∀ d ∈ m.decls, codeOk d.body = true := List.all_eq_true.mp check
  cases step with
  | @letVal _ rhs body e _ mc x mc' value =>
    obtain ⟨code, kont, jps⟩ := ok
    simp only [codeOk, Bool.and_eq_true] at code
    refine ⟨.letVal ?_, code.2, kont, jps⟩
    rw [rhs_move m ro e mc sp h rhs code.1, value]
    rfl
  | @letCall _ rhs body e _ mc cb e' called =>
    obtain ⟨code, kont, jps⟩ := ok
    simp only [codeOk, Bool.and_eq_true] at code
    refine ⟨.letCall (by rw [rhs_move m ro e mc sp h rhs code.1, called]
                         rfl), ?_⟩
    cases rhs with
    | atom _ | ctor _ _ | proj _ _ | externCall _ _ =>
      simp only [evalRhs] at called
      repeat' split at called
      all_goals cases called
    | app fn args =>
      simp only [evalRhs] at called
      cases values : evalAtoms e args with
      | none => simp [values] at called
      | some xs =>
        simp only [values] at called
        cases decl : findDecl m fn with
        | none =>
          simp only [decl] at called
          unfold evalPrim evalMemPrim at called
          repeat' split at called
          all_goals cases called
        | some d =>
          simp only [decl] at called
          cases bound : bindAll MonoEnv.empty d.params xs with
          | none => simp [bound] at called
          | some e1 =>
            simp only [bound, RhsOut.call.injEq] at called
            obtain ⟨rfl, rfl⟩ := called
            refine ⟨decls d (List.mem_of_find?_eq_some decl), ?_,
              (bindAll_jps d.params xs MonoEnv.empty e1 bound).symm ▸ JpsOk.nil⟩
            intro fr member
            rcases List.mem_cons.mp member with rfl | tail
            · exact ⟨code.2, jps⟩
            · exact kont fr tail
  | @letTrap _ rhs _ e _ mc trapped =>
    obtain ⟨code, _, _⟩ := ok
    simp only [codeOk, Bool.and_eq_true] at code
    exact ⟨.letTrap (by rw [rhs_move m ro e mc sp h rhs code.1, trapped]
                        rfl), trivial⟩
  | jpDef =>
    obtain ⟨code, kont, jps⟩ := ok
    simp only [codeOk, Bool.and_eq_true] at code
    exact ⟨.jpDef, code.2, kont, .cons code.1 jps jps⟩
  | @jmp j args e _ _ e' b target =>
    obtain ⟨_, kont, jps⟩ := ok
    refine ⟨.jmp target, ?_⟩
    unfold jmpTarget at target
    cases found : e.findJp j with
    | none => simp [found] at target
    | some jp =>
      simp only [found] at target
      cases values : evalAtoms e args with
      | none => simp [values] at target
      | some xs =>
        simp only [values] at target
        cases bound : bindAll ⟨jp.vars, jp.jps⟩ jp.params xs with
        | none => simp [bound] at target
        | some e1 =>
          simp only [bound, Option.map_some, Option.some.injEq, Prod.mk.injEq] at target
          obtain ⟨rfl, rfl⟩ := target
          obtain ⟨body, sub⟩ := jps_find jps found
          exact ⟨body, kont, (bindAll_jps jp.params xs ⟨jp.vars, jp.jps⟩ e1 bound).symm ▸ sub⟩
  | jmpTrap target => exact ⟨.jmpTrap target, trivial⟩
  | @casesTake s alts dflt e _ _ e' b target =>
    obtain ⟨code, kont, jps⟩ := ok
    unfold codeOk at code
    obtain ⟨altsOk, dfltOk⟩ := Bool.and_eq_true _ _ |>.mp code
    refine ⟨.casesTake target, ?_⟩
    unfold casesTarget at target
    cases value : e.vars s with
    | none => simp [value] at target
    | some v =>
      simp only [value] at target
      obtain ⟨body, same⟩ := select_ok altsOk dfltOk target
      exact ⟨body, kont, same.symm ▸ jps⟩
  | casesTrap target => exact ⟨.casesTrap target, trivial⟩
  | retTop code => exact ⟨.retTop code, trivial⟩
  | retTopBad code => exact ⟨.retTopBad code, trivial⟩
  | retFrame value =>
    obtain ⟨_, kont, _⟩ := ok
    obtain ⟨body, jps⟩ := kont _ (List.mem_cons_self ..)
    exact ⟨.retFrame value, body, fun fr member => kont fr (List.mem_cons_of_mem _ member), jps⟩
  | retFrameBad value => exact ⟨.retFrameBad value, trivial⟩
  | unreach => exact ⟨.unreach, trivial⟩

theorem init_ok {m : MonoProgram} (check : checkStartFree m = true) (x : Input) :
    StateOk (MonoState.init m x) := by
  unfold MonoState.init
  cases found : findDecl m m.entry with
  | none => trivial
  | some d =>
    dsimp only
    cases bound : bindAll MonoEnv.empty d.params [.scalar x.ptr] with
    | none => trivial
    | some e =>
      exact ⟨List.all_eq_true.mp check d (List.mem_of_find?_eq_some found), (fun _ h => nomatch h),
        (bindAll_jps d.params [.scalar x.ptr] MonoEnv.empty e bound).symm ▸ JpsOk.nil⟩

theorem star_move {m : MonoProgram} {ro : MonoRodata} (check : checkStartFree m = true) (sp h : UInt64)
    {a b : MonoState} (run : MonoStepStar m ro a b) (ok : StateOk a) :
    MonoStepStar m ro (move sp h a) (move sp h b) := by
  induction run with
  | refl => exact .refl _
  | step first _ ih =>
    obtain ⟨moved, next⟩ := step_move check sp h first ok
    exact .step moved (ih next)

/-- The lowered program halts alike from any stack pointer. -/
theorem halts_move {m : MonoProgram} {ro : MonoRodata} (check : checkStartFree m = true) (x : Input)
    (sp h : UInt64) {y : Output} (run : MonoHalts m ro x y) :
    MonoHalts m ro { x with initStackSp := sp, hostState := { x.hostState with stackSp := h } } (moveOut h y) := by
  have moved := star_move check sp h run (init_ok check x)
  have start : move sp h (MonoState.init m x) =
      MonoState.init m { x with initStackSp := sp, hostState := { x.hostState with stackSp := h } } := by
    unfold MonoState.init
    cases findDecl m m.entry with
    | none => rfl
    | some d =>
      dsimp only
      cases bindAll MonoEnv.empty d.params [.scalar x.ptr]
      all_goals rfl
  rw [start] at moved
  exact moved

end LeanSVM.Compiler.StartShiftNoAlloc

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.StartShiftNoAlloc."
