/-
  LeanSVM.Compiler.DataLenBoundsNeutral
  Rewrites for the universal-rejection witnesses: on statements that gain no walk facts, and from
  an empty walk, `checkAndStepStmts` is the flat `PtrKind` transfer (`aeyakovenko/lean-svm#136`).
-/
import LeanSVM.Compiler.DataLenBoundsSound

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler

/-! ### Statements that gain no walk facts -/

theorem walkKill_nil (d : VReg) : walkKill [] d = [] := rfl

theorem walk_setOpt (dst : Option VReg) (env : DataLenEnv) (h : env.walk = []) :
    (match dst with | some d => env.setReg d .unknown | none => env).walk = [] := by
  cases dst
  · exact h
  · show (env.setReg _ .unknown).walk = []
    rw [walk_setReg, h]
    rfl

theorem walk_refineCmpTrue (op : CmpOp) (slot : Nat) (bound : UInt64) (env : DataLenEnv) :
    (refineCmpTrue op slot bound env).walk = env.walk := by
  have h : ∀ k, (env.raiseMinLen slot k).walk = env.walk := fun k => by
    unfold DataLenEnv.raiseMinLen
    dsimp only
    split
    all_goals rfl
  cases op
  case ne =>
    unfold refineCmpTrue
    dsimp only
    split
    · exact h _
    · rfl
  all_goals first | exact h _ | rfl

theorem walkReadOk_nil {env : DataLenEnv} {base : VReg} {disp : Int} {w : Nat}
    (h : env.walk = []) : walkReadOk env base disp w = false := by
  simp [walkReadOk, h, walkGet]

theorem foldedBase_slot0 (n : Nat) (disp : Int) (w : Nat) :
    foldedBaseOk n (.slotBase 0) disp w = true := rfl

/-- `add` of a non-negative immediate, and 8-byte loads, gain nothing from an empty walk. -/
def walkNeutral : Stmt → Bool
  | .binImm .add64 _ _ imm => decide (0 ≤ imm.toInt)
  | .load .b8 _ _ _ => true
  | .constImm _ _ => true
  | .stackAddr _ _ => true
  | .syscall _ _ _ => true
  | _ => false

def coreStmts (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert)) :
    List Stmt → DataLenEnv → Option DataLenEnv
  | [], env => some env
  | s :: rest, env =>
    match checkAndStepStmtCore numSlots curRank helpers helperCerts env s with
    | some env' => coreStmts numSlots curRank helpers helperCerts rest env'
    | none => none

theorem stmts_eq_core (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert)) (l : List Stmt) (env : DataLenEnv)
    (hw : env.walk = []) (hl : l.all walkNeutral = true) :
    checkAndStepStmts numSlots curRank helpers helperCerts l env =
      coreStmts numSlots curRank helpers helperCerts l env := by
  induction l generalizing env with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    have hStep : checkAndStepStmt numSlots curRank helpers helperCerts env s =
        checkAndStepStmtCore numSlots curRank helpers helperCerts env s ∧
        ∀ env', checkAndStepStmtCore numSlots curRank helpers helperCerts env s = some env' →
          env'.walk = [] := by
      have hN := hl.1
      unfold walkNeutral at hN
      split at hN
      · rename_i d lhs imm
        have h0 : ¬ imm.toInt < 0 := Int.not_lt.mpr (of_decide_eq_true hN)
        have h1 : (imm == -1) = false := by
          refine beq_eq_false_iff_ne.mpr fun he => h0 ?_
          rw [he]
          decide
        have hPost : ∀ e, walkPost numSlots env (.binImm .add64 d lhs imm) e = e := fun e => by
          simp [walkPost, hw, walkGet, h0, h1]
        refine ⟨?_, fun env' h => ?_⟩
        · unfold checkAndStepStmt
          exact (congrArg (Option.map · _) (funext hPost)).trans (congrFun Option.map_id _)
        · simp only [checkAndStepStmtCore, Option.some.injEq] at h
          rw [← h, walk_setReg, hw]
          rfl
      · rename_i d base off
        have hPost : ∀ e, walkPost numSlots env (.load .b8 d base off) e = e := fun e => by
          simp [walkPost, hw, walkGet]
        refine ⟨?_, fun env' h => ?_⟩
        · unfold checkAndStepStmt
          exact (congrArg (Option.map · _) (funext hPost)).trans (congrFun Option.map_id _)
        · simp only [checkAndStepStmtCore] at h
          split at h
          · cases h
          · cases h
            rw [walk_setReg, hw]
            rfl
      · rename_i d val
        refine ⟨?_, fun env' h => ?_⟩
        · unfold checkAndStepStmt
          exact (congrArg (Option.map · _) (funext fun _ => rfl)).trans (congrFun Option.map_id _)
        · simp only [checkAndStepStmtCore, Option.some.injEq] at h
          rw [← h, walk_setReg, hw]
          rfl
      · rename_i d off
        refine ⟨?_, fun env' h => ?_⟩
        · unfold checkAndStepStmt
          exact (congrArg (Option.map · _) (funext fun _ => rfl)).trans (congrFun Option.map_id _)
        · simp only [checkAndStepStmtCore, Option.some.injEq] at h
          rw [← h, walk_setReg, hw]
          rfl
      · rename_i dst sym args
        refine ⟨?_, fun env' h => ?_⟩
        · unfold checkAndStepStmt
          exact (congrArg (Option.map · _) (funext fun _ => rfl)).trans (congrFun Option.map_id _)
        · simp only [checkAndStepStmtCore] at h
          split at h
          · cases h
            exact walk_setOpt dst env hw
          · split at h
            · split at h
              · split at h
                · split at h
                  · cases h
                    exact walk_setOpt dst env hw
                  · cases h
                · cases h
              · cases h
            · split at h
              · split at h
                · split at h
                  · cases h
                    exact walk_setOpt dst env hw
                  · cases h
                · cases h
              · split at h
                · split at h
                  · split at h
                    · cases h
                      exact walk_setOpt dst env.scrubDataLen rfl
                    · cases h
                  · cases h
                · split at h
                  · split at h
                    · cases h
                      exact walk_setOpt dst env hw
                    · cases h
                  · cases h
      · cases hN
    simp only [checkAndStepStmts, coreStmts, hStep.1]
    cases h : checkAndStepStmtCore numSlots curRank helpers helperCerts env s with
    | none => rfl
    | some env' => exact ih env' (hStep.2 env' h) hl.2

end LeanSVM.Compiler.DataLenBounds
