/-
  LeanSVM.Compiler.WitnessCommon (`lean-svm#173`): what the scans of the host-safety witnesses share: maps from
  registers to known values, and what a statement leaves of a register that it does not write.
-/
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Compiler.LowerReachBoundary
import LeanSVM.Verify.MemBytes

set_option autoImplicit false

namespace LeanSVM.Compiler.WitnessCommon

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerProofs ProgramRefinement
open SpillReachability CertifiedAdmissibility HostSafeCert LowerSyscallFraming RuntimeFrameSafety
open LeanSVM.Verify.MemBytes
open LowerObservation ExecutionContract ProgramCallRefinement ProgramMachine LowerReachEndToEnd

/-- The largest immediate or offset a scan follows. -/
def maxStep : Nat := 4096
/-- The largest offset or number a scan keeps. -/
def maxOff : Nat := 2 ^ 20

/-- The 8-byte word at `a`. -/
def wordAt (mem : Memory) (a : UInt64) : UInt64 := ({ mem := mem } : SvmState).readU64 a

theorem wordAt_store (mem : Memory) (a b v : UInt64) :
    wordAt (storeBytes mem a .b8 v) b = (({ mem := mem } : SvmState).writeU64 a v).readU64 b := by
  have h := svmState_writeU64_eq_storeBytes ({ mem := mem } : SvmState) a v
  change _ = wordAt (({ mem := mem } : SvmState).writeU64 a v).mem b
  rw [h]

theorem add_toNat {a : UInt64} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + UInt64.ofNat k).toNat = a.toNat + k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

def killReg {α : Type} (m : List (VReg × α)) (d : VReg) : List (VReg × α) := m.filter (fun kv => kv.1 != d)

theorem lookup_filter {α β : Type} [BEq α] [LawfulBEq α] (keep : α → Bool)
    (m : List (α × β)) (r : α) :
    (m.filter (fun kv => keep kv.1)).lookup r = if keep r then m.lookup r else none := by
  induction m with
  | nil =>
    cases keep r
    all_goals rfl
  | cons kv rest ih =>
    rcases kv with ⟨j, v⟩
    by_cases hrj : r = j
    · subst hrj
      cases hk : keep r
      · simp [hk, ih]
      · simp [hk]
    · have hb : (r == j) = false := beq_false_of_ne hrj
      cases hk : keep j
      · simp [hk, ih, List.lookup_cons, hb]
      · simp [hk, ih, List.lookup_cons, hb]

theorem lookup_killReg {α : Type} {m : List (VReg × α)} {d r : VReg} {v : α}
    (h : (killReg m d).lookup r = some v) : r ≠ d ∧ m.lookup r = some v := by
  unfold killReg at h
  rw [lookup_filter (fun j => j != d)] at h
  split at h
  next hk => exact ⟨bne_iff_ne.mp hk, h⟩
  next => cases h

theorem retState_keeps {ir : IRState} {dst : Option VReg} {rv : UInt64} {mem' : Memory}
    {q : VReg} (hq : dst ≠ some q) : (retState ir dst rv mem').vregs q = ir.vregs q := by
  cases dst with
  | none => rfl
  | some d =>
    have hne : q ≠ d := fun e => hq (by rw [e])
    simp only [retState, IRState.setVReg, IRState.setMem, beq_false_of_ne hne, Bool.false_eq_true,
      ↓reduceIte]

theorem evalIRStmt_keeps {s : Stmt} {ir ir' : IRState} {q : VReg}
    (he : evalIRStmt s ir = some ir') (hq : stmtWriteVReg? s ≠ some q) : ir'.vregs q = ir.vregs q := by
  have key : ∀ (d : VReg) (v : UInt64), some d ≠ some q → (ir.setVReg d v).vregs q = ir.vregs q := by
    intro d v h
    have hne : q ≠ d := fun e => h (by rw [e])
    simp only [IRState.setVReg, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  cases s with
  | constImm _ _ | constRodata _ _ | neg64 _ _ | cmp _ _ _ _ | load _ _ _ _ | mov _ _
  | loadStack _ _ _ | rodataLoad _ _ _ _ _ | stackAddr _ _ | alloc _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    exact key _ _ hq
  | binOp _ _ _ _ | binImm _ _ _ _ =>
    simp only [evalIRStmt] at he
    split at he
    · cases he
    split at he
    · cases he
    simp only [Option.some.injEq] at he
    subst he
    exact key _ _ hq
  | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at he
    subst he
    rfl
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
    simp only [evalIRStmt] at he
    cases he

theorem progStmts_keeps {p : Program} {fuel : Nat} {q : VReg} (hH : p.helpers.toList = [])
    (ss : List Stmt) (hW : ∀ s ∈ ss, stmtWriteVReg? s ≠ some q) (ir ir' : IRState) (env env' : Host)
    (h : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', env')) :
    ir'.vregs q = ir.vregs q := by
  induction ss generalizing ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at h
    cases h
    rfl
  | cons s rest ih =>
    have hs := hW s (List.mem_cons_self ..)
    have hRest := fun t ht => hW t (List.mem_cons_of_mem _ ht)
    rw [evalIRProgStmts_cons_eq] at h
    cases s with
    | syscall dst sym args =>
      dsimp only at h
      split at h
      · cases h
      · refine (ih hRest _ _ h).trans ?_
        cases dst with
        | none => rfl
        | some d => exact retState_keeps (ir := ir) (dst := some d) hs
    | call dst name args =>
      dsimp only at h
      rw [hH] at h
      cases h
    | callTagWord t w name args =>
      dsimp only at h
      rw [hH] at h
      cases h
    | _ =>
      dsimp only at h
      cases hStmt : evalIRStmt _ ir with
      | none =>
        rw [hStmt] at h
        cases h
      | some ir1 =>
        rw [hStmt] at h
        exact (ih hRest ir1 env h).trans (evalIRStmt_keeps hStmt hs)

end LeanSVM.Compiler.WitnessCommon

open Lean Elab Command in
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.WitnessCommon."
