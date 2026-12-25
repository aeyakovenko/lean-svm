/-
  LeanSVM.Compiler.SourceSimExecReturnData (`lean-svm#173`): the `sol_set_return_data` and
  `sol_sha256` steps of `svm_safe_exec`.
-/
import LeanSVM.Compiler.SourceSimExec
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Verify.MemBytes

set_option autoImplicit false

namespace LeanSVM.Compiler.SourceSimExec

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerSource LowerSemantics
open LowerReachEndToEnd SourceSimKit LowerSyscallFraming

/-- A valid `set_return_data` call succeeds. -/
theorem setReturnData_ok {p n : UInt64} (s : SvmState) (hLen : n ≤ MAX_RETURN_DATA)
    (hNz : n = 0 ∨ p ≠ 0) :
    sysSetReturnData p n s = .ok () { s with
      returnData := s.readBytes p n.toNat
      returnDataProgramId := s.callerProgramId } := by
  have h1 : ¬ n > MAX_RETURN_DATA := UInt64.not_lt.mpr hLen
  have h2 : (n != 0 && p == 0) = false := by
    rcases hNz with h | h
    · simp [h]
    · simp [h]
  unfold sysSetReturnData
  simp [h1, h2]

theorem exec_setReturnData {W : MonoState → Ptr → Nat → Prop} {m : MonoProgram} {ro : MonoRodata}
    {e : MonoEnv} {k : MonoKont}
    {t : MonoState} {v : MonoVar} {args : List MonoAtom} {body : MonoCode} {s : SvmState}
    {p n : UInt64} (hArgs : evalAtoms e args = some [.scalar p, .scalar n])
    (hAcc : BytesInAccountMem p n.toNat) (hLen : n ≤ MAX_RETURN_DATA) (hNz : n = 0 ∨ p ≠ 0)
    (next : SafePathW W m ro (.running body (e.bind v (.scalar 0)) k
      (machOf { s with
        returnData := s.readBytes p n.toNat
        returnDataProgramId := s.callerProgramId })) t) :
    SafePathW W m ro (.running (.letBind v (.externCall "sol_set_return_data" args) body) e k
      (machOf s)) t := by
  have hCall : solanaSyscallSem.call "sol_set_return_data" (p, n, 0, 0, 0) s.mem s.toMeta =
      some (0, s.mem, ({ s with
        returnData := s.readBytes p n.toNat
        returnDataProgramId := s.callerProgramId } : SvmState).toMeta) := by
    simp only [solanaSyscallSem, SvmState.ofMemMeta_toMeta, setReturnData_ok s hLen hNz]
  have hRhs : evalRhs m ro e (machOf s) (.externCall "sol_set_return_data" args) =
      .val (.scalar 0) (machOf { s with
        returnData := s.readBytes p n.toNat
        returnDataProgramId := s.callerProgramId }) := by
    simp only [evalRhs, hArgs, sysArgs, machOf, hCall]
  refine .cons ⟨?_, ?_, ?_⟩ (.letVal hRhs) next
  · intro _ _ _ _ _ _ _ _ _ hm _ _
    cases (MonoState.running.inj hm).1
  rotate_left
  · intro _ _ _ _ _ _ _ _ _ hm _
    simp at hm
  · intro _ args' _ env _ _ xs a hm hEval hSys _ _
    obtain ⟨hC, rfl, _, _⟩ := MonoState.running.inj hm
    cases hC
    cases hArgs.symm.trans hEval
    cases hSys
    exact hAcc

/-- Slices that lie in account memory have no null pointer. -/
theorem hasNullSlice_of_slicesAccount (s : SvmState) (p : UInt64) (n : Nat) (h : SlicesAccount s p n) :
    s.hasNullSlice p n = false := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hne : (s.readU64 p == 0) = false := by
      refine beq_false_of_ne fun e => ?_
      have hlo := h.2.2.1.1
      rw [e] at hlo
      exact absurd hlo (by decide)
    simp only [SvmState.hasNullSlice, hne, Bool.and_false, Bool.false_or, ih (p + 16) h.2.2.2]

/-- `sol_log_64_` adds a log line and touches nothing else. -/
theorem exec_log64 {W : MonoState → Ptr → Nat → Prop} {m : MonoProgram} {ro : MonoRodata} {e : MonoEnv}
    {k : MonoKont} {t : MonoState} {v : MonoVar} {args : List MonoAtom} {body : MonoCode} {s : SvmState}
    {a b c d f : UInt64}
    (hArgs : evalAtoms e args = some [.scalar a, .scalar b, .scalar c, .scalar d, .scalar f])
    (next : SafePathW W m ro (.running body (e.bind v (.scalar 0)) k
      (machOf { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {f}"] })) t) :
    SafePathW W m ro (.running (.letBind v (.externCall "sol_log_64_" args) body) e k (machOf s)) t := by
  have hRhs : evalRhs m ro e (machOf s) (.externCall "sol_log_64_" args) =
      .val (.scalar 0) (machOf { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {f}"] }) := by
    simp only [evalRhs, hArgs, sysArgs]
    rfl
  refine .cons (safe_not_load ?_) (.letVal hRhs) next
  rfl

/-- A `sha256` call with valid arguments succeeds. -/
theorem sha256_ok {p n out : UInt64} (s : SvmState)
    (hv : (out == 0 || (n != 0 && (p == 0 || p.toNat % 8 != 0)) || n > 20000) = false)
    (hn : s.hasNullSlice p n.toNat = false) :
    sysSha256 p n out s = .ok 0 (s.writeBytes out (Sha256.hash (s.readSliceVec p n.toNat))) := by
  unfold sysSha256
  simp only [hv, hn, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

theorem slicesAccount_mem (s : SvmState) (p : UInt64) (n : Nat) :
    SlicesAccount { mem := s.mem } p n = SlicesAccount s p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [SlicesAccount, ih]
    rfl

theorem exec_sha256 {W : MonoState → Ptr → Nat → Prop} {m : MonoProgram} {ro : MonoRodata} {e : MonoEnv} {k : MonoKont}
    {t : MonoState} {v : MonoVar} {args : List MonoAtom} {body : MonoCode} {s : SvmState}
    {p n out : UInt64} (hArgs : evalAtoms e args = some [.scalar p, .scalar n, .scalar out])
    (hSl : SlicesAccount s p n.toNat)
    (hv : (out == 0 || (n != 0 && (p == 0 || p.toNat % 8 != 0)) || n > 20000) = false)
    (next : s.hasNullSlice p n.toNat = false → SafePathW W m ro (.running body (e.bind v (.scalar 0)) k
      (machOf (s.writeBytes out (Sha256.hash (s.readSliceVec p n.toNat))))) t) :
    SafePathW W m ro (.running (.letBind v (.externCall "sol_sha256" args) body) e k (machOf s)) t := by
  have hNull := hasNullSlice_of_slicesAccount s p n.toNat hSl
  have hOk := sha256_ok s hv hNull
  replace next := next hNull
  generalize Sha256.hash (s.readSliceVec p n.toNat) = dg at next hOk
  have hMeta : (s.writeBytes out dg).toMeta = s.toMeta := writeBytes_meta _ _ _
  have hSp : (s.writeBytes out dg).stackSp = s.stackSp := congrArg SvmMeta.stackSp hMeta
  have hCall : solanaSyscallSem.call "sol_sha256" (p, n, out, 0, 0) s.mem s.toMeta =
      some (0, (s.writeBytes out dg).mem, s.toMeta) := by
    simp only [solanaSyscallSem, SvmState.ofMemMeta_toMeta, hOk, hMeta]
  have hRhs : evalRhs m ro e (machOf s) (.externCall "sol_sha256" args) =
      .val (.scalar 0) (machOf (s.writeBytes out dg)) := by
    simp only [evalRhs, hArgs, sysArgs, machOf, hCall, hMeta, hSp]
  refine .cons ⟨?_, ?_, ?_⟩ (.letVal hRhs) next
  · intro _ _ _ _ _ _ _ _ _ hm _ _
    cases (MonoState.running.inj hm).1
  · intro _ _ _ _ _ _ _ _ hm _ _ _ _
    simp at hm
  · intro _ args' _ env _ _ p' n' out' hm hEval
    obtain ⟨hC, rfl, _, rfl⟩ := MonoState.running.inj hm
    cases hC
    cases hArgs.symm.trans hEval
    change SlicesAccount { mem := s.mem } p n.toNat
    rw [slicesAccount_mem]
    exact hSl

end LeanSVM.Compiler.SourceSimExec

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SourceSimExec."
