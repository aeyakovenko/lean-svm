/-
  LeanSVM.Compiler.SourceSimExecClock (`lean-svm#173`): `svm_safe_exec` rules for programs that
  allocate an entry-frame buffer, fill it with `sol_get_clock_sysvar` and load from it.
-/
import LeanSVM.Compiler.SourceSimExec
import LeanSVM.Compiler.LowerStackAlloc
import LeanSVM.Compiler.LowerValue

set_option autoImplicit false

namespace LeanSVM.Compiler.SourceSimExec

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerSource LowerSemantics
open EntrypointSemantics LowerCertificate LowerReachEndToEnd ExecutionContract ProgramRefinement
open StrictElfDischargeCursor SourceSimKit LowerStackAlloc

local instance : DecidableEq MonoCode := fun a b =>
  decidable_of_iff _ (LowerValue.code_beq a b)

/-- Loads of the live stack frame: `[sp, sbpfInitStackSp)` of the running state, at source code
    whose certificate nodes are all listed in `allowedStackLoadNodes`. -/
def stackWindow (ctx : LowerCtx) (bcert : BoundaryLoadCert) (ms : MonoState) (addr : Ptr)
    (n : Nat) : Prop :=
  ∃ code env k mc, ms = .running code env k mc ∧ mc.host.stackSp.toNat ≤ addr.toNat ∧
    addr.toNat + n ≤ sbpfInitStackSp.toNat ∧
    (ctx.cert.nodes.toList.all fun nd =>
      !decide (nd.srcCode = code) || bcert.allowedStackLoadNodes.contains nd.id) = true

/-- `s` with another stack pointer. A named function, so that symbolic states stay small. -/
def setSp (s : SvmState) (sp : UInt64) : SvmState := { s with stackSp := sp }

theorem setSp_stackSp (s : SvmState) (sp : UInt64) : (setSp s sp).stackSp = sp := rfl

theorem setSp_self {s : SvmState} {sp : UInt64} (h : s.stackSp = sp) : setSp s sp = s := by
  subst h
  rfl

theorem rawStackAlloc_eq (n : UInt64) (s : SvmState) :
    rawStackAlloc n s =
      .ok (s.stackSp - sourceAlign8 n) (setSp s (s.stackSp - sourceAlign8 n)) := rfl

/-- The buffer contents `sol_get_clock_sysvar` writes. -/
def clockWrite (p : UInt64) (s : SvmState) : SvmState :=
  ((((s.writeU64 p s.slot).writeU64 (p + 8) s.epochStartTimestamp).writeU64
    (p + 16) s.epoch).writeU64 (p + 24) s.leaderScheduleEpoch).writeU64 (p + 32) s.unixTimestamp

theorem clockWrite_stackSp (p : UInt64) (s : SvmState) : (clockWrite p s).stackSp = s.stackSp := rfl

theorem write_stackSp (w : Width) (s : SvmState) (p v : UInt64) : (w.write s p v).stackSp = s.stackSp := by
  cases w
  all_goals rfl

theorem sysGetClock_ok (p : UInt64) (s : SvmState) (h0 : (p == 0) = false)
    (h1 : (decide (p.toNat ≥ ACC_MEM_LO.toNat) || (p.toNat % 8 != 0)) = false) :
    sysGetClock p s = .ok 0 (clockWrite p s) := by
  unfold sysGetClock clockWrite
  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]

variable {W : MonoState → Ptr → Nat → Prop} {m : MonoProgram} {ro : MonoRodata} {e : MonoEnv}
  {k : MonoKont} {mc : MonoMach} {t : MonoState}

theorem exec_stackLoad {ctx : LowerCtx} {bcert : BoundaryLoadCert} (w : Width) {v : MonoVar}
    {args : List MonoAtom} {body : MonoCode} {p : UInt64} {s : SvmState}
    (hNo : findDecl m w.loadFn = none) (hArgs : evalAtoms e args = some [.scalar p, .erased])
    (hLo : s.stackSp.toNat ≤ p.toNat)
    (hHi : p.toNat + memSizeNat w.size ≤ sbpfInitStackSp.toNat)
    (hNodes : (ctx.cert.nodes.toList.all fun nd =>
      !decide (nd.srcCode = .letBind v (.app w.loadFn args) body) ||
        bcert.allowedStackLoadNodes.contains nd.id) = true)
    (next : SafePathW (stackWindow ctx bcert) m ro
      (.running body (e.bind v (okVal (.scalar (w.read s p)))) k (machOf s)) t) :
    SafePathW (stackWindow ctx bcert) m ro
      (.running (.letBind v (.app w.loadFn args) body) e k (machOf s)) t :=
  .cons (safe_appLoad w hArgs (.inr ⟨_, _, _, _, rfl, hLo, hHi, hNodes⟩))
    (.letVal (evalRhs_appLoad w hNo hArgs)) next

theorem exec_stackAlloc {v : MonoVar} {args : List MonoAtom} {body : MonoCode} {n : UInt64}
    {s : SvmState} (hNo : findDecl m `LeanSVM.rawStackAlloc = none)
    (hArgs : evalAtoms e args = some [.scalar n, .erased])
    (next : SafePathW W m ro
      (.running body (e.bind v (okVal (.scalar (s.stackSp - sourceAlign8 n)))) k
        (machOf (setSp s (s.stackSp - sourceAlign8 n)))) t) :
    SafePathW W m ro (.running (.letBind v (.app `LeanSVM.rawStackAlloc args) body) e k (machOf s))
      t := by
  have hRhs : evalRhs m ro e (machOf s) (.app `LeanSVM.rawStackAlloc args) =
      .val (okVal (.scalar (s.stackSp - sourceAlign8 n)))
        (machOf (setSp s (s.stackSp - sourceAlign8 n))) := by
    simp only [evalRhs, hArgs, hNo]
    rfl
  exact .cons (safe_not_load rfl) (.letVal hRhs) next

theorem exec_getClock {v : MonoVar} {args : List MonoAtom} {body : MonoCode} {p : UInt64}
    {s : SvmState} (hArgs : evalAtoms e args = some [.scalar p])
    (h0 : (p == 0) = false)
    (h1 : (decide (p.toNat ≥ ACC_MEM_LO.toNat) || (p.toNat % 8 != 0)) = false)
    (next : SafePathW W m ro (.running body (e.bind v (.scalar 0)) k (machOf (clockWrite p s))) t) :
    SafePathW W m ro (.running (.letBind v (.externCall "sol_get_clock_sysvar" args) body) e k
      (machOf s)) t := by
  have hCall : solanaSyscallSem.call "sol_get_clock_sysvar" (p, 0, 0, 0, 0) s.mem s.toMeta =
      some (0, (clockWrite p s).mem, (clockWrite p s).toMeta) := by
    simp only [solanaSyscallSem, SvmState.ofMemMeta_toMeta, sysGetClock_ok p s h0 h1]
  have hRhs : evalRhs m ro e (machOf s) (.externCall "sol_get_clock_sysvar" args) =
      .val (.scalar 0) (machOf (clockWrite p s)) := by
    simp only [evalRhs, hArgs, sysArgs, machOf, hCall]
  exact .cons (safe_not_load rfl) (.letVal hRhs) next

end LeanSVM.Compiler.SourceSimExec

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SourceSimExec."
