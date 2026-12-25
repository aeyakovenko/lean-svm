/-
  LeanSVM.Compiler.FrontendDischarge (`lean-svm#173`):
  Closes every field of `NamedFrontendTcb` for the pure tier (no stack allocation, no syscall
  nodes) from one `SafeEntry` execution proof plus `NeverErr0`, so a generated certificate can
  state `ChainRefines` with no premise about the program.

  - `SafeEntry` (tactic `svm_safe_exec`) gives `sourceCorrespondence` and `boundaryAddrs`.
  - `NeverErr0` (tactic `svm_never_err0`) gives `errNonZero`.
  - `monoTrackable`, `srcBumpReady` and `extraSyscalls` are vacuous under decidable checks.
-/
import LeanSVM.Compiler.SourceSimExecTac

set_option autoImplicit false

namespace LeanSVM.Compiler.FrontendDischarge

open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerReachEndToEnd ExecutionContract
open LowerObservation LowerCertificate StrictElfDischargeCursor SourceSimKit SourceSimExec
open EntrypointSemantics

/-! ## 1. A source program that never fails with error code zero -/

/-- No run of `m` returns `.err 0`. Lowered code reports code `0` as `Err.customBase`, so
    `ChainRefines.errRefines` needs this. -/
def NeverErr0 {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (e : UInt64) (s' : SvmState), m s = .err e s' → e ≠ 0

theorem NeverErr0.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NeverErr0 m) (hf : ∀ a, NeverErr0 (f a)) : NeverErr0 (SolanaM.bind m f) := by
  intro s e s' h
  unfold SolanaM.bind at h
  cases hC : m s with
  | ok a s1 =>
    rw [hC] at h
    exact hf a s1 e s' h
  | err e1 s1 =>
    rw [hC] at h
    cases h
    exact hm s _ _ hC

theorem NeverErr0.bindM {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NeverErr0 m) (hf : ∀ a, NeverErr0 (f a)) : NeverErr0 (m >>= f) :=
  NeverErr0.bind hm hf

theorem NeverErr0.pure {α : Type} (a : α) : NeverErr0 (Pure.pure a : SolanaM α) :=
  fun _ _ _ h => nomatch h

theorem NeverErr0.fail {α : Type} {code : UInt64} (hc : code ≠ 0) :
    NeverErr0 (SolanaM.fail code : SolanaM α) := by
  intro s e s' h
  cases h
  exact hc

theorem NeverErr0.require {cond : Bool} {code : UInt64} (hc : code ≠ 0) :
    NeverErr0 (SolanaM.require cond code) := by
  cases cond
  · exact NeverErr0.fail hc
  · exact NeverErr0.pure ()

theorem NeverErr0.ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α}
    (hm : NeverErr0 m) (hn : NeverErr0 n) : NeverErr0 (if c then m else n) := by
  split
  · exact hm
  · exact hn

theorem NeverErr0.setReturnData (p n : UInt64) : NeverErr0 (LeanSVM.setReturnData p n) := by
  intro s e s' h
  change sysSetReturnData p n s = .err e s' at h
  unfold sysSetReturnData at h
  split at h
  · cases h
    decide
  · cases h

theorem NeverErr0.sha256 (p n out : UInt64) : NeverErr0 (LeanSVM.sha256 p n out) := by
  intro s e s' h
  change sysSha256 p n out s = .err e s' at h
  unfold sysSha256 at h
  split at h
  · cases h
    decide
  · cases h

theorem NeverErr0.stackAlloc (n : UInt64) : NeverErr0 (LeanSVM.stackAlloc n) :=
  fun _ _ _ h => nomatch h

theorem NeverErr0.getClock (p : UInt64) : NeverErr0 (LeanSVM.sysGetClock p) := by
  intro s e s' h
  unfold LeanSVM.sysGetClock at h
  split at h
  · cases h
  · split at h
    · cases h
      decide
    · cases h

/-- `svm_never_err0 [sourceDefs]`: structural proof of `NeverErr0` by unfolding the listed
    source definitions. Fails (leaves a goal) on a zero or symbolic error code. -/
syntax (name := svmNeverErr0) "svm_never_err0" " [" ident,* "]" : tactic

macro_rules
  | `(tactic| svm_never_err0 [ $defs,* ]) => do
    let unfolds ← defs.getElems.mapM fun d => `(tactic| unfold $d:ident)
    let alts ← unfolds.foldrM (init := ← `(tactic| split)) fun t acc => `(tactic| first | $t:tactic | $acc:tactic)
    `(tactic| repeat' (first
        | exact NeverErr0.pure _
        | exact NeverErr0.fail (by decide)
        | exact NeverErr0.require (by decide)
        | exact NeverErr0.setReturnData _ _
        | exact NeverErr0.sha256 _ _ _
        | exact NeverErr0.stackAlloc _
        | exact NeverErr0.getClock _
        | refine NeverErr0.bindM ?_ (fun _ => ?_)
        | refine NeverErr0.ite ?_ ?_
        | (intro _ _ _ h
           cases h
           done)
        | (intro _ _ _ h
           cases h
           decide)
        | $alts:tactic))

/-! ## 2. The whole front-end record -/

theorem namedFrontendTcb_of_safeEntry {c : FullCursorReplayCertificate} {f : Entrypoint}
    {param : MonoVar} {body : MonoCode}
    (hSafe : SafeEntry c.lowerReplay.monoProg c.lowerReplay.rodata param body (fun _ => True) f)
    (hEntry : findDecl c.lowerReplay.monoProg c.lowerReplay.monoProg.entry =
      some ⟨c.lowerReplay.monoProg.entry, [param], body⟩)
    (hNoExt : checkNoExternNodes c.lowerReplay.ctx = true)
    (hFast : (checkNoAllocOrClockWith c.lowerReplay.regFacts.cert c.lowerReplay.ctx &&
      c.cursorBundle.loads.allowedStackLoadNodes.isEmpty &&
      c.cursorBundle.loads.allowedStackShaNodes.isEmpty) = true)
    (hNoAlloc : monoProgHasNoStackAlloc c.lowerReplay.monoProg = true)
    (hNoExtra : c.cursorBundle.loads.extraSyscallSyms = [])
    (hErr : NeverErr0 (f ACC_MEM_LO)) :
    NamedFrontendTcb c f :=
  have hFront := SafeEntry.frontendObligations (c := c) hSafe hEntry hNoExt (fun _ _ _ _ => trivial)
  { sourceCorrespondence := hFront.1.orRefuses
    boundaryAddrs := fun _ => hFront.2
    monoTrackable := fun h => absurd (hFast.symm.trans h) (by decide)
    srcBumpReady := fun h => absurd (hNoAlloc.symm.trans h) (by decide)
    extraSyscalls := fun _ h => absurd hNoExtra h
    errNonZero := fun _ s errCode post _ _ h => hErr s errCode post h }

end LeanSVM.Compiler.FrontendDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.FrontendDischarge."
