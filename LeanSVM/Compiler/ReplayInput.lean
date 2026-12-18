/- Replay one input in the existing Mono semantics and transport its result to optimized IR. -/
import LeanSVM.Compiler.ReplayLayout
import LeanSVM.Compiler.CertifiedIR

set_option autoImplicit false
namespace LeanSVM.Compiler.ReplayInput
open LeanSVM LowerObservation LowerSource LowerSemantics LowerCertificate LowerReachEndToEnd
open LowerReachSafety LowerScratchObs ProgramRefinement ExecutionContract ReplayLayout

/-- Produce a legal step or stop. Traps are never accepted as completed evaluations. -/
private def advance (m : MonoProgram) (ro : MonoRodata) (s : MonoState) :
    Option {t // MonoStep m ro s t} :=
  match s with
  | .running (.letBind _ rhs _) env _ mc =>
    match h : evalRhs m ro env mc rhs with
    | .val .. => some ⟨_, .letVal h⟩
    | .call .. => some ⟨_, .letCall h⟩
    | .trap => none
  | .running (.jp ..) _ _ _ => some ⟨_, .jpDef⟩
  | .running (.jmp j args) env _ _ =>
    match h : jmpTarget env j args with
    | some (_, _) => some ⟨_, .jmp h⟩
    | none => none
  | .running (.cases v alts other) env _ _ =>
    match h : casesTarget env v alts other with
    | some (_, _) => some ⟨_, .casesTake h⟩
    | none => none
  | .running (.ret v) env [] _ =>
    match h : (env.vars v).bind entryCode with
    | some _ => some ⟨_, .retTop h⟩
    | none => none
  | .running (.ret v) env (.call .. :: _) _ =>
    match h : env.vars v with
    | some _ => some ⟨_, .retFrame h⟩
    | none => none
  | _ => none

/-- Check raw reads and writes against the supplied byte extent, with no address wraparound.
    The serialized image carries no external host services. -/
private def inBounds (size : Nat) : MonoState → Bool
  | .running (.letBind _ (.app fn args) _) env _ _ =>
    match (loadOps.lookup fn).orElse (fun _ => storeOps.lookup fn) with
    | none => true
    | some w => match args.head?.bind (evalAtom env) with
      | some (.scalar p) => decide (ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + memSizeNat w ≤ 2 ^ 64 ∧
          p.toNat + memSizeNat w ≤ ACC_MEM_LO.toNat + size)
      | _ => false
  | .running (.letBind _ (.externCall ..) _) .. => false
  | _ => true

private theorem inBounds_sound {size s} (h : inBounds size s = true)
    (b : BoundaryLoadCert) (ctx : LowerCtx) (x : Input) : BoundaryAddrsInAccountMem b ctx x s := by
  constructor
  · intro n _ dst fn args body env k mc w addr hs hc hw ha
    simp only [hs, hc, inBounds, hw, Option.orElse, ha, decide_eq_true_eq] at h
    exact Or.inl ⟨h.1, h.2.1⟩
  · intro n _ dst args body env k mc p cnt out hs hc
    simp [hs, hc, inBounds] at h

/-- A successful result requires an actual halt. The bound counts executed Mono transitions. -/
def run (m : MonoProgram) (ro : MonoRodata) (size : Nat) : Nat → MonoState → Option Output
  | _, .halted y => some y
  | 0, _ => none
  | fuel + 1, s =>
    if inBounds size s then (advance m ro s).bind fun next => run m ro size fuel next.val
    else none

private theorem run_sound {m ro size fuel s y} (h : run m ro size fuel s = some y) :
    MonoStepStar m ro s (.halted y) ∧ ∀ t, MonoStepStar m ro s t → inBounds size t = true := by
  have done : MonoStepStar m ro (.halted y) (.halted y) ∧
      ∀ t, MonoStepStar m ro (.halted y) t → inBounds size t = true := by
    refine ⟨.refl _, ?_⟩
    intro t steps
    cases steps with
    | refl => rfl
    | step hs _ => cases hs
  induction fuel generalizing s with
  | zero =>
    cases s
    all_goals simp [run] at h
    exact h ▸ done
  | succ fuel ih =>
    cases s with
    | halted out => exact (show out = y by simpa [run] using h) ▸ done
    | trapped => simp [run, inBounds, advance] at h
    | running code env k mc =>
      simp only [run] at h
      split at h
      case isFalse => cases h
      rename_i safe
      obtain ⟨next, _, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨halt, all⟩ := ih tail
      refine ⟨.step next.property halt, ?_⟩
      intro t ht
      cases ht with
      | refl => exact safe
      | step hs rest => exact all t ((monoStep_deterministic hs next.property) ▸ rest)

/-- Load a serialized input image at the account base, with an empty host and the standard
    sBPF stack. The image is used verbatim. No serialization validity is assumed. -/
def ofBytes (image : ByteArray) (rodata : ByteArray := .empty) : Input :=
  let base := CertifiedAdmissibility.elfRodataBase rodata
  Input.ofSvmState ACC_MEM_LO {
    mem := fun a =>
      if ACC_MEM_LO ≤ a then image[a.toNat - ACC_MEM_LO.toNat]?.getD 0
      else if base ≤ a then rodata[a.toNat - base.toNat]?.getD 0
      else 0
    stackSp := sbpfInitStackSp } (rodataBase := base)

/-- Executable input check. Stack geometry is fixed to the sBPF entry frame. -/
def replay (ctx : LowerCtx) (layout : RuntimeFrameSafety.FrameLayoutCert) (size fuel : Nat)
    (x : Input) : Option Output :=
  if x.initStackSp == sbpfInitStackSp && checkCursorLowering ctx layout then
    run ctx.source ctx.rodata size fuel (MonoState.init ctx.source x)
  else none

/-- No postulated load bounds or source termination. For any successful replay, the optimized
    program halts with the same return code, account bytes and observable host metadata. -/
theorem replay_sound {ctx layout size fuel x y opt cert}
    (h : replay ctx layout size fuel x = some y)
    (ho : OptimizeProofs.validateOptProgram ctx.target opt cert = true) :
    MonoHalts ctx.source ctx.rodata x y ∧ ∃ z, IRHalts opt x z ∧
      y.retCode = z.retCode ∧ observeHost y.finalHost = observeHost z.finalHost ∧
      ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → y.finalMem a = z.finalMem a := by
  unfold replay at h
  split at h
  case isFalse => cases h
  rename_i checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨sp, valid⟩ := checked
  have ok := ((Bool.and_eq_true _ _).mp valid).1
  obtain ⟨halt, safe⟩ := run_sound h
  have acc := fun t ht => inBounds_sound (safe t ht) (inferCursor ctx layout).loads ctx x
  have priv := (checkCursor_sound ok sp acc).privSub
  obtain ⟨z, raw, heq⟩ := checkCursorLowering_sound valid sp acc y halt
  exact ⟨halt, z, (CertifiedIR.IRHalts.opt_of_raw ho raw).1, heq.1, heq.2.1,
    fun a ha => heq.2.2 a fun hp => Nat.not_lt.mpr ha (priv a hp).2⟩

end LeanSVM.Compiler.ReplayInput
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReplayInput.")
