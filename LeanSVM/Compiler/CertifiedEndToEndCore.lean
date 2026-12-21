import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.LowerScratchObs
import LeanSVM.Compiler.LowerTraceToExpr

namespace LeanSVM.Compiler.CertifiedEndToEnd

open LeanSVM
open LowerObservation ProgramRefinement ProgramMachine EntrypointSemantics
open ProgramEndToEnd CertifiedElf CertifiedEmission

/-- Strict compilation enforces both the machine validator and the exact image checker. -/
theorem strict_checks (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions) (r : CertifiedCompileResult)
    (h : compileEntrypointCertifiedStrict env entry opts = .ok r) :
    validateMachineProgram r.optProg r.entryCert r.helperCerts = true ∧
      checkCertifiedImage r = true := by
  unfold compileEntrypointCertifiedStrict compileEntrypointCertifiedWith certifyModeStages at h
  simp only [CertificationMode.checkStaticSpills] at h
  cases hc : compileEntrypointCertifiedCore env entry true with
  | error msg => simp [hc, bind, Except.bind] at h
  | ok c =>
    simp only [hc, bind, Except.bind] at h
    cases hev : LowerTrace.emit env entry (c.withOptions opts).rawProg with
    | error msg => simp [hev, Except.mapError] at h
    | ok ev =>
      simp only [hev, Except.mapError] at h
      split at h
      · cases h
      · rename_i hm
        split at h
        · cases h
        · rename_i hg
          cases h
          exact ⟨by simpa using hm, by simpa [CertifiedElf.checkCertifiedImage] using hg⟩

/-- ABI execution conditions are source reachability and memory geometry obligations.
Legacy certificates need no scratch obligations. The containment preserves the public observation policy. -/
def LowerEvidence.RefinementConditions (t : LowerEvidence) (raw : Program) (x : Input) : Prop :=
  LowerEndToEnd.validateLowerProgram t.monoProg t.rodata raw t.lowerCert = true ∨
    (t.cursorScratch = false ∧
      ∃ priv : Input → Ptr → Prop,
        LowerABIEndToEnd.ReachableScratchAt priv ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩ x ∧
        (∀ state, LowerSemantics.MonoStepStar t.monoProg t.rodata
          (LowerSemantics.MonoState.init t.monoProg x) state →
          LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } state) ∧
        (∀ addr, priv x addr → x.privateRegion addr))

/-- Every strict-certified ELF refines its extracted source, under source correspondence
    and the explicit runtime representation and machine admissibility obligations. -/
theorem compileEntrypointCertified_refines
    (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions) (r : CertifiedCompileResult)
    {t : LowerEvidence} {f : Entrypoint}
    (hc : compileEntrypointCertifiedStrict env entry opts = .ok r)
    (ht : r.lowerEvidence? = some t)
    (hs : SourceCorrespondence f t.monoProg t.rodata)
    {x : Input} {s : SvmState} {code : UInt64} {s' : SvmState}
    (hlower : LowerEvidence.RefinementConditions t r.rawProg x)
    {spillPriv : Ptr → Prop}
    (ha : MachineAdmissible r.optProg r.entryCert r.helperCerts { x with privateRegion := spillPriv })
    (hspill : ∀ addr, spillPriv addr → x.privateRegion addr)
    (hi : InputRep x s)
    (hr : SolanaM.runEntry (f x.ptr) s = (code, s')) :
    CertifiedImage r.elfBytes r.insns r.optProg.rodata ∧
      ∃ z, MachineHalts r.insns r.optProg.rodata x z ∧ OutputRep x z code s' := by
  obtain ⟨ev, hev, _, _, hv, _, _⟩ :=
    Proofs.compileEntrypointCertified_certifies_lower env entry opts r hc
  have hevt : ev = t := Option.some.inj (hev.symm.trans ht)
  subst ev
  have ho := (Proofs.compileEntrypointCertifiedWith_certifies_all .strict env entry opts r hc).2.1
  obtain ⟨hm, hg⟩ := strict_checks env entry opts r hc
  obtain ⟨c, hcore, _, hp, _, hec, hhs, hi', _, _, _, _, _, _⟩ :=
    Proofs.compileEntrypointCertifiedWith_facts .strict env entry opts r hc
  have he : r.insns = certifiedInsns r.optProg r.entryCert r.helperCerts := by
    rw [hi', hp, hec, hhs]
    exact (Proofs.compileEntrypointCertifiedCore_facts env entry c hcore).2.2.2.2.2.2.2
  have hlow : ∃ priv : Input → Ptr → Prop,
      LowerScratchObs.LowerRefinesOutsideAt priv t.monoProg t.rodata r.rawProg x ∧
      (∀ addr, priv x addr → x.privateRegion addr) := by
    rcases hlower with hlegacy | ⟨hpol, priv, hscratch, haccess, hprivate⟩
    · exact ⟨LowerScratchObs.EmptyPrivate,
        LowerScratchObs.lowerRefines_weaken
          (LowerEndToEnd.validateLowerProgram_sound _ _ _ _ hlegacy) _ x, fun _ h => False.elim h⟩
    · have hv' : LowerABIEndToEnd.validateLowerProgramABI
          t.monoProg t.rodata r.rawProg t.lowerCert = true := by
        simpa [hpol] using hv
      exact ⟨priv, LowerABIEndToEnd.validateLowerProgramABI_sound_at _ _ _ _ priv x hv' hscratch haccess,
        hprivate⟩
  obtain ⟨priv, hl, hprivate⟩ := hlow
  obtain ⟨y, hy, hrep⟩ := hs x s hi code s' hr
  have hsep : ∀ addr, (¬ x.privateRegion addr) →
      ¬ LowerScratchObs.CombinedPrivate priv (fun _ => spillPriv) x addr := by
    intro addr hv hp
    exact hp.elim (fun h => hv (hprivate addr h)) (fun h => hv (hspill addr h))
  obtain ⟨z, hz, hobs, _, _⟩ := LowerScratchObs.compose_validated_lower_and_machine_obs
    (visible := fun _ addr => ¬ x.privateRegion addr) hsep hl ho hm ha hy
  refine ⟨checkCertifiedImage_sound r hg, z, ?_, ?_⟩
  · rwa [he]
  · apply hrep.transport
    exact ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩

/-- Cursor-aware evidence has a checked program and an operational allocation-frontier obligation. -/
def LowerEvidence.CursorRefinementConditions (t : LowerEvidence) (raw : Program) (x : Input) : Prop :=
  LowerABIEndToEnd.validateLowerProgramABI t.monoProg t.rodata raw t.lowerCert .allocationCursor = true ∧
    LowerABIEndToEnd.Cursor.ReachableFrontierAt ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩ x

/-- Compose checked allocation-aware lowering, optimization and machine certificates.
The IR observes its allocation buffers, while machine spills alone are private to machine execution. -/
theorem validated_stackAlloc_refines_machine
    {t : LowerEvidence} {raw opt : Program} {oc : OptimizeProofs.OptProgramCert}
    {ec : FuncCert} {hs : List FuncCert} {x : Input} {source : Output}
    {spillPriv : Input → Ptr → Prop}
    (hlower : LowerEvidence.CursorRefinementConditions t raw x)
    (hopt : OptimizeProofs.validateOptProgram raw opt oc = true)
    (hmac : validateMachineProgram opt ec hs = true)
    (hadm : MachineAdmissible opt ec hs { x with privateRegion := spillPriv x })
    (hsource : LowerSemantics.MonoHalts t.monoProg t.rodata x source) :
    ∃ machine, MachineHalts (certifiedInsns opt ec hs) opt.rodata x machine ∧
      LowerScratchObs.CursorObsEqOutside
        (LowerScratchObs.CombinedPrivate LowerScratchObs.EmptyPrivate spillPriv) x source machine := by
  have hl := LowerABIEndToEnd.validateLowerProgramABI_stackAlloc_sound_at
    t.monoProg t.rodata raw t.lowerCert x hlower.1 hlower.2
  exact LowerScratchObs.compose_validated_lower_and_machine_cursor_obs hl hopt hmac hadm hsource

/-! Data reification runs the production compiler. Only checker acceptance enters proofs. -/
private instance : Lean.ToExpr ByteArray where
  toTypeExpr := .const ``ByteArray []
  toExpr bytes := Lean.mkApp (.const ``ByteArray.mk []) (Lean.toExpr bytes.data)

deriving instance Lean.ToExpr for SBPF.Reg
deriving instance Lean.ToExpr for SBPF.AluOp
deriving instance Lean.ToExpr for SBPF.JmpCond
deriving instance Lean.ToExpr for SBPF.Insn
deriving instance Lean.ToExpr for Loc
deriving instance Lean.ToExpr for VRange
deriving instance Lean.ToExpr for OptimizeProofs.SymFact
deriving instance Lean.ToExpr for OptPassKind
deriving instance Lean.ToExpr for OptStep
deriving instance Lean.ToExpr for OptimizeProofs.OptStepCert
deriving instance Lean.ToExpr for OptimizeProofs.OptProgramCert

def reifyLocs (ls : List (VReg × Loc)) : Std.HashMap VReg Loc :=
  ls.foldl (fun m (v, l) => m.insert v l) {}

private instance : Lean.ToExpr AllocResult where
  toTypeExpr := .const ``AllocResult []
  toExpr a := Lean.mkAppN (.const ``AllocResult.mk []) #[
    Lean.mkApp (.const ``reifyLocs []) (Lean.toExpr a.locs.toList),
    Lean.toExpr a.orderedBlocks, Lean.toExpr a.totalStackBytes,
    Lean.toExpr a.spillCount, Lean.toExpr a.usesScratch]

deriving instance Lean.ToExpr for FuncCert
deriving instance Lean.ToExpr for CompileResult
deriving instance Lean.ToExpr for CertifiedCompileResult

/-- A unary scalar entrypoint whose return code is success. -/
def constantSuccess (_ : UInt64) : UInt64 := 0

open Lean Elab Term in
elab "strict_fixture" n:ident : term => do
  let env ← getEnv
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let r ← match compileEntrypointCertifiedStrict env name {} with
    | .error msg => throwError "strict fixture: {msg}"
    | .ok r => pure r
  return toExpr r

/-- Actual output of the unary constant-success entrypoint. -/
def constantResult : CertifiedCompileResult := strict_fixture constantSuccess

/-- Cursor-scratch lowering obligations combining `validateLowerProgramABICursorScratch` with
    ABI scratch ownership, node-boundary load separation, exact-frontier readiness, and
    displaced 40-byte clock-buffer readiness under privacy policy `priv`. -/
def LowerEvidence.CursorScratchRefinementConditions (t : LowerEvidence) (raw : Program)
    (priv : Input → Ptr → Prop) (x : Input) : Prop :=
  LowerABIEndToEnd.validateLowerProgramABICursorScratch t.monoProg t.rodata raw t.lowerCert = true ∧
    LowerABIEndToEnd.ReachableScratchAt priv ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩ x ∧
    (∀ s, LowerSemantics.MonoStepStar t.monoProg t.rodata
      (LowerSemantics.MonoState.init t.monoProg x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩
        { x with privateRegion := priv x } s) ∧
    LowerABIEndToEnd.Cursor.ReachableFrontierAt ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩ x ∧
    LowerABIEndToEnd.ReachableDisplacedClockAt priv ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩ x

/-- Strictly additive end-to-end refinement composing `validateLowerProgramABICursorScratch_sound_at`
    with `LowerScratchObs.compose_validated_lower_and_machine_cursor_obs`. Every account/input byte
    at or above `ACC_MEM_LO` remains 100% exact between source and machine execution. -/
theorem validated_cursorScratch_refines_machine_obs
    {t : LowerEvidence} {raw opt : Program} {oc : OptimizeProofs.OptProgramCert}
    {ec : FuncCert} {hs : List FuncCert} {x : Input} {source : Output}
    {lowerPriv spillPriv : Input → Ptr → Prop}
    (hlower : LowerEvidence.CursorScratchRefinementConditions t raw lowerPriv x)
    (hopt : OptimizeProofs.validateOptProgram raw opt oc = true)
    (hmac : validateMachineProgram opt ec hs = true)
    (hadm : MachineAdmissible opt ec hs { x with privateRegion := spillPriv x })
    (haccLower : ∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → ¬ lowerPriv x addr)
    (haccSpill : ∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → ¬ spillPriv x addr)
    (hsource : LowerSemantics.MonoHalts t.monoProg t.rodata x source) :
    ∃ machine, MachineHalts (certifiedInsns opt ec hs) opt.rodata x machine ∧
      LowerScratchObs.CursorObsEqOutside
        (LowerScratchObs.CombinedPrivate lowerPriv spillPriv) x source machine ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat →
        source.finalMem addr = machine.finalMem addr) := by
  have hl := LowerABIEndToEnd.validateLowerProgramABICursorScratch_sound_at
    t.monoProg t.rodata raw t.lowerCert lowerPriv x
    hlower.1 hlower.2.1 hlower.2.2.1 hlower.2.2.2.1 hlower.2.2.2.2
  obtain ⟨machine, hm, hobs⟩ :=
    LowerScratchObs.compose_validated_lower_and_machine_cursor_obs hl hopt hmac hadm hsource
  refine ⟨machine, hm, hobs, fun addr hacc => ?_⟩
  exact hobs.2.2 addr (fun hp => hp.elim (haccLower addr hacc) (haccSpill addr hacc))

/-- End-to-end refinement for a strict compile result certified under the cursor-scratch policy
    (`t.cursorScratch = true`): every accepted ELF is certified and refines source execution under
    `CursorScratchRefinementConditions`, keeping account/input memory (`≥ ACC_MEM_LO`) 100% exact. -/
theorem compileEntrypointCertified_cursorScratch_refines_obs
    (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions) (r : CertifiedCompileResult)
    {t : LowerEvidence} {x : Input} {source : Output}
    {lowerPriv spillPriv : Input → Ptr → Prop}
    (hc : compileEntrypointCertifiedStrict env entry opts = .ok r)
    (ht : r.lowerEvidence? = some t)
    (hcs : t.cursorScratch = true)
    (hscratch : LowerABIEndToEnd.ReachableScratchAt lowerPriv ⟨t.monoProg, t.rodata, r.rawProg, t.lowerCert⟩ x)
    (haccess : ∀ s, LowerSemantics.MonoStepStar t.monoProg t.rodata
      (LowerSemantics.MonoState.init t.monoProg x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate ⟨t.monoProg, t.rodata, r.rawProg, t.lowerCert⟩
        { x with privateRegion := lowerPriv x } s)
    (hfrontier : LowerABIEndToEnd.Cursor.ReachableFrontierAt ⟨t.monoProg, t.rodata, r.rawProg, t.lowerCert⟩ x)
    (hclock : LowerABIEndToEnd.ReachableDisplacedClockAt lowerPriv
      ⟨t.monoProg, t.rodata, r.rawProg, t.lowerCert⟩ x)
    (hadm : MachineAdmissible r.optProg r.entryCert r.helperCerts { x with privateRegion := spillPriv x })
    (haccLower : ∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → ¬ lowerPriv x addr)
    (haccSpill : ∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → ¬ spillPriv x addr)
    (hsource : LowerSemantics.MonoHalts t.monoProg t.rodata x source) :
    CertifiedImage r.elfBytes r.insns r.optProg.rodata ∧
      ∃ machine, MachineHalts r.insns r.optProg.rodata x machine ∧
        LowerScratchObs.CursorObsEqOutside
          (LowerScratchObs.CombinedPrivate lowerPriv spillPriv) x source machine ∧
        (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat →
          source.finalMem addr = machine.finalMem addr) := by
  obtain ⟨ev, hev, _, _, hv, _, _⟩ :=
    Proofs.compileEntrypointCertified_certifies_lower env entry opts r hc
  have hevt : ev = t := Option.some.inj (hev.symm.trans ht)
  subst ev
  have hv' : LowerABIEndToEnd.validateLowerProgramABICursorScratch
      t.monoProg t.rodata r.rawProg t.lowerCert = true := by
    simpa [hcs] using hv
  have hopt := (Proofs.compileEntrypointCertifiedWith_certifies_all .strict env entry opts r hc).2.1
  obtain ⟨hmac, hg⟩ := strict_checks env entry opts r hc
  obtain ⟨c, hcore, _, hp, _, hec, hhs, hi', _, _, _, _, _, _⟩ :=
    Proofs.compileEntrypointCertifiedWith_facts .strict env entry opts r hc
  have he : r.insns = certifiedInsns r.optProg r.entryCert r.helperCerts := by
    rw [hi', hp, hec, hhs]
    exact (Proofs.compileEntrypointCertifiedCore_facts env entry c hcore).2.2.2.2.2.2.2
  obtain ⟨machine, hm, hobs, hacc⟩ := validated_cursorScratch_refines_machine_obs
    ⟨hv', hscratch, haccess, hfrontier, hclock⟩ hopt hmac hadm haccLower haccSpill hsource
  refine ⟨checkCertifiedImage_sound r hg, machine, ?_, hobs, hacc⟩
  rwa [he]

end LeanSVM.Compiler.CertifiedEndToEnd
