/-
  LeanSVM.Compiler.SourceSimulation (Milestone M14a, `#169`):
  Compositional simulation judgments (`SourceSim`, `StepSim`) relating executable `SolanaM α`
  computations to `LowerSource.MonoCode` under `LowerSemantics`, the bridge theorem
  `SourceSim.to_sourceCorrespondenceOn` into `ExecutionContract.SourceCorrespondenceOn`, and
  the core monadic rules `sim_pure`, `sim_fail`, and `sim_bind`.
  Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Compiler.ExecutionContract
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.SourceSimulation

open LeanSVM
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ExecutionContract

/-! ## 1. State, Value, and Step Relations -/

/-- Exact machine-state correspondence between `MonoMach` and `SvmState`. -/
def MachRel (mc : MonoMach) (s : SvmState) : Prop :=
  mc.mem = s.mem ∧ mc.sp = s.stackSp ∧ mc.host = s.toMeta

/-- Extract `MachRel` for the initial machine state from `EntrypointSemantics.InputRep`. -/
theorem MachRel.of_inputRep {x : Input} {s : SvmState} (h : InputRep x s) :
    MachRel ⟨x.initMem, x.hostState, x.initStackSp⟩ s :=
  ⟨h.1, h.2.1, h.2.2⟩

/-- Reconstructing `SvmState` from a related `MonoMach` recovers `s` identically. -/
theorem MachRel.ofMemMeta_eq {mc : MonoMach} {s : SvmState} (h : MachRel mc s) :
    SvmState.ofMemMeta mc.mem mc.host = s := by
  rw [h.1, h.2.2]
  exact SvmState.ofMemMeta_toMeta s

/-- `SvmStep.err code st` encoded as a `MonoVal`. -/
def errVal (code : UInt64) : MonoVal := .ctor 1 [.scalar code, .erased]

/-- Extract the post-state of a `SvmStep α`. -/
abbrev stepState {α : Type} : SvmStep α → SvmState := SvmStep.state

/-- Representation of a `SvmStep α` outcome as a `MonoVal`, parameterized by a value relation `R`. -/
def StepValRep {α : Type} (R : α → MonoVal → Prop) : SvmStep α → MonoVal → Prop
  | .ok a _, mv => ∃ v, mv = okVal v ∧ R a v
  | .err e _, mv => mv = errVal e

/-- Canonical value representation for `Unit` (erased in LCNF). -/
def valRepUnit : Unit → MonoVal → Prop := fun _ mv => mv = .erased

/-- Canonical value representation for `UInt8` (zero-extended 64-bit scalar). -/
def valRepU8 : UInt8 → MonoVal → Prop := fun v mv => mv = .scalar v.toUInt64

/-- Canonical value representation for `UInt16` (zero-extended 64-bit scalar). -/
def valRepU16 : UInt16 → MonoVal → Prop := fun v mv => mv = .scalar v.toUInt64

/-- Canonical value representation for `UInt32` (zero-extended 64-bit scalar). -/
def valRepU32 : UInt32 → MonoVal → Prop := fun v mv => mv = .scalar v.toUInt64

/-- Canonical value representation for `UInt64`. -/
def valRepU64 : UInt64 → MonoVal → Prop := fun v mv => mv = .scalar v

/-- Canonical value representation for `Bool` (`0`/`1` scalar). -/
def valRepBool : Bool → MonoVal → Prop := fun b mv => mv = .scalar (boolW b)

/-- Canonical value representation for `Nat`. -/
def valRepNat : Nat → MonoVal → Prop := fun n mv => mv = .nat n

/-- Transitivity of `MonoStepStar`. -/
theorem monoStepStar_trans {m : MonoProgram} {ro : MonoRodata} {a b c : MonoState}
    (h1 : MonoStepStar m ro a b) (h2 : MonoStepStar m ro b c) :
    MonoStepStar m ro a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- `entryCode` of `okVal v` is always `some 0`. -/
theorem entryCode_okVal (v : MonoVal) : entryCode (okVal v) = some 0 := rfl

/-- `entryCode` of `errVal code` matches `SolanaM.runEntry` error normalization. -/
theorem entryCode_errVal (code : UInt64) :
    entryCode (errVal code) = some (if code == 0 then Err.customBase else code) := rfl

/-! ## 2. Compositional Simulation Judgments (`SourceSim` and `StepSim`) -/

/-- Compositional simulation of a complete `SolanaM α` computation `comp` by `code : MonoCode`
    under environment `env`, value relation `R`, and state precondition `P`.
    Parametric in the call-stack continuation `k`, so it applies both at top-level (`k = []`)
    and inside helper calls (`k = frame :: k'`). -/
def SourceSim (m : MonoProgram) (ro : MonoRodata) {α : Type}
    (R : α → MonoVal → Prop) (P : SvmState → Prop)
    (comp : SolanaM α) (code : MonoCode) (env : MonoEnv) : Prop :=
  ∀ (s : SvmState) (mc : MonoMach) (k : MonoKont),
    MachRel mc s → P s →
    ∃ (r : MonoVar) (env' : MonoEnv) (mv : MonoVal) (mc' : MonoMach),
      MonoStepStar m ro (.running code env k mc) (.running (.ret r) env' k mc') ∧
      env'.vars r = some mv ∧
      StepValRep R (comp s) mv ∧
      MachRel mc' (stepState (comp s))

/-- Continuation-passing simulation of a `SolanaM α` step `comp` by `code : MonoCode`
    whose success continuation is `kOk : MonoCode`.
    On `.ok a s'`, `code` reaches `kOk` with post-state invariant `Q a s'`, post-environment
    invariant `EnvPost a env'`, and `MachRel mc' s'`.
    On `.err e s'`, `code` short-circuits directly to `.ret r` with `errVal e` and `MachRel mc' s'`. -/
def StepSim (m : MonoProgram) (ro : MonoRodata) {α : Type}
    (P : SvmState → Prop) (Q : α → SvmState → Prop) (EnvPost : α → MonoEnv → Prop)
    (comp : SolanaM α) (code kOk : MonoCode) (env : MonoEnv) : Prop :=
  ∀ (s : SvmState) (mc : MonoMach) (k : MonoKont),
    MachRel mc s → P s →
    match comp s with
    | .ok a s' =>
      Q a s' ∧
      ∃ (env' : MonoEnv) (mc' : MonoMach),
        MonoStepStar m ro (.running code env k mc) (.running kOk env' k mc') ∧
        EnvPost a env' ∧
        MachRel mc' s'
    | .err e s' =>
      ∃ (r : MonoVar) (env' : MonoEnv) (mc' : MonoMach),
        MonoStepStar m ro (.running code env k mc) (.running (.ret r) env' k mc') ∧
        env'.vars r = some (errVal e) ∧
        MachRel mc' s'

/-- Strengthening the state precondition preserves `SourceSim`. -/
theorem SourceSim.weaken {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P1 P2 : SvmState → Prop}
    {comp : SolanaM α} {code : MonoCode} {env : MonoEnv}
    (hImpl : ∀ s, P2 s → P1 s)
    (hSim : SourceSim m ro R P1 comp code env) :
    SourceSim m ro R P2 comp code env :=
  fun s mc k hRel hP2 => hSim s mc k hRel (hImpl s hP2)

/-- Weakening the post-environment or strengthening the precondition preserves `StepSim`. -/
theorem StepSim.weaken {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {P1 P2 : SvmState → Prop} {Q1 Q2 : α → SvmState → Prop}
    {E1 E2 : α → MonoEnv → Prop}
    {comp : SolanaM α} {code kOk : MonoCode} {env : MonoEnv}
    (hP : ∀ s, P2 s → P1 s)
    (hQ : ∀ a s, Q1 a s → Q2 a s)
    (hE : ∀ a env', E1 a env' → E2 a env')
    (hStep : StepSim m ro P1 Q1 E1 comp code kOk env) :
    StepSim m ro P2 Q2 E2 comp code kOk env := by
  intro s mc k hRel hP2
  have h := hStep s mc k hRel (hP s hP2)
  cases hC : comp s with
  | ok a s' =>
    rw [hC] at h
    rcases h with ⟨hq, env', mc', hStar, he, hRel'⟩
    exact ⟨hQ a s' hq, env', mc', hStar, hE a env' he, hRel'⟩
  | err e s' =>
    rw [hC] at h
    exact h

/-! ## 3. Bridge to `ExecutionContract.SourceCorrespondenceOn` -/

/-- Any `SourceSim` judgment for a top-level entrypoint declaration implies
    `ExecutionContract.SourceCorrespondenceOn`. -/
theorem SourceSim.to_sourceCorrespondenceOn
    {P : Input → SvmState → Prop} {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    {R : Unit → MonoVal → Prop} {param : MonoVar} {body : MonoCode}
    (hEntry : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (hSim : ∀ (x : Input) (s : SvmState), InputRep x s → P x s →
      SourceSim m ro R (fun st => st = s) (f x.ptr) body
        (MonoEnv.empty.bind param (.scalar x.ptr))) :
    SourceCorrespondenceOn P f m ro := by
  intro x s hInput hP code s' hRun
  have hInit : MonoState.init m x =
      .running body (MonoEnv.empty.bind param (.scalar x.ptr)) []
        ⟨x.initMem, x.hostState, x.initStackSp⟩ := by
    unfold MonoState.init
    rw [hEntry]
    rfl
  have hMach : MachRel ⟨x.initMem, x.hostState, x.initStackSp⟩ s :=
    MachRel.of_inputRep hInput
  obtain ⟨r, env', mv, mc', hStar, hVar, hStepRep, hMach'⟩ :=
    hSim x s hInput hP s ⟨x.initMem, x.hostState, x.initStackSp⟩ [] hMach rfl
  cases hComp : f x.ptr s with
  | ok u sPost =>
    cases u
    rw [hComp] at hStepRep hMach'
    have hRunEq : SolanaM.runEntry (f x.ptr) s = (0, sPost) := by
      simp [SolanaM.runEntry, hComp]
    have hPair := Prod.mk.inj (hRunEq.symm.trans hRun)
    rcases hPair with ⟨hCode, hState⟩
    subst code
    subst s'
    rcases hStepRep with ⟨v, hMv, _⟩
    have hRet : (env'.vars r).bind entryCode = some 0 := by
      rw [hVar, hMv]
      rfl
    have hHalts : MonoHalts m ro x ⟨0, mc'.mem, mc'.host⟩ := by
      unfold MonoHalts
      rw [hInit]
      exact monoStepStar_trans hStar (.step (.retTop hRet) (.refl _))
    exact ⟨⟨0, mc'.mem, mc'.host⟩, hHalts, OutputRep.of_exact rfl hMach'.2.2 hMach'.1⟩
  | err e sPost =>
    rw [hComp] at hStepRep hMach'
    let norm := if e == 0 then Err.customBase else e
    have hRunEq : SolanaM.runEntry (f x.ptr) s = (norm, sPost) := by
      simp [SolanaM.runEntry, hComp, norm]
    have hPair := Prod.mk.inj (hRunEq.symm.trans hRun)
    rcases hPair with ⟨hCode, hState⟩
    subst code
    subst s'
    have hRet : (env'.vars r).bind entryCode = some norm := by
      rw [hVar, hStepRep]
      rfl
    have hHalts : MonoHalts m ro x ⟨norm, mc'.mem, mc'.host⟩ := by
      unfold MonoHalts
      rw [hInit]
      exact monoStepStar_trans hStar (.step (.retTop hRet) (.refl _))
    exact ⟨⟨norm, mc'.mem, mc'.host⟩, hHalts, OutputRep.of_exact rfl hMach'.2.2 hMach'.1⟩

/-- Unconditional `SourceSim` implies global `EntrypointSemantics.SourceCorrespondence`. -/
theorem SourceSim.to_sourceCorrespondence
    {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    {R : Unit → MonoVal → Prop} {param : MonoVar} {body : MonoCode}
    (hEntry : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (hSim : ∀ (ptr : Ptr),
      SourceSim m ro R (fun _ => True) (f ptr) body
        (MonoEnv.empty.bind param (.scalar ptr))) :
    SourceCorrespondence f m ro :=
  sourceCorrespondenceOn_true_iff.mp
    (SourceSim.to_sourceCorrespondenceOn hEntry
      (fun x _ _ _ => (hSim x.ptr).weaken (fun _ _ => trivial)))

/-! ## 4. Core Monadic Simulation Rules (`sim_pure`, `sim_fail`, `sim_bind`) -/

/-- Simulation rule for `pure a` (`SolanaM.pure a`). -/
theorem sim_pure {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop}
    {a : α} {aAtom : MonoAtom} {v : MonoVar} {env : MonoEnv} {mv : MonoVal}
    (hAtom : evalAtom env aAtom = some mv)
    (hRep : R a mv) :
    SourceSim m ro R P (pure a) (.letBind v (.ctor 0 [aAtom, .erased]) (.ret v)) env := by
  intro s mc k hRel _
  have hRhs : evalRhs m ro env mc (.ctor 0 [aAtom, .erased]) = .val (okVal mv) mc := by
    simp only [evalRhs, evalAtoms, hAtom]
    rfl
  refine ⟨v, env.bind v (okVal mv), okVal mv, mc,
    .step (.letVal hRhs) (.refl _), ?_, ⟨mv, rfl, hRep⟩, hRel⟩
  simp [MonoEnv.bind]

/-- Simulation rule for `SolanaM.fail code`. -/
theorem sim_fail {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop}
    {code : UInt64} {codeAtom : MonoAtom} {v : MonoVar} {env : MonoEnv}
    (hAtom : evalAtom env codeAtom = some (.scalar code)) :
    SourceSim m ro R P (SolanaM.fail code)
      (.letBind v (.ctor 1 [codeAtom, .erased]) (.ret v)) env := by
  intro s mc k hRel _
  have hRhs : evalRhs m ro env mc (.ctor 1 [codeAtom, .erased]) = .val (errVal code) mc := by
    simp only [evalRhs, evalAtoms, hAtom]
    rfl
  refine ⟨v, env.bind v (errVal code), errVal code, mc,
    .step (.letVal hRhs) (.refl _), ?_, rfl, hRel⟩
  simp [MonoEnv.bind]

/-- Compositional simulation rule for monadic bind (`comp >>= f`). -/
theorem sim_bind {m : MonoProgram} {ro : MonoRodata} {α β : Type}
    {R : β → MonoVal → Prop} {P : SvmState → Prop}
    {Q : α → SvmState → Prop} {EnvPost : α → MonoEnv → Prop}
    {comp : SolanaM α} {f : α → SolanaM β} {code kOk : MonoCode} {env : MonoEnv}
    (hStep : StepSim m ro P Q EnvPost comp code kOk env)
    (hCont : ∀ a env', EnvPost a env' → SourceSim m ro R (Q a) (f a) kOk env') :
    SourceSim m ro R P (comp >>= f) code env := by
  intro s mc k hRel hP
  have h := hStep s mc k hRel hP
  cases hComp : comp s with
  | ok a s' =>
    rw [hComp] at h
    rcases h with ⟨hQ, env', mc', hStar1, hEnv', hRel'⟩
    obtain ⟨r, env'', mv, mc'', hStar2, hVar, hRep, hRel''⟩ :=
      hCont a env' hEnv' s' mc' k hRel' hQ
    have hBind : (comp >>= f) s = f a s' := by
      change SolanaM.bind comp f s = f a s'
      simp [SolanaM.bind, hComp]
    rw [hBind]
    exact ⟨r, env'', mv, mc'', monoStepStar_trans hStar1 hStar2, hVar, hRep, hRel''⟩
  | err e s' =>
    rw [hComp] at h
    rcases h with ⟨r, env', mc', hStar, hVar, hRel'⟩
    have hBind : (comp >>= f) s = .err e s' := by
      change SolanaM.bind comp f s = .err e s'
      simp [SolanaM.bind, hComp]
    rw [hBind]
    exact ⟨r, env', errVal e, mc', hStar, hVar, rfl, hRel'⟩

/-! ## 5. Shared `MonoStep` Stepping Helpers -/

/-- Binding a variable different from `a` leaves `evalAtom` unchanged. -/
theorem evalAtom_bind_ne {env : MonoEnv} {a : MonoAtom} {v : MonoVar} {x : MonoVal}
    (hne : a ≠ .var v) : evalAtom (env.bind v x) a = evalAtom env a := by
  cases a with
  | var w =>
    have hw : w ≠ v := fun h => hne (congrArg MonoAtom.var h)
    simp [evalAtom, MonoEnv.bind, hw]
  | lit _ => rfl
  | erased => rfl

/-- Evaluate a 2-element atom list. -/
theorem evalAtoms_two (env : MonoEnv) (a b : MonoAtom) (va vb : MonoVal)
    (ha : evalAtom env a = some va) (hb : evalAtom env b = some vb) :
    evalAtoms env [a, b] = some [va, vb] := by
  simp only [evalAtoms, ha, hb]
  rfl

/-- Evaluate a 3-element atom list. -/
theorem evalAtoms_three (env : MonoEnv) (a b c : MonoAtom) (va vb vc : MonoVal)
    (ha : evalAtom env a = some va) (hb : evalAtom env b = some vb)
    (hc : evalAtom env c = some vc) :
    evalAtoms env [a, b, c] = some [va, vb, vc] := by
  simp only [evalAtoms, ha, hb, hc]
  rfl

/-- Two-step execution of a `letBind` producing `okVal v` followed by a `SvmStep` `cases`. -/
theorem step_ok_cases {m : MonoProgram} {ro : MonoRodata}
    {rhs : MonoRhs} {tmp dst st eVar stErr : MonoVar} {kOk kErr : MonoCode}
    {env : MonoEnv} {k : MonoKont} {mc mc' : MonoMach} {v : MonoVal}
    (hRhs : evalRhs m ro env mc rhs = .val (okVal v) mc') :
    MonoStepStar m ro
      (.running (.letBind tmp rhs (.cases tmp [(0, [dst, st], kOk), (1, [eVar, stErr], kErr)] none))
        env k mc)
      (.running kOk (((env.bind tmp (okVal v)).bind dst v).bind st .erased) k mc') := by
  have hCase : casesTarget (env.bind tmp (okVal v)) tmp
      [(0, [dst, st], kOk), (1, [eVar, stErr], kErr)] none =
      some (((env.bind tmp (okVal v)).bind dst v).bind st .erased, kOk) := by
    simp [casesTarget, MonoEnv.bind, okVal, selectAlt, bindAll]
  exact .step (.letVal hRhs) (.step (.casesTake hCase) (.refl _))

/-- Single-step execution of a boolean (`0`/`1`) `cases` branch. -/
theorem step_bool_cases {m : MonoProgram} {ro : MonoRodata}
    {v : MonoVar} {k0 k1 : MonoCode} {env : MonoEnv} {k : MonoKont} {mc : MonoMach} {b : Bool}
    (hv : env.vars v = some (.scalar (boolW b))) :
    MonoStep m ro
      (.running (.cases v [(0, [], k0), (1, [], k1)] none) env k mc)
      (.running (if b then k1 else k0) env k mc) := by
  apply MonoStep.casesTake
  cases b
  · simp [casesTarget, hv, boolW, selectAlt, bindAll]
  · simp [casesTarget, hv, boolW, selectAlt, bindAll]

/-- Two-step error return: bind literal `code`, construct `errVal code`, and return it. -/
theorem step_err_ret {m : MonoProgram} {ro : MonoRodata}
    (vErr vRes : MonoVar) (code : UInt64) (env : MonoEnv) (k : MonoKont) (mc : MonoMach) :
    ∃ env',
      MonoStepStar m ro
        (.running (.letBind vErr (.atom (.lit (.uint64 code)))
          (.letBind vRes (.ctor 1 [.var vErr, .erased]) (.ret vRes))) env k mc)
        (.running (.ret vRes) env' k mc) ∧
      env'.vars vRes = some (errVal code) := by
  let env1 := env.bind vErr (.scalar code)
  have h1 : evalRhs m ro env mc (.atom (.lit (.uint64 code))) = .val (.scalar code) mc := rfl
  have h2 : evalRhs m ro env1 mc (.ctor 1 [.var vErr, .erased]) = .val (errVal code) mc := by
    simp [evalRhs, evalAtoms, evalAtom, env1, MonoEnv.bind, errVal]
  refine ⟨env1.bind vRes (errVal code), .step (.letVal h1) (.step (.letVal h2) (.refl _)), ?_⟩
  simp [MonoEnv.bind]

private theorem ui64_and_mask (a : UInt64) : a &&& 0xFFFFFFFFFFFFFFFF = a := by
  apply UInt64.toBitVec_inj.mp
  have hMask : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := rfl
  rw [UInt64.toBitVec_and, hMask, BitVec.and_allOnes]

/-- Evaluate `UInt64.add` in `evalRhs`. -/
theorem eval_u64_add {m : MonoProgram} {ro : MonoRodata} {env : MonoEnv} {mc : MonoMach}
    {a b : UInt64} {aAtom bAtom : MonoAtom} (hNo : findDecl m `UInt64.add = none)
    (hA : evalAtom env aAtom = some (.scalar a)) (hB : evalAtom env bAtom = some (.scalar b)) :
    evalRhs m ro env mc (.app `UInt64.add [aAtom, bAtom]) = .val (.scalar (a + b)) mc := by
  have hE := evalAtoms_two env aAtom bAtom (.scalar a) (.scalar b) hA hB
  simp only [evalRhs, hE, hNo, evalPrim]
  change RhsOut.val (.scalar ((a + b) &&& 0xFFFFFFFFFFFFFFFF)) mc = _
  rw [ui64_and_mask]

/-- Evaluate `UInt64.sub` in `evalRhs`. -/
theorem eval_u64_sub {m : MonoProgram} {ro : MonoRodata} {env : MonoEnv} {mc : MonoMach}
    {a b : UInt64} {aAtom bAtom : MonoAtom} (hNo : findDecl m `UInt64.sub = none)
    (hA : evalAtom env aAtom = some (.scalar a)) (hB : evalAtom env bAtom = some (.scalar b)) :
    evalRhs m ro env mc (.app `UInt64.sub [aAtom, bAtom]) = .val (.scalar (a - b)) mc := by
  have hE := evalAtoms_two env aAtom bAtom (.scalar a) (.scalar b) hA hB
  simp only [evalRhs, hE, hNo, evalPrim]
  change RhsOut.val (.scalar ((a - b) &&& 0xFFFFFFFFFFFFFFFF)) mc = _
  rw [ui64_and_mask]

/-- Evaluate `UInt64.mul` in `evalRhs`. -/
theorem eval_u64_mul {m : MonoProgram} {ro : MonoRodata} {env : MonoEnv} {mc : MonoMach}
    {a b : UInt64} {aAtom bAtom : MonoAtom} (hNo : findDecl m `UInt64.mul = none)
    (hA : evalAtom env aAtom = some (.scalar a)) (hB : evalAtom env bAtom = some (.scalar b)) :
    evalRhs m ro env mc (.app `UInt64.mul [aAtom, bAtom]) = .val (.scalar (a * b)) mc := by
  have hE := evalAtoms_two env aAtom bAtom (.scalar a) (.scalar b) hA hB
  simp only [evalRhs, hE, hNo, evalPrim]
  change RhsOut.val (.scalar ((a * b) &&& 0xFFFFFFFFFFFFFFFF)) mc = _
  rw [ui64_and_mask]

/-- Evaluate `UInt64.div` in `evalRhs`. -/
theorem eval_u64_div {m : MonoProgram} {ro : MonoRodata} {env : MonoEnv} {mc : MonoMach}
    {a b : UInt64} {aAtom bAtom : MonoAtom} (hNo : findDecl m `UInt64.div = none)
    (hA : evalAtom env aAtom = some (.scalar a)) (hB : evalAtom env bAtom = some (.scalar b)) :
    evalRhs m ro env mc (.app `UInt64.div [aAtom, bAtom]) = .val (.scalar (a / b)) mc := by
  have hE := evalAtoms_two env aAtom bAtom (.scalar a) (.scalar b) hA hB
  simp only [evalRhs, hE, hNo, evalPrim]
  change RhsOut.val (.scalar ((a &&& 0xFFFFFFFFFFFFFFFF) / (b &&& 0xFFFFFFFFFFFFFFFF))) mc = _
  rw [ui64_and_mask, ui64_and_mask]

/-- Evaluate `UInt64.decLe` in `evalRhs`. -/
theorem eval_u64_decLe {m : MonoProgram} {ro : MonoRodata} {env : MonoEnv} {mc : MonoMach}
    {a b : UInt64} {aAtom bAtom : MonoAtom} (hNo : findDecl m `UInt64.decLe = none)
    (hA : evalAtom env aAtom = some (.scalar a)) (hB : evalAtom env bAtom = some (.scalar b)) :
    evalRhs m ro env mc (.app `UInt64.decLe [aAtom, bAtom]) =
      .val (.scalar (boolW (decide (a ≤ b)))) mc := by
  have hE := evalAtoms_two env aAtom bAtom (.scalar a) (.scalar b) hA hB
  simp only [evalRhs, hE, hNo, evalPrim]
  change RhsOut.val (.scalar (boolW (decide ((a &&& 0xFFFFFFFFFFFFFFFF) ≤
    (b &&& 0xFFFFFFFFFFFFFFFF))))) mc = _
  rw [ui64_and_mask, ui64_and_mask]

/-- Evaluate `UInt64.beq` in `evalRhs`. -/
theorem eval_u64_beq {m : MonoProgram} {ro : MonoRodata} {env : MonoEnv} {mc : MonoMach}
    {a b : UInt64} {aAtom bAtom : MonoAtom} (hNo : findDecl m `UInt64.beq = none)
    (hA : evalAtom env aAtom = some (.scalar a)) (hB : evalAtom env bAtom = some (.scalar b)) :
    evalRhs m ro env mc (.app `UInt64.beq [aAtom, bAtom]) =
      .val (.scalar (boolW (a == b))) mc := by
  have hE := evalAtoms_two env aAtom bAtom (.scalar a) (.scalar b) hA hB
  simp only [evalRhs, hE, hNo, evalPrim]
  change RhsOut.val (.scalar (boolW ((a &&& 0xFFFFFFFFFFFFFFFF) ==
    (b &&& 0xFFFFFFFFFFFFFFFF)))) mc = _
  rw [ui64_and_mask, ui64_and_mask]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SourceSimulation."

end LeanSVM.Compiler.SourceSimulation
