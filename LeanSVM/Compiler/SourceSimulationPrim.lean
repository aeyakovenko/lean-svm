/-
  LeanSVM.Compiler.SourceSimulationPrim (Milestone M14a, `#169`):
  Primitive Lean-to-Mono simulation rules (`sim_load`, `sim_store`, `sim_checkedArithmetic`,
  `sim_stackAlloc`, `sim_syscall`) and a concrete multi-step regression witness whose
  `ExecutionContract.SourceCorrespondenceOn` is discharged compositionally using ONLY
  `sim_bind`, `sim_load`, `sim_checkedArithmetic`, `sim_store`, and `sim_pure`.
  Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Compiler.SourceSimulation
import LeanSVM.Input
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.SourceSimulationPrim

open LeanSVM LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.EntrypointSemantics LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.SourceSimulation

/-! ## 1. Memory Loads (`sim_load`) and Stores (`sim_store`) -/

inductive MemWidth where | u8 | u16 | u32 | u64
def MemWidth.ty : MemWidth → Type
  | .u8 => UInt8 | .u16 => UInt16 | .u32 => UInt32 | .u64 => UInt64
def MemWidth.toU64 : {w : MemWidth} → w.ty → UInt64
  | .u8, v => v.toUInt64 | .u16, v => v.toUInt64 | .u32, v => v.toUInt64 | .u64, v => v
def MemWidth.loadFn : MemWidth → Lean.Name
  | .u8 => `LeanSVM.rawLoadU8 | .u16 => `LeanSVM.rawLoadU16
  | .u32 => `LeanSVM.rawLoadU32 | .u64 => `LeanSVM.rawLoadU64
def MemWidth.loadSem : (w : MemWidth) → Ptr → SolanaM w.ty
  | .u8 => rawLoadU8 | .u16 => rawLoadU16 | .u32 => rawLoadU32 | .u64 => rawLoadU64
def MemWidth.storeFn : MemWidth → Lean.Name
  | .u8 => `LeanSVM.rawStoreU8 | .u16 => `LeanSVM.rawStoreU16
  | .u32 => `LeanSVM.rawStoreU32 | .u64 => `LeanSVM.rawStoreU64
def MemWidth.storeSem : (w : MemWidth) → Ptr → w.ty → SolanaM Unit
  | .u8 => rawStoreU8 | .u16 => rawStoreU16 | .u32 => rawStoreU32 | .u64 => rawStoreU64
def loadCode (w : MemWidth) (ptrAtom : MonoAtom)
    (tmp dst st eVar stErr : MonoVar) (kOk kErr : MonoCode) : MonoCode :=
  .letBind tmp (.app w.loadFn [ptrAtom, .erased])
    (.cases tmp [(0, [dst, st], kOk), (1, [eVar, stErr], kErr)] none)
def storeCode (w : MemWidth) (ptrAtom valAtom : MonoAtom)
    (tmp dst st eVar stErr : MonoVar) (kOk kErr : MonoCode) : MonoCode :=
  .letBind tmp (.app w.storeFn [ptrAtom, valAtom, .erased])
    (.cases tmp [(0, [dst, st], kOk), (1, [eVar, stErr], kErr)] none)

private theorem evalRhs_load {m : MonoProgram} {ro : MonoRodata} {env : MonoEnv} {mc : MonoMach}
    {s : SvmState} (w : MemWidth) {ptr : Ptr} {ptrAtom : MonoAtom}
    (hRel : MachRel mc s) (hNo : findDecl m w.loadFn = none)
    (hE : evalAtoms env [ptrAtom, .erased] = some [.scalar ptr, .erased]) :
    evalRhs m ro env mc (.app w.loadFn [ptrAtom, .erased]) =
      .val (okVal (.scalar (match w with
        | .u8 => (s.readU8 ptr).toUInt64 | .u16 => (s.readU16 ptr).toUInt64
        | .u32 => (s.readU32 ptr).toUInt64 | .u64 => s.readU64 ptr))) mc := by
  cases w
  all_goals dsimp only [MemWidth.loadFn] at hNo ⊢
  all_goals simp only [evalRhs, hE, hNo]
  · change RhsOut.val (okVal (.scalar (loadBytes mc.mem ptr .b1))) mc = _
    rw [hRel.1, svmState_readU8_eq_loadBytes]
  · change RhsOut.val (okVal (.scalar (loadBytes mc.mem ptr .b2))) mc = _
    rw [hRel.1, svmState_readU16_eq_loadBytes]
  · change RhsOut.val (okVal (.scalar (loadBytes mc.mem ptr .b4))) mc = _
    rw [hRel.1, svmState_readU32_eq_loadBytes]
  · change RhsOut.val (okVal (.scalar (loadBytes mc.mem ptr .b8))) mc = _
    rw [hRel.1, svmState_readU64_eq_loadBytes]

/-- Primitive simulation rule for `rawLoadU8`, `rawLoadU16`, `rawLoadU32`, and `rawLoadU64`. -/
theorem sim_load {m : MonoProgram} {ro : MonoRodata} {P : SvmState → Prop}
    (w : MemWidth) {ptr : Ptr} {ptrAtom : MonoAtom}
    {tmp dst st eVar stErr : MonoVar} {kOk kErr : MonoCode} {env : MonoEnv}
    (hNoDecl : findDecl m w.loadFn = none) (hPtr : evalAtom env ptrAtom = some (.scalar ptr)) :
    StepSim m ro P (fun _ s => P s)
      (fun v env' => env' = ((env.bind tmp (okVal (.scalar (w.toU64 v)))).bind dst
        (.scalar (w.toU64 v))).bind st .erased)
      (w.loadSem ptr) (loadCode w ptrAtom tmp dst st eVar stErr kOk kErr) kOk env := by
  intro s mc k hRel hP
  have hR := evalRhs_load (ro := ro) w hRel hNoDecl
    (evalAtoms_two env ptrAtom .erased (.scalar ptr) .erased hPtr rfl)
  cases w
  all_goals exact ⟨hP, _, mc, step_ok_cases hR, rfl, hRel⟩

/-- Primitive simulation rule for `rawStoreU8`, `rawStoreU16`, `rawStoreU32`, and `rawStoreU64`. -/
theorem sim_store {m : MonoProgram} {ro : MonoRodata} {P : SvmState → Prop}
    (w : MemWidth) {ptr : Ptr} {val : w.ty} {ptrAtom valAtom : MonoAtom}
    {tmp dst st eVar stErr : MonoVar} {kOk kErr : MonoCode} {env : MonoEnv}
    (hNoDecl : findDecl m w.storeFn = none) (hPtr : evalAtom env ptrAtom = some (.scalar ptr))
    (hVal : evalAtom env valAtom = some (.scalar (w.toU64 val))) :
    StepSim m ro P (fun _ _ => True)
      (fun _ env' => env' = ((env.bind tmp (okVal .erased)).bind dst .erased).bind st .erased)
      (w.storeSem ptr val) (storeCode w ptrAtom valAtom tmp dst st eVar stErr kOk kErr) kOk env := by
  intro s mc k hRel _
  have hE := evalAtoms_three env ptrAtom valAtom .erased (.scalar ptr)
    (.scalar (w.toU64 val)) .erased hPtr hVal rfl
  cases w
  all_goals dsimp only [MemWidth.ty] at val
  all_goals dsimp only [MemWidth.storeFn, MemWidth.toU64] at hNoDecl hE
  · have hR : evalRhs m ro env mc (.app `LeanSVM.rawStoreU8 [ptrAtom, valAtom, .erased]) =
        .val (okVal .erased) { mc with mem := (s.writeU8 ptr val).mem } := by
      simp only [evalRhs, hE, hNoDecl]
      change RhsOut.val (okVal .erased) { mc with mem := storeBytes mc.mem ptr .b1 val.toUInt64 } = _
      rw [hRel.1, svmState_writeU8_eq_storeBytes]
    exact ⟨trivial, _, _, step_ok_cases hR, rfl, ⟨rfl, hRel.2⟩⟩
  · have hR : evalRhs m ro env mc (.app `LeanSVM.rawStoreU16 [ptrAtom, valAtom, .erased]) =
        .val (okVal .erased) { mc with mem := (s.writeU16 ptr val).mem } := by
      simp only [evalRhs, hE, hNoDecl]
      change RhsOut.val (okVal .erased) { mc with mem := storeBytes mc.mem ptr .b2 val.toUInt64 } = _
      rw [hRel.1, svmState_writeU16_eq_storeBytes]
    exact ⟨trivial, _, _, step_ok_cases hR, rfl, ⟨rfl, hRel.2⟩⟩
  · have hR : evalRhs m ro env mc (.app `LeanSVM.rawStoreU32 [ptrAtom, valAtom, .erased]) =
        .val (okVal .erased) { mc with mem := (s.writeU32 ptr val).mem } := by
      simp only [evalRhs, hE, hNoDecl]
      change RhsOut.val (okVal .erased) { mc with mem := storeBytes mc.mem ptr .b4 val.toUInt64 } = _
      rw [hRel.1, svmState_writeU32_eq_storeBytes]
    exact ⟨trivial, _, _, step_ok_cases hR, rfl, ⟨rfl, hRel.2⟩⟩
  · have hR : evalRhs m ro env mc (.app `LeanSVM.rawStoreU64 [ptrAtom, valAtom, .erased]) =
        .val (okVal .erased) { mc with mem := (s.writeU64 ptr val).mem } := by
      simp only [evalRhs, hE, hNoDecl]
      change RhsOut.val (okVal .erased) { mc with mem := storeBytes mc.mem ptr .b8 val } = _
      rw [hRel.1, svmState_writeU64_eq_storeBytes]
    exact ⟨trivial, _, _, step_ok_cases hR, rfl, ⟨rfl, hRel.2⟩⟩

/-! ## 2. Checked 64-Bit Arithmetic (`sim_checkedArithmetic`) -/

inductive CheckedArithOp where | add | sub (errCode : UInt64 := Err.arithmeticOverflow) | mul
def CheckedArithOp.sem : CheckedArithOp → UInt64 → UInt64 → SolanaM UInt64
  | .add => checkedAdd64 | .sub ec => fun a b => checkedSub64 a b ec | .mul => checkedMul64
def errRetCode (vErr vRes : MonoVar) (code : UInt64) : MonoCode :=
  .letBind vErr (.atom (.lit (.uint64 code))) (.letBind vRes (.ctor 1 [.var vErr, .erased]) (.ret vRes))
def checkedAddCode (aAtom bAtom : MonoAtom)
    (vSum vCmp vErr vRes : MonoVar) (kOk : MonoCode) : MonoCode :=
  .letBind vSum (.app `UInt64.add [aAtom, bAtom])
    (.letBind vCmp (.app `UInt64.decLe [aAtom, .var vSum])
      (.cases vCmp [(0, [], errRetCode vErr vRes Err.arithmeticOverflow), (1, [], kOk)] none))
def checkedSubCode (aAtom bAtom : MonoAtom) (errCode : UInt64)
    (vCmp vDiff vErr vRes : MonoVar) (kOk : MonoCode) : MonoCode :=
  .letBind vCmp (.app `UInt64.decLe [bAtom, aAtom])
    (.cases vCmp [(0, [], errRetCode vErr vRes errCode),
      (1, [], .letBind vDiff (.app `UInt64.sub [aAtom, bAtom]) kOk)] none)
def checkedMulCode (aAtom bAtom : MonoAtom)
    (vZero vEqZ vProd vDiv vEqB vErr vRes : MonoVar) (kOk : MonoCode) : MonoCode :=
  .letBind vZero (.atom (.lit (.uint64 0)))
    (.letBind vEqZ (.app `UInt64.beq [aAtom, .var vZero])
      (.cases vEqZ
        [(0, [], .letBind vProd (.app `UInt64.mul [aAtom, bAtom])
          (.letBind vDiv (.app `UInt64.div [.var vProd, aAtom])
            (.letBind vEqB (.app `UInt64.beq [.var vDiv, bAtom])
              (.cases vEqB [(0, [], errRetCode vErr vRes Err.arithmeticOverflow), (1, [], kOk)] none)))),
         (1, [], .letBind vProd (.atom (.lit (.uint64 0))) kOk)] none))

theorem sim_checkedAdd64 {m : MonoProgram} {ro : MonoRodata} {P : SvmState → Prop}
    {a b : UInt64} {aAtom bAtom : MonoAtom}
    {vSum vCmp vErr vRes : MonoVar} {kOk : MonoCode} {env : MonoEnv}
    (hNoAdd : findDecl m `UInt64.add = none) (hNoLe : findDecl m `UInt64.decLe = none)
    (hA : evalAtom env aAtom = some (.scalar a)) (hB : evalAtom env bAtom = some (.scalar b))
    (hFreshA : aAtom ≠ .var vSum) (hNe : vSum ≠ vCmp) :
    StepSim m ro P (fun _ s => P s)
      (fun res env' => env'.vars vSum = some (.scalar res) ∧
        ∀ w, w ≠ vSum → w ≠ vCmp → env'.vars w = env.vars w)
      (checkedAdd64 a b) (checkedAddCode aAtom bAtom vSum vCmp vErr vRes kOk) kOk env := by
  intro s mc k hRel hP
  have hR1 := eval_u64_add (ro := ro) (mc := mc) hNoAdd hA hB
  let env1 := env.bind vSum (.scalar (a + b))
  have hVS : evalAtom env1 (.var vSum) = some (.scalar (a + b)) := by simp [evalAtom, env1, MonoEnv.bind]
  have hR2 := eval_u64_decLe (ro := ro) (mc := mc) hNoLe ((evalAtom_bind_ne hFreshA).trans hA) hVS
  let env2 := env1.bind vCmp (.scalar (boolW (decide (a ≤ a + b))))
  have hCase := step_bool_cases (m := m) (ro := ro) (v := vCmp) (env := env2) (k := k) (mc := mc)
    (k0 := errRetCode vErr vRes Err.arithmeticOverflow) (k1 := kOk)
    (b := decide (a ≤ a + b)) (by simp [env2, MonoEnv.bind])
  by_cases hLe : a ≤ a + b
  · rw [show checkedAdd64 a b s = .ok (a + b) s by
      simp [checkedAdd64, SolanaM.require, hLe, bind, SolanaM.bind, pure, SolanaM.pure]]
    simp only [decide_eq_true hLe, ↓reduceIte] at hCase
    refine ⟨hP, env2, mc, .step (.letVal hR1) (.step (.letVal hR2) (.step hCase (.refl _))),
      ⟨by simp [env2, env1, MonoEnv.bind, hNe],
       fun w h1 h2 => by simp [env2, env1, MonoEnv.bind, h1, h2]⟩, hRel⟩
  · rw [show checkedAdd64 a b s = .err Err.arithmeticOverflow s by
      simp [checkedAdd64, SolanaM.require, hLe, bind, SolanaM.bind, SolanaM.fail]]
    simp only [decide_eq_false hLe, Bool.false_eq_true, ↓reduceIte] at hCase
    obtain ⟨envE, hES, hEV⟩ := step_err_ret (m := m) (ro := ro) vErr vRes Err.arithmeticOverflow env2 k mc
    exact ⟨vRes, envE, mc, .step (.letVal hR1) (.step (.letVal hR2) (.step hCase hES)), hEV, hRel⟩

theorem sim_checkedSub64 {m : MonoProgram} {ro : MonoRodata} {P : SvmState → Prop}
    {a b errCode : UInt64} {aAtom bAtom : MonoAtom}
    {vCmp vDiff vErr vRes : MonoVar} {kOk : MonoCode} {env : MonoEnv}
    (hNoLe : findDecl m `UInt64.decLe = none) (hNoSub : findDecl m `UInt64.sub = none)
    (hA : evalAtom env aAtom = some (.scalar a)) (hB : evalAtom env bAtom = some (.scalar b))
    (hFreshA : aAtom ≠ .var vCmp) (hFreshB : bAtom ≠ .var vCmp) :
    StepSim m ro P (fun _ s => P s)
      (fun res env' => env'.vars vDiff = some (.scalar res) ∧
        ∀ w, w ≠ vCmp → w ≠ vDiff → env'.vars w = env.vars w)
      (checkedSub64 a b errCode)
      (checkedSubCode aAtom bAtom errCode vCmp vDiff vErr vRes kOk) kOk env := by
  intro s mc k hRel hP
  have hR1 := eval_u64_decLe (ro := ro) (mc := mc) hNoLe hB hA
  let env1 := env.bind vCmp (.scalar (boolW (decide (b ≤ a))))
  have hCase := step_bool_cases (m := m) (ro := ro) (v := vCmp) (env := env1) (k := k) (mc := mc)
    (k0 := errRetCode vErr vRes errCode) (k1 := .letBind vDiff (.app `UInt64.sub [aAtom, bAtom]) kOk)
    (b := decide (b ≤ a)) (by simp [env1, MonoEnv.bind])
  by_cases hLe : b ≤ a
  · rw [show checkedSub64 a b errCode s = .ok (a - b) s by
      simp [checkedSub64, SolanaM.require, hLe, bind, SolanaM.bind, pure, SolanaM.pure]]
    simp only [decide_eq_true hLe, ↓reduceIte] at hCase
    have hR2 := eval_u64_sub (ro := ro) (env := env1) (mc := mc) hNoSub
      ((evalAtom_bind_ne hFreshA).trans hA) ((evalAtom_bind_ne hFreshB).trans hB)
    refine ⟨hP, env1.bind vDiff (.scalar (a - b)), mc,
      .step (.letVal hR1) (.step hCase (.step (.letVal hR2) (.refl _))),
      ⟨by simp [MonoEnv.bind], fun w h1 h2 => by simp [env1, MonoEnv.bind, h1, h2]⟩, hRel⟩
  · rw [show checkedSub64 a b errCode s = .err errCode s by
      simp [checkedSub64, SolanaM.require, hLe, bind, SolanaM.bind, SolanaM.fail]]
    simp only [decide_eq_false hLe, Bool.false_eq_true, ↓reduceIte] at hCase
    obtain ⟨envE, hES, hEV⟩ := step_err_ret (m := m) (ro := ro) vErr vRes errCode env1 k mc
    exact ⟨vRes, envE, mc, .step (.letVal hR1) (.step hCase hES), hEV, hRel⟩

theorem sim_checkedMul64 {m : MonoProgram} {ro : MonoRodata} {P : SvmState → Prop}
    {a b : UInt64} {aAtom bAtom : MonoAtom}
    {vZero vEqZ vProd vDiv vEqB vErr vRes : MonoVar} {kOk : MonoCode} {env : MonoEnv}
    (hNoBeq : findDecl m `UInt64.beq = none) (hNoMul : findDecl m `UInt64.mul = none)
    (hNoDiv : findDecl m `UInt64.div = none)
    (hA : evalAtom env aAtom = some (.scalar a)) (hB : evalAtom env bAtom = some (.scalar b))
    (hFA : aAtom ≠ .var vZero ∧ aAtom ≠ .var vEqZ ∧ aAtom ≠ .var vProd)
    (hFB : bAtom ≠ .var vZero ∧ bAtom ≠ .var vEqZ ∧ bAtom ≠ .var vProd ∧ bAtom ≠ .var vDiv)
    (hNe : vProd ≠ vDiv ∧ vProd ≠ vEqB) :
    StepSim m ro P (fun _ s => P s)
      (fun res env' => env'.vars vProd = some (.scalar res) ∧
        ∀ w, w ≠ vZero → w ≠ vEqZ → w ≠ vProd → w ≠ vDiv → w ≠ vEqB → env'.vars w = env.vars w)
      (checkedMul64 a b)
      (checkedMulCode aAtom bAtom vZero vEqZ vProd vDiv vEqB vErr vRes kOk) kOk env := by
  intro s mc k hRel hP
  let env0 := env.bind vZero (.scalar 0)
  have hR0 : evalRhs m ro env mc (.atom (.lit (.uint64 0))) = .val (.scalar 0) mc := rfl
  have hA0 : evalAtom env0 aAtom = some (.scalar a) := (evalAtom_bind_ne hFA.1).trans hA
  have hVZ : evalAtom env0 (.var vZero) = some (.scalar 0) := by simp [evalAtom, env0, MonoEnv.bind]
  have hRZ := eval_u64_beq (ro := ro) (mc := mc) hNoBeq hA0 hVZ
  let env1 := env0.bind vEqZ (.scalar (boolW (a == 0)))
  let nzBody := MonoCode.letBind vProd (.app `UInt64.mul [aAtom, bAtom])
    (.letBind vDiv (.app `UInt64.div [.var vProd, aAtom])
      (.letBind vEqB (.app `UInt64.beq [.var vDiv, bAtom])
        (.cases vEqB [(0, [], errRetCode vErr vRes Err.arithmeticOverflow), (1, [], kOk)] none)))
  have hCaseZ := step_bool_cases (m := m) (ro := ro) (v := vEqZ) (env := env1) (k := k) (mc := mc)
    (k0 := nzBody) (k1 := .letBind vProd (.atom (.lit (.uint64 0))) kOk)
    (b := (a == 0)) (by simp [env1, MonoEnv.bind])
  by_cases hZero : a = 0
  · subst hZero
    rw [show checkedMul64 0 b s = .ok 0 s by simp [checkedMul64, pure, SolanaM.pure]]
    simp only [beq_self_eq_true, ↓reduceIte] at hCaseZ
    have hRP : evalRhs m ro env1 mc (.atom (.lit (.uint64 0))) = .val (.scalar 0) mc := rfl
    refine ⟨hP, env1.bind vProd (.scalar 0), mc,
      .step (.letVal hR0) (.step (.letVal hRZ) (.step hCaseZ (.step (.letVal hRP) (.refl _)))),
      ⟨by simp [MonoEnv.bind], fun w h0 h1 h2 _ _ => by simp [env1, env0, MonoEnv.bind, h0, h1, h2]⟩, hRel⟩
  · have hBeqZ : (a == 0) = false := beq_false_of_ne hZero
    simp only [hBeqZ, Bool.false_eq_true, ↓reduceIte] at hCaseZ
    have hA1 : evalAtom env1 aAtom = some (.scalar a) := (evalAtom_bind_ne hFA.2.1).trans hA0
    have hB1 : evalAtom env1 bAtom = some (.scalar b) :=
      (evalAtom_bind_ne hFB.2.1).trans ((evalAtom_bind_ne hFB.1).trans hB)
    have hRM := eval_u64_mul (ro := ro) (mc := mc) hNoMul hA1 hB1
    let env2 := env1.bind vProd (.scalar (a * b))
    have hVP : evalAtom env2 (.var vProd) = some (.scalar (a * b)) := by simp [evalAtom, env2, MonoEnv.bind]
    have hRD := eval_u64_div (ro := ro) (mc := mc) hNoDiv hVP ((evalAtom_bind_ne hFA.2.2).trans hA1)
    let env3 := env2.bind vDiv (.scalar (a * b / a))
    have hVD : evalAtom env3 (.var vDiv) = some (.scalar (a * b / a)) := by simp [evalAtom, env3, MonoEnv.bind]
    have hRB := eval_u64_beq (ro := ro) (mc := mc) hNoBeq hVD
      ((evalAtom_bind_ne hFB.2.2.2).trans ((evalAtom_bind_ne hFB.2.2.1).trans hB1))
    let env4 := env3.bind vEqB (.scalar (boolW (a * b / a == b)))
    have hCaseB := step_bool_cases (m := m) (ro := ro) (v := vEqB) (env := env4) (k := k) (mc := mc)
      (k0 := errRetCode vErr vRes Err.arithmeticOverflow) (k1 := kOk)
      (b := (a * b / a == b)) (by simp [env4, MonoEnv.bind])
    by_cases hOk : a * b / a == b
    · rw [show checkedMul64 a b s = .ok (a * b) s by
        simp [checkedMul64, hBeqZ, SolanaM.require, hOk, bind, SolanaM.bind, pure, SolanaM.pure]]
      simp only [hOk, ↓reduceIte] at hCaseB
      refine ⟨hP, env4, mc, .step (.letVal hR0) (.step (.letVal hRZ) (.step hCaseZ
          (.step (.letVal hRM) (.step (.letVal hRD) (.step (.letVal hRB) (.step hCaseB (.refl _))))))),
        ⟨by simp [env4, env3, env2, MonoEnv.bind, hNe.1, hNe.2],
         fun w h0 h1 h2 h3 h4 => by simp [env4, env3, env2, env1, env0, MonoEnv.bind, h0, h1, h2, h3, h4]⟩, hRel⟩
    · have hBeqF : (a * b / a == b) = false := Bool.eq_false_iff.mpr hOk
      rw [show checkedMul64 a b s = .err Err.arithmeticOverflow s by
        simp [checkedMul64, hBeqZ, SolanaM.require, hBeqF, bind, SolanaM.bind, SolanaM.fail]]
      simp only [hBeqF, Bool.false_eq_true, ↓reduceIte] at hCaseB
      obtain ⟨envE, hES, hEV⟩ := step_err_ret (m := m) (ro := ro) vErr vRes Err.arithmeticOverflow env4 k mc
      exact ⟨vRes, envE, mc, .step (.letVal hR0) (.step (.letVal hRZ) (.step hCaseZ
          (.step (.letVal hRM) (.step (.letVal hRD) (.step (.letVal hRB) (.step hCaseB hES)))))), hEV, hRel⟩

/-- Unified dispatcher for checked 64-bit arithmetic (`checkedAdd64`, `checkedSub64`, `checkedMul64`). -/
theorem sim_checkedArithmetic {m : MonoProgram} {ro : MonoRodata} {P : SvmState → Prop}
    (op : CheckedArithOp) {a b : UInt64} {aAtom bAtom : MonoAtom}
    {vOut v1 v2 v3 v4 vErr vRes : MonoVar} {kOk : MonoCode} {env : MonoEnv}
    (hA : evalAtom env aAtom = some (.scalar a)) (hB : evalAtom env bAtom = some (.scalar b))
    (hAdd : op = .add → findDecl m `UInt64.add = none ∧ findDecl m `UInt64.decLe = none ∧
      aAtom ≠ .var vOut ∧ vOut ≠ v1)
    (hSub : ∀ ec, op = .sub ec → findDecl m `UInt64.decLe = none ∧ findDecl m `UInt64.sub = none ∧
      aAtom ≠ .var v1 ∧ bAtom ≠ .var v1)
    (hMul : op = .mul → findDecl m `UInt64.beq = none ∧ findDecl m `UInt64.mul = none ∧
      findDecl m `UInt64.div = none ∧ (aAtom ≠ .var v1 ∧ aAtom ≠ .var v2 ∧ aAtom ≠ .var vOut) ∧
      (bAtom ≠ .var v1 ∧ bAtom ≠ .var v2 ∧ bAtom ≠ .var vOut ∧ bAtom ≠ .var v3) ∧ (vOut ≠ v3 ∧ vOut ≠ v4)) :
    StepSim m ro P (fun _ s => P s)
      (fun res env' => env'.vars vOut = some (.scalar res) ∧
        ∀ w, w ≠ vOut → w ≠ v1 → w ≠ v2 → w ≠ v3 → w ≠ v4 → env'.vars w = env.vars w)
      (op.sem a b)
      (match op with
       | .add => checkedAddCode aAtom bAtom vOut v1 vErr vRes kOk
       | .sub ec => checkedSubCode aAtom bAtom ec v1 vOut vErr vRes kOk
       | .mul => checkedMulCode aAtom bAtom v1 v2 vOut v3 v4 vErr vRes kOk) kOk env := by
  cases op with
  | add =>
    rcases hAdd rfl with ⟨h1, h2, h3, h4⟩
    exact (sim_checkedAdd64 h1 h2 hA hB h3 h4).weaken (fun _ h => h) (fun _ _ h => h)
      (fun _ _ ⟨hr, hf⟩ => ⟨hr, fun w ho hw1 _ _ _ => hf w ho hw1⟩)
  | sub ec =>
    rcases hSub ec rfl with ⟨h1, h2, h3, h4⟩
    exact (sim_checkedSub64 h1 h2 hA hB h3 h4).weaken (fun _ h => h) (fun _ _ h => h)
      (fun _ _ ⟨hr, hf⟩ => ⟨hr, fun w ho hw1 _ _ _ => hf w hw1 ho⟩)
  | mul =>
    rcases hMul rfl with ⟨h1, h2, h3, h4, h5, h6⟩
    exact (sim_checkedMul64 h1 h2 h3 hA hB h4 h5 h6).weaken (fun _ h => h)
      (fun _ _ h => h) (fun _ _ ⟨hr, hf⟩ => ⟨hr, fun w ho hw1 hw2 hw3 hw4 => hf w hw1 hw2 ho hw3 hw4⟩)

/-! ## 3. Stack Allocation (`sim_stackAlloc`) & Host Syscalls (`sim_syscall`) -/

def stackAllocCode (sizeAtom : MonoAtom)
    (tmp dst st eVar stErr : MonoVar) (kOk kErr : MonoCode) : MonoCode :=
  .letBind tmp (.app `LeanSVM.rawStackAlloc [sizeAtom, .erased])
    (.cases tmp [(0, [dst, st], kOk), (1, [eVar, stErr], kErr)] none)

/-- Primitive simulation rule for `rawStackAlloc`. -/
theorem sim_stackAlloc {m : MonoProgram} {ro : MonoRodata} {P : SvmState → Prop}
    {sz : UInt64} {sizeAtom : MonoAtom}
    {tmp dst st eVar stErr : MonoVar} {kOk kErr : MonoCode} {env : MonoEnv}
    (hNoDecl : findDecl m `LeanSVM.rawStackAlloc = none)
    (hSize : evalAtom env sizeAtom = some (.scalar sz)) :
    StepSim m ro P (fun _ _ => True)
      (fun nextSp env' =>
        env' = ((env.bind tmp (okVal (.scalar nextSp))).bind dst (.scalar nextSp)).bind st .erased)
      (rawStackAlloc sz) (stackAllocCode sizeAtom tmp dst st eVar stErr kOk kErr) kOk env := by
  intro s mc k hRel _
  let nextSp := s.stackSp - ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8)
  have hEval := evalAtoms_two env sizeAtom .erased (.scalar sz) .erased hSize rfl
  have hRhs : evalRhs m ro env mc (.app `LeanSVM.rawStackAlloc [sizeAtom, .erased]) =
      .val (okVal (.scalar nextSp)) { mc with host := { mc.host with stackSp := nextSp } } := by
    simp only [evalRhs, hEval, hNoDecl]
    let nextMc := mc.host.stackSp - ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8)
    change RhsOut.val (okVal (.scalar nextMc))
      { mc with host := { mc.host with stackSp := nextMc } } = _
    have hEq : nextMc = nextSp := by
      simp only [nextMc, nextSp, hRel.2]
      rfl
    rw [hEq]
  refine ⟨trivial, _, _, step_ok_cases hRhs, rfl, ⟨hRel.1, ?_⟩⟩
  rw [hRel.2]
  rfl

def syscallCode (sym : String) (args : List MonoAtom) (isScalar : Bool)
    (tmp dst st eVar stErr : MonoVar) (kOk kErr : MonoCode) : MonoCode :=
  .letBind tmp (.externCall sym args)
    (.letBind tmp (.ctor 0 [if isScalar then .var tmp else .erased, .erased])
      (.cases tmp [(0, [dst, st], kOk), (1, [eVar, stErr], kErr)] none))

/-- Primitive simulation rule for any host syscall lowered via `.externCall` + `okVal`. -/
theorem sim_syscall {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {Q : α → SvmState → Prop}
    {comp : SolanaM α} {sym : String} {args : List MonoAtom} {isScalar : Bool}
    {xs : List MonoVal} {t : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {tmp dst st eVar stErr : MonoVar} {kOk kErr : MonoCode} {env : MonoEnv}
    (hArgs : evalAtoms env args = some xs) (hSys : sysArgs xs = some t)
    (hSem : ∀ s, P s → match comp s with
      | .ok a s' => Q a s' ∧ ∃ rv : UInt64,
          solanaSyscallSem.call sym t s.mem s.toMeta = some (rv, s'.mem, s'.toMeta) ∧
          s'.stackSp = s.stackSp ∧ R a (if isScalar then .scalar rv else .erased)
      | .err _ _ => False) :
    StepSim m ro P Q
      (fun a env' => ∃ rv mv, R a mv ∧
        env' = (((env.bind tmp (.scalar rv)).bind tmp (okVal mv)).bind dst mv).bind st .erased)
      comp (syscallCode sym args isScalar tmp dst st eVar stErr kOk kErr) kOk env := by
  intro s mc k hRel hP
  have hS := hSem s hP
  cases hComp : comp s with
  | err _ _ =>
    rw [hComp] at hS
    exact False.elim hS
  | ok a s' =>
    rw [hComp] at hS
    rcases hS with ⟨hQ, rv, hCall, hSp, hRep⟩
    have hR1 : evalRhs m ro env mc (.externCall sym args) =
        .val (.scalar rv) { mc with mem := s'.mem, host := s'.toMeta } := by
      simp only [evalRhs, hArgs, hSys, hRel.1, hRel.2, hCall]
    let mc' : MonoMach := { mc with mem := s'.mem, host := s'.toMeta }
    let env1 := env.bind tmp (.scalar rv)
    let mv : MonoVal := if isScalar then .scalar rv else .erased
    have hR2 : evalRhs m ro env1 mc'
        (.ctor 0 [if isScalar then .var tmp else .erased, .erased]) = .val (okVal mv) mc' := by
      cases isScalar
      · rfl
      · simp [evalRhs, evalAtoms, evalAtom, env1, MonoEnv.bind, okVal, mv]
    exact ⟨hQ, _, mc', .step (.letVal hR1) (step_ok_cases hR2),
      ⟨rv, mv, hRep, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ## 4. Concrete Multi-Step Compositional Regression Witness -/

/-- Multi-step `SolanaM` entrypoint: load a `UInt64` at `ptr`, add `42` with overflow check,
    store the sum back to `ptr`, and return `()`. -/
def addConstEntry (ptr : Ptr) : SolanaM Unit :=
  rawLoadU64 ptr >>= fun v =>
  checkedAdd64 v 42 >>= fun sum =>
  rawStoreU64 ptr sum >>= fun _ =>
  pure ()

def addConstBody : MonoCode :=
  let errPass : MonoCode := .letBind 12 (.ctor 1 [.var 10, .erased]) (.ret 12)
  loadCode .u64 (.var 0) 1 2 3 10 11
    (checkedAddCode (.var 2) (.lit (.uint64 42)) 5 6 7 8
      (storeCode .u64 (.var 0) (.var 5) 9 13 14 10 11
        (.letBind 15 (.ctor 0 [.erased, .erased]) (.ret 15)) errPass)) errPass

def addConstMono : MonoProgram := mkProg addConstBody

theorem addConstMono_wf : MonoWF addConstMono :=
  checkMonoProgram_sound addConstMono (by decide)

/-- Non-vacuous compositional regression witness: `addConstEntry`'s `SourceCorrespondenceOn`
    over `RuntimeInputContract` is discharged compositionally using ONLY `sim_bind`, `sim_load`,
    `sim_checkedArithmetic`, `sim_store`, and `sim_pure`. -/
theorem addConstEntry_sourceCorrespondenceOn :
    SourceCorrespondenceOn RuntimeInputContract addConstEntry addConstMono [] := by
  apply SourceSim.to_sourceCorrespondenceOn (R := valRepUnit) (param := 0) (body := addConstBody) rfl
  intro x _ _ _
  refine (sim_bind (sim_load (m := addConstMono) (ro := []) (P := fun _ => True) .u64
      (ptr := x.ptr) (ptrAtom := .var 0) rfl rfl) ?_).weaken (fun _ _ => trivial)
  intro v env1 hEnv1
  subst hEnv1
  refine sim_bind (sim_checkedArithmetic (m := addConstMono) (ro := []) (P := fun _ => True)
      .add (a := v) (b := 42) (aAtom := .var 2) (bAtom := .lit (.uint64 42))
      (vOut := 5) (v1 := 6) (v2 := 16) (v3 := 17) (v4 := 18) (vErr := 7) (vRes := 8)
      rfl rfl (fun _ => ⟨rfl, rfl, by decide, by decide⟩)
      (fun _ h => by cases h) (fun h => by cases h)) ?_
  intro sum env2 ⟨hSum, hPres⟩
  have hPtr2 : evalAtom env2 (.var 0) = some (.scalar x.ptr) := by
    change env2.vars 0 = some (.scalar x.ptr)
    rw [hPres 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
    rfl
  refine sim_bind (sim_store (m := addConstMono) (ro := []) (P := fun _ => True) .u64
      (ptr := x.ptr) (val := sum) (ptrAtom := .var 0) (valAtom := .var 5) rfl hPtr2 hSum) ?_
  intro _ env3 _
  exact sim_pure (a := ()) (aAtom := .erased) (mv := .erased) rfl rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SourceSimulationPrim."

end LeanSVM.Compiler.SourceSimulationPrim
