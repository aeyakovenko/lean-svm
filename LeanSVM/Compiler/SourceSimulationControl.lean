/-
  LeanSVM.Compiler.SourceSimulationControl:
  Control-flow and helper Lean-to-Mono simulation rules (`sim_cases`, `sim_join`,
  `sim_helperCall`, `sim_tailLoop`, `sim_dispatch`) and a concrete 2-opcode dispatch
  regression witness calling a branching helper function whose `SourceCorrespondenceOn`
  is discharged compositionally using only `SourceSim.to_sourceCorrespondenceOn`,
  `sim_dispatch`, `sim_helperCall`, `sim_cases`, and the primitive rules.
-/
import LeanSVM.Compiler.SourceSimulationPrim
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.SourceSimulationControl

open LeanSVM LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.SourceSimulation
open LeanSVM.Compiler.SourceSimulationPrim

/-! ## 1. Pure Let-Binding and Conditional Branching (`sim_cases`) -/

/-- Step a pure `letBind` whose right-hand side evaluates to a value without mutating `mc`. -/
theorem sim_letVal {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {comp : SolanaM α}
    {v : MonoVar} {rhs : MonoRhs} {body : MonoCode} {env : MonoEnv} {x : MonoVal}
    (hRhs : ∀ mc, evalRhs m ro env mc rhs = .val x mc)
    (hBody : SourceSim m ro R P comp body (env.bind v x)) :
    SourceSim m ro R P comp (.letBind v rhs body) env := fun s mc k hRel hP =>
  let ⟨r, env', mv, mc', hStar, hVar, hRep, hRel'⟩ := hBody s mc k hRel hP
  ⟨r, env', mv, mc', .step (.letVal (hRhs mc)) hStar, hVar, hRep, hRel'⟩

/-- Generic `.cases` rule given an explicit `casesTarget` resolution. -/
theorem sim_cases_raw {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {comp : SolanaM α} {scrut : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    {env env' : MonoEnv} {branch : MonoCode}
    (hTarget : casesTarget env scrut alts dflt = some (env', branch))
    (hBranch : SourceSim m ro R P comp branch env') :
    SourceSim m ro R P comp (.cases scrut alts dflt) env := fun s mc k hRel hP =>
  let ⟨r, env'', mv, mc', hStar, hVar, hRep, hRel'⟩ := hBranch s mc k hRel hP
  ⟨r, env'', mv, mc', .step (.casesTake hTarget) hStar, hVar, hRep, hRel'⟩

/-- Simulation rule for branching on a `Bool` condition (`if cond then compT else compF`). -/
theorem sim_cases {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {cond : Bool} {compT compF : SolanaM α}
    {scrut : MonoVar} {kF kT : MonoCode} {dflt : Option MonoCode} {env : MonoEnv}
    (hCond : env.vars scrut = some (.scalar (boolW cond)))
    (hTrue : cond = true → SourceSim m ro R P compT kT env)
    (hFalse : cond = false → SourceSim m ro R P compF kF env) :
    SourceSim m ro R P (if cond then compT else compF)
      (.cases scrut [(0, [], kF), (1, [], kT)] dflt) env := by
  cases cond with
  | false => exact sim_cases_raw (by simp [casesTarget, hCond, boolW, selectAlt, bindAll]) (hFalse rfl)
  | true => exact sim_cases_raw (by simp [casesTarget, hCond, boolW, selectAlt, bindAll]) (hTrue rfl)

/-- Simulation rule for branching on a `UInt8` scrutinee into `.cases`. -/
theorem sim_cases_u8 {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {v : UInt8} {comp : SolanaM α}
    {scrut : MonoVar} {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    {env : MonoEnv} {branch : MonoCode}
    (hVar : env.vars scrut = some (.scalar v.toUInt64))
    (hSel : selectAlt env alts dflt (.scalar v.toUInt64) = some (env, branch))
    (hBranch : SourceSim m ro R P comp branch env) :
    SourceSim m ro R P comp (.cases scrut alts dflt) env :=
  sim_cases_raw (by simp [casesTarget, hVar, hSel]) hBranch

/-- Simulation rule for branching on a `UInt64` scrutinee into `.cases`. -/
theorem sim_cases_u64 {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {v : UInt64} {comp : SolanaM α}
    {scrut : MonoVar} {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    {env : MonoEnv} {branch : MonoCode}
    (hVar : env.vars scrut = some (.scalar v))
    (hSel : selectAlt env alts dflt (.scalar v) = some (env, branch))
    (hBranch : SourceSim m ro R P comp branch env) :
    SourceSim m ro R P comp (.cases scrut alts dflt) env :=
  sim_cases_raw (by simp [casesTarget, hVar, hSel]) hBranch

/-! ## 2. Join Points (`.jp` / `.jmp`) and Shared Continuations (`sim_join`) -/

/-- Introduce a lexical join point `.jp j ps jpBody body`. -/
theorem sim_jp {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {comp : SolanaM α}
    {j : MonoVar} {ps : List MonoVar} {jpBody body : MonoCode} {env : MonoEnv}
    (hBody : SourceSim m ro R P comp body (env.bindJp j ps jpBody)) :
    SourceSim m ro R P comp (.jp j ps jpBody body) env := fun s mc k hRel hP =>
  let ⟨r, env', mv, mc', hStar, hVar, hRep, hRel'⟩ := hBody s mc k hRel hP
  ⟨r, env', mv, mc', .step .jpDef hStar, hVar, hRep, hRel'⟩

/-- Jump to a lexical join point `.jmp j args`. -/
theorem sim_jmp {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {comp : SolanaM α}
    {j : MonoVar} {args : List MonoAtom} {env env' : MonoEnv} {jp : MonoJp} {xs : List MonoVal}
    (hFind : env.findJp j = some jp) (hArgs : evalAtoms env args = some xs)
    (hBind : bindAll ⟨jp.vars, jp.jps⟩ jp.params xs = some env')
    (hJpBody : SourceSim m ro R P comp jp.body env') :
    SourceSim m ro R P comp (.jmp j args) env := fun s mc k hRel hP =>
  let hTarget : jmpTarget env j args = some (env', jp.body) := by
    simp [jmpTarget, hFind, hArgs, hBind]
  let ⟨r, env'', mv, mc', hStar, hVar, hRep, hRel'⟩ := hJpBody s mc k hRel hP
  ⟨r, env'', mv, mc', .step (.jmp hTarget) hStar, hVar, hRep, hRel'⟩

/-- Compositional join-point rule with a shared continuation `cont : α → SolanaM β`:
    prove `jpBody` once against `cont`, then discharge every `.jmp j args` inside `body`. -/
theorem sim_join {m : MonoProgram} {ro : MonoRodata} {α β : Type}
    {R : β → MonoVal → Prop} {P : SvmState → Prop}
    {Q : α → SvmState → Prop} {ArgRel : α → List MonoVal → Prop}
    {comp : SolanaM β} {cont : α → SolanaM β}
    {j : MonoVar} {ps : List MonoVar} {jpBody body : MonoCode} {env : MonoEnv}
    (hJp : ∀ a xs envJp, ArgRel a xs → bindAll env ps xs = some envJp →
      SourceSim m ro R (Q a) (cont a) jpBody envJp)
    (hBody :
      (∀ a xs envJ envJp args, envJ.findJp j = some ⟨ps, jpBody, env.vars, env.jps⟩ →
        evalAtoms envJ args = some xs → bindAll env ps xs = some envJp → ArgRel a xs →
        SourceSim m ro R (Q a) (cont a) (.jmp j args) envJ) →
      SourceSim m ro R P comp body (env.bindJp j ps jpBody)) :
    SourceSim m ro R P comp (.jp j ps jpBody body) env :=
  sim_jp (hBody fun a xs _ envJp _ hF hA hB hR => sim_jmp hF hA hB (hJp a xs envJp hR hB))

/-! ## 3. Helper Function Calls (`sim_helperCall`) -/

/-- Canonical error-propagation code for a `SvmStep.err` branch: re-wrap `eVar` and return. -/
def errPropCode (eVar vRes : MonoVar) : MonoCode :=
  .letBind vRes (.ctor 1 [.var eVar, .erased]) (.ret vRes)

/-- Lowered non-tail call to a `SolanaM` helper function with `SvmStep` ok/err dispatch. -/
def helperCallCode (fn : Lean.Name) (args : List MonoAtom)
    (tmp dst st eVar stErr vRes : MonoVar) (kOk : MonoCode) : MonoCode :=
  .letBind tmp (.app fn args)
    (.cases tmp [(0, [dst, st], kOk), (1, [eVar, stErr], errPropCode eVar vRes)] none)

/-- Tail-call simulation rule for a lowered helper declaration in `m.decls`. -/
theorem sim_helperCall_tail {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {helper : SolanaM α}
    {fn : Lean.Name} {d : MonoDecl} {args : List MonoAtom} {xs : List MonoVal}
    {env envCall : MonoEnv} {tmp : MonoVar}
    (hDecl : findDecl m fn = some d) (hArgs : evalAtoms env args = some xs)
    (hBind : bindAll MonoEnv.empty d.params xs = some envCall)
    (hHelper : SourceSim m ro R P helper d.body envCall) :
    SourceSim m ro R P helper (.letBind tmp (.app fn args) (.ret tmp)) env := by
  intro s mc k hRel hP
  have hCall : evalRhs m ro env mc (.app fn args) = .call d.body envCall := by
    simp [evalRhs, hArgs, hDecl, hBind]
  obtain ⟨r, envH, mv, mc', hStar, hVar, hRep, hRel'⟩ :=
    hHelper s mc (.call tmp (.ret tmp) env :: k) hRel hP
  refine ⟨tmp, env.bind tmp mv, mv, mc', ?_, by simp [MonoEnv.bind], hRep, hRel'⟩
  exact .step (.letCall hCall) (monoStepStar_trans hStar (.step (.retFrame hVar) (.refl _)))

/-- Simulation rule for calling a lowered `SolanaM α` helper function in `m.decls` with
    argument binding, `SvmStep` ok/err dispatch, return continuation `kOk`, and error
    propagation. Produces a `StepSim` that composes directly with `sim_bind`. -/
theorem sim_helperCall {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {Q : α → SvmState → Prop}
    {helper : SolanaM α} {fn : Lean.Name} {d : MonoDecl}
    {args : List MonoAtom} {xs : List MonoVal} {env envCall : MonoEnv}
    {tmp dst st eVar stErr vRes : MonoVar} {kOk : MonoCode}
    (hDecl : findDecl m fn = some d) (hArgs : evalAtoms env args = some xs)
    (hBind : bindAll MonoEnv.empty d.params xs = some envCall) (hNeErr : eVar ≠ stErr)
    (hPost : ∀ s a s', P s → helper s = .ok a s' → Q a s')
    (hHelper : SourceSim m ro R P helper d.body envCall) :
    StepSim m ro P Q
      (fun a env' => ∃ v, R a v ∧
        env' = ((env.bind tmp (okVal v)).bind dst v).bind st .erased)
      helper (helperCallCode fn args tmp dst st eVar stErr vRes kOk) kOk env := by
  intro s mc k hRel hP
  let kBody : MonoCode :=
    .cases tmp [(0, [dst, st], kOk), (1, [eVar, stErr], errPropCode eVar vRes)] none
  have hCall : evalRhs m ro env mc (.app fn args) = .call d.body envCall := by
    simp [evalRhs, hArgs, hDecl, hBind]
  obtain ⟨r, envH, mv, mc', hStar, hVar, hRep, hRel'⟩ :=
    hHelper s mc (.call tmp kBody env :: k) hRel hP
  have hRetStep : MonoStepStar m ro
      (.running (helperCallCode fn args tmp dst st eVar stErr vRes kOk) env k mc)
      (.running kBody (env.bind tmp mv) k mc') :=
    .step (.letCall hCall) (monoStepStar_trans hStar (.step (.retFrame hVar) (.refl _)))
  cases hComp : helper s with
  | ok a s' =>
    rw [hComp] at hRep hRel'
    rcases hRep with ⟨v, hMv, hRv⟩
    subst hMv
    have hCase : casesTarget (env.bind tmp (okVal v)) tmp
        [(0, [dst, st], kOk), (1, [eVar, stErr], errPropCode eVar vRes)] none =
        some (((env.bind tmp (okVal v)).bind dst v).bind st .erased, kOk) := by
      simp [casesTarget, MonoEnv.bind, okVal, selectAlt, bindAll]
    exact ⟨hPost s a s' hP hComp, _, mc',
      monoStepStar_trans hRetStep (.step (.casesTake hCase) (.refl _)), ⟨v, hRv, rfl⟩, hRel'⟩
  | err e s' =>
    rw [hComp] at hRep hRel'
    subst hRep
    let envErr := ((env.bind tmp (errVal e)).bind eVar (.scalar e)).bind stErr .erased
    have hCase : casesTarget (env.bind tmp (errVal e)) tmp
        [(0, [dst, st], kOk), (1, [eVar, stErr], errPropCode eVar vRes)] none =
        some (envErr, errPropCode eVar vRes) := by
      simp [casesTarget, MonoEnv.bind, errVal, selectAlt, bindAll, envErr]
    have hErrRhs : evalRhs m ro envErr mc' (.ctor 1 [.var eVar, .erased]) = .val (errVal e) mc' := by
      simp [evalRhs, evalAtoms, evalAtom, envErr, MonoEnv.bind, hNeErr, errVal]
    refine ⟨vRes, envErr.bind vRes (errVal e), mc',
      monoStepStar_trans hRetStep (.step (.casesTake hCase) (.step (.letVal hErrRhs) (.refl _))),
      by simp [MonoEnv.bind], hRel'⟩

/-! ## 4. Fuel-Bounded Tail-Recursive Loops (`sim_tailLoop`) -/

/-- Canonical fuel-bounded tail-recursive loop in `SolanaM`. -/
def tailLoop {α β : Type} (base : α → SolanaM β) (step : α → SolanaM (Sum α β)) :
    Nat → α → SolanaM β
  | 0, acc => base acc
  | n + 1, acc => step acc >>= fun | .inl acc' => tailLoop base step n acc' | .inr res => pure res

/-- Inductive simulation rule for any fuel-bounded tail-recursive `SolanaM` loop lowered
    as a self-recursive `MonoDecl` in `m.decls`. -/
theorem sim_tailLoop {m : MonoProgram} {ro : MonoRodata} {α β : Type}
    {R : β → MonoVal → Prop} {Inv : Nat → α → SvmState → Prop}
    {loop : Nat → α → SolanaM β} {fn : Lean.Name} {d : MonoDecl} {mkEnv : Nat → α → MonoEnv}
    (hDecl : findDecl m fn = some d)
    (hZero : ∀ acc, SourceSim m ro R (Inv 0 acc) (loop 0 acc) d.body (mkEnv 0 acc))
    (hSucc : ∀ n,
      (∀ acc' envC args xs tmp, evalAtoms envC args = some xs →
        bindAll MonoEnv.empty d.params xs = some (mkEnv n acc') →
        SourceSim m ro R (Inv n acc') (loop n acc')
          (.letBind tmp (.app fn args) (.ret tmp)) envC) →
      ∀ acc, SourceSim m ro R (Inv (n + 1) acc) (loop (n + 1) acc) d.body (mkEnv (n + 1) acc)) :
    ∀ n acc, SourceSim m ro R (Inv n acc) (loop n acc) d.body (mkEnv n acc) := by
  intro n
  induction n with
  | zero => exact hZero
  | succ k ih => exact hSucc k fun acc' _ _ _ _ hA hB => sim_helperCall_tail hDecl hA hB (ih acc')

/-- Call-site wrapper combining `sim_tailLoop` with `sim_helperCall_tail`. -/
theorem sim_tailLoop_call {m : MonoProgram} {ro : MonoRodata} {α β : Type}
    {R : β → MonoVal → Prop} {Inv : Nat → α → SvmState → Prop}
    {loop : Nat → α → SolanaM β} {fn : Lean.Name} {d : MonoDecl} {mkEnv : Nat → α → MonoEnv}
    {n : Nat} {acc : α} {env : MonoEnv} {args : List MonoAtom} {xs : List MonoVal} {tmp : MonoVar}
    (hDecl : findDecl m fn = some d) (hArgs : evalAtoms env args = some xs)
    (hBind : bindAll MonoEnv.empty d.params xs = some (mkEnv n acc))
    (hLoop : ∀ k a, SourceSim m ro R (Inv k a) (loop k a) d.body (mkEnv k a)) :
    SourceSim m ro R (Inv n acc) (loop n acc) (.letBind tmp (.app fn args) (.ret tmp)) env :=
  sim_helperCall_tail hDecl hArgs hBind (hLoop n acc)

/-! ## 5. Opcode Dispatch Table (`sim_dispatch`) -/

/-- Opcode dispatch table routing `op : UInt8` to the first matching handler or `fallback`. -/
def dispatchTable {α : Type} (handlers : List (UInt8 × SolanaM α)) (fallback : SolanaM α)
    (op : UInt8) : SolanaM α :=
  match handlers.find? (fun h => h.1 == op) with
  | some (_, comp) => comp
  | none => fallback

/-- Lowered `.cases` dispatch table on a `UInt8` opcode variable. -/
def dispatchCode (opVar : MonoVar) (branches : List (UInt8 × MonoCode)) (dflt : MonoCode) :
    MonoCode :=
  .cases opVar (branches.map (fun b => (b.1.toNat, [], b.2))) (some dflt)

private theorem uint8_beq_iff_toNat_beq (a b : UInt8) : (a.toNat == b.toNat) = (a == b) := by
  by_cases h : a = b
  · subst h
    simp
  · have hne : a.toNat ≠ b.toNat := fun hEq =>
      h (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hEq))
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem dispatch_select {α : Type} (env : MonoEnv)
    (table : List (UInt8 × SolanaM α × MonoCode))
    (fallback : SolanaM α) (dflt : MonoCode) (op : UInt8) :
    ∃ (comp : SolanaM α) (code : MonoCode),
      dispatchTable (table.map (fun e => (e.1, e.2.1))) fallback op = comp ∧
      selectAlt env (table.map (fun e => (e.1.toNat, ([] : List MonoVar), e.2.2))) (some dflt)
        (.scalar op.toUInt64) = some (env, code) ∧
      ((∃ entry ∈ table, op = entry.1 ∧ comp = entry.2.1 ∧ code = entry.2.2) ∨
       ((∀ entry ∈ table, op ≠ entry.1) ∧ comp = fallback ∧ code = dflt)) := by
  induction table with
  | nil => exact ⟨fallback, dflt, rfl, rfl, Or.inr ⟨(fun _ h => by cases h), rfl, rfl⟩⟩
  | cons hd tl ih =>
    rcases hd with ⟨tag, compH, codeH⟩
    by_cases hEq : tag = op
    · subst hEq
      exact ⟨compH, codeH, by simp [dispatchTable], by simp [selectAlt, bindAll],
        Or.inl ⟨(tag, compH, codeH), .head _, rfl, rfl, rfl⟩⟩
    · have hBeq : (tag == op) = false := beq_false_of_ne hEq
      have hNat : (tag.toNat == op.toUInt64.toNat) = false := by
        rw [UInt8.toNat_toUInt64, uint8_beq_iff_toNat_beq]
        exact hBeq
      obtain ⟨comp, code, hDisp, hSel, hCases⟩ := ih
      refine ⟨comp, code, ?_, ?_, ?_⟩
      · simp only [dispatchTable, List.map_cons, List.find?_cons, hBeq]
        exact hDisp
      · simp only [selectAlt, List.map_cons, List.find?_cons, hNat]
        exact hSel
      rcases hCases with ⟨entry, hMem, hOp, hC, hK⟩ | ⟨hAll, hC, hK⟩
      · exact Or.inl ⟨entry, .tail _ hMem, hOp, hC, hK⟩
      · refine Or.inr ⟨fun entry hMem => ?_, hC, hK⟩
        cases hMem with
        | head => exact Ne.symm hEq
        | tail _ hIn => exact hAll entry hIn

/-- Compositional simulation rule for a `UInt8` opcode dispatch table. -/
theorem sim_dispatch {m : MonoProgram} {ro : MonoRodata} {α : Type}
    {R : α → MonoVal → Prop} {P : SvmState → Prop} {op : UInt8} {opVar : MonoVar}
    {table : List (UInt8 × SolanaM α × MonoCode)}
    {fallback : SolanaM α} {dflt : MonoCode} {env : MonoEnv}
    (hOp : env.vars opVar = some (.scalar op.toUInt64))
    (hBranches : ∀ entry ∈ table, op = entry.1 → SourceSim m ro R P entry.2.1 entry.2.2 env)
    (hFallback : (∀ entry ∈ table, op ≠ entry.1) → SourceSim m ro R P fallback dflt env) :
    SourceSim m ro R P
      (dispatchTable (table.map (fun e => (e.1, e.2.1))) fallback op)
      (dispatchCode opVar (table.map (fun e => (e.1, e.2.2))) dflt) env := by
  obtain ⟨comp, code, hDisp, hSel, hCases⟩ := dispatch_select env table fallback dflt op
  have hMap : (table.map (fun e => (e.1, e.2.2))).map
      (fun b => (b.1.toNat, ([] : List MonoVar), b.2)) =
      table.map (fun e => (e.1.toNat, ([] : List MonoVar), e.2.2)) := by
    simp [List.map_map]
  rw [hDisp]
  unfold dispatchCode
  rw [hMap]
  refine sim_cases_u8 hOp hSel ?_
  rcases hCases with ⟨entry, hMem, hTag, rfl, rfl⟩ | ⟨hNone, rfl, rfl⟩
  · exact hBranches entry hMem hTag
  · exact hFallback hNone

/-! ## 6. Concrete 2-Opcode Dispatch + Branching Helper Regression Witness -/

/-- Branching helper: loads `v : UInt64` at `ptr`, branches on `v ≤ delta` into
    `checkedAdd64` vs `checkedSub64`, and stores the result back at `ptr`. -/
def clampAddHelper (ptr : Ptr) (delta : UInt64) : SolanaM Unit :=
  rawLoadU64 ptr >>= fun v =>
  if decide (v ≤ delta) then
    checkedAdd64 v delta >>= fun res => rawStoreU64 ptr res >>= fun _ => pure ()
  else
    checkedSub64 v delta Err.arithmeticOverflow >>= fun res => rawStoreU64 ptr res >>= fun _ => pure ()

/-- 2-opcode dispatch entrypoint calling `clampAddHelper` with delta `10` (op `0`) or
    `25` (op `1`), failing with `Err.customBase` on any other opcode. -/
def dispatchEntry (ptr : Ptr) : SolanaM Unit :=
  rawLoadU8 ptr >>= fun op =>
  dispatchTable
    [(0, clampAddHelper ptr 10 >>= fun _ => pure ()),
     (1, clampAddHelper ptr 25 >>= fun _ => pure ())]
    (SolanaM.fail Err.customBase) op

def clampAddHelperBody : MonoCode :=
  let errPass := errPropCode 20 22
  let storeAndRet := storeCode .u64 (.var 0) (.var 6) 10 11 12 20 21
    (.letBind 13 (.ctor 0 [.erased, .erased]) (.ret 13)) errPass
  loadCode .u64 (.var 0) 2 3 4 20 21
    (.letBind 5 (.app `UInt64.decLe [.var 3, .var 1])
      (.cases 5
        [(0, [], checkedSubCode (.var 3) (.var 1) Err.arithmeticOverflow 7 6 8 9 storeAndRet),
         (1, [], checkedAddCode (.var 3) (.var 1) 6 7 8 9 storeAndRet)] none)) errPass

def dispatchBody : MonoCode :=
  let retOk := MonoCode.letBind 7 (.ctor 0 [.erased, .erased]) (.ret 7)
  loadCode .u8 (.var 0) 1 2 3 20 21
    (dispatchCode 2
      [(0, helperCallCode `clampAddHelper [.var 0, .lit (.uint64 10)] 4 5 6 20 21 22 retOk),
       (1, helperCallCode `clampAddHelper [.var 0, .lit (.uint64 25)] 4 5 6 20 21 22 retOk)]
      (.letBind 8 (.ctor 1 [.lit (.uint64 Err.customBase), .erased]) (.ret 8))) (errPropCode 20 22)

def dispatchMono : MonoProgram :=
  { entry := `entry
    decls := [{ name := `entry, params := [0], body := dispatchBody },
              { name := `clampAddHelper, params := [0, 1], body := clampAddHelperBody }] }

theorem dispatchMono_wf : MonoWF dispatchMono := checkMonoProgram_sound dispatchMono (by decide)

/-- Compositional simulation of `clampAddHelper` via `sim_bind`, `sim_load`, `sim_letVal`,
    `sim_cases`, `sim_checkedArithmetic`, `sim_store`, and `sim_pure`. -/
theorem clampAddHelper_sim (ptr : Ptr) (delta : UInt64) :
    SourceSim dispatchMono [] valRepUnit (fun _ => True)
      (clampAddHelper ptr delta) clampAddHelperBody
      ((MonoEnv.empty.bind 0 (.scalar ptr)).bind 1 (.scalar delta)) := by
  refine sim_bind (sim_load (m := dispatchMono) (ro := []) (P := fun _ => True) .u64
      (ptr := ptr) (ptrAtom := .var 0) rfl rfl) ?_
  intro v env1 hEnv1
  subst hEnv1
  refine sim_letVal (x := .scalar (boolW (decide (v ≤ delta))))
      (fun mc => eval_u64_decLe (m := dispatchMono) (ro := []) (mc := mc) rfl rfl rfl) ?_
  let envC := (((((MonoEnv.empty.bind 0 (.scalar ptr)).bind 1 (.scalar delta)).bind 2
    (okVal (.scalar v))).bind 3 (.scalar v)).bind 4 .erased).bind 5 (.scalar (boolW (decide (v ≤ delta))))
  let storeAndRet := storeCode .u64 (.var 0) (.var 6) 10 11 12 20 21
    (.letBind 13 (.ctor 0 [.erased, .erased]) (.ret 13)) (errPropCode 20 22)
  have hStore : ∀ (res : UInt64) (env2 : MonoEnv), env2.vars 6 = some (.scalar res) ∧
      (∀ w, w ≠ 6 → w ≠ 7 → w ≠ 16 → w ≠ 17 → w ≠ 18 → env2.vars w = envC.vars w) →
      SourceSim dispatchMono [] valRepUnit (fun _ => True)
        (rawStoreU64 ptr res >>= fun _ => pure ()) storeAndRet env2 := by
    intro res env2 ⟨hRes, hPres⟩
    have hPtr2 : evalAtom env2 (.var 0) = some (.scalar ptr) := by
      change env2.vars 0 = some (.scalar ptr)
      rw [hPres 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
      rfl
    exact sim_bind (sim_store (m := dispatchMono) (ro := []) (P := fun _ => True) .u64
      (ptr := ptr) (val := res) (ptrAtom := .var 0) (valAtom := .var 6) rfl hPtr2 hRes)
      fun _ _ _ => sim_pure (a := ()) (aAtom := .erased) (mv := .erased) rfl rfl
  refine sim_cases (cond := decide (v ≤ delta)) (scrut := 5) rfl ?_ ?_
  · intro _
    exact sim_bind (sim_checkedArithmetic (m := dispatchMono) (ro := []) (P := fun _ => True)
        .add (a := v) (b := delta) (aAtom := .var 3) (bAtom := .var 1)
        (vOut := 6) (v1 := 7) (v2 := 16) (v3 := 17) (v4 := 18) (vErr := 8) (vRes := 9)
        rfl rfl (fun _ => ⟨rfl, rfl, by decide, by decide⟩)
        (fun _ h => by cases h) (fun h => by cases h)) hStore
  · intro _
    exact sim_bind (sim_checkedArithmetic (m := dispatchMono) (ro := []) (P := fun _ => True)
        (.sub Err.arithmeticOverflow) (a := v) (b := delta) (aAtom := .var 3) (bAtom := .var 1)
        (vOut := 6) (v1 := 7) (v2 := 16) (v3 := 17) (v4 := 18) (vErr := 8) (vRes := 9)
        rfl rfl (fun h => by cases h)
        (fun _ _ => ⟨rfl, rfl, by decide, by decide⟩) (fun h => by cases h)) hStore

/-- Non-vacuous compositional regression witness: `dispatchEntry`'s `SourceCorrespondenceOn`
    over `RuntimeInputContract` is discharged compositionally using only
    `SourceSim.to_sourceCorrespondenceOn`, `sim_dispatch`, `sim_helperCall`, `sim_cases`,
    and the primitive rules. -/
theorem dispatchEntry_sourceCorrespondenceOn :
    SourceCorrespondenceOn RuntimeInputContract dispatchEntry dispatchMono [] := by
  apply SourceSim.to_sourceCorrespondenceOn (R := valRepUnit) (param := 0) (body := dispatchBody) rfl
  intro x _ _ _
  refine (sim_bind (sim_load (m := dispatchMono) (ro := []) (P := fun _ => True) .u8
      (ptr := x.ptr) (ptrAtom := .var 0) rfl rfl) ?_).weaken (fun _ _ => trivial)
  intro op env1 hEnv1
  subst hEnv1
  let retOk := MonoCode.letBind 7 (.ctor 0 [.erased, .erased]) (.ret 7)
  let mkBranch (d : UInt64) : MonoCode :=
    helperCallCode `clampAddHelper [.var 0, .lit (.uint64 d)] 4 5 6 20 21 22 retOk
  let tbl : List (UInt8 × SolanaM Unit × MonoCode) :=
    [(0, clampAddHelper x.ptr 10 >>= fun _ => pure (), mkBranch 10),
     (1, clampAddHelper x.ptr 25 >>= fun _ => pure (), mkBranch 25)]
  have hCall : ∀ (d : UInt64),
      SourceSim dispatchMono [] valRepUnit (fun _ => True)
        (clampAddHelper x.ptr d >>= fun _ => pure ()) (mkBranch d)
        ((((MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 1
          (okVal (.scalar op.toUInt64))).bind 2 (.scalar op.toUInt64)).bind 3 .erased) :=
    fun d => sim_bind (sim_helperCall (m := dispatchMono) (ro := []) (R := valRepUnit)
      (P := fun _ => True) (Q := fun _ _ => True)
      (d := ⟨`clampAddHelper, [0, 1], clampAddHelperBody⟩)
      rfl rfl rfl (by decide) (fun _ _ _ _ _ => trivial) (clampAddHelper_sim x.ptr d))
      fun _ _ _ => sim_pure (a := ()) (aAtom := .erased) (mv := .erased) rfl rfl
  refine sim_dispatch (m := dispatchMono) (ro := []) (R := valRepUnit) (P := fun _ => True)
      (op := op) (opVar := 2) (table := tbl) (fallback := SolanaM.fail Err.customBase)
      (dflt := .letBind 8 (.ctor 1 [.lit (.uint64 Err.customBase), .erased]) (.ret 8))
      rfl ?_ (fun _ => sim_fail (code := Err.customBase) (codeAtom := .lit (.uint64 Err.customBase)) rfl)
  intro entry hMem _
  simp only [tbl, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · exact hCall 10
  · exact hCall 25

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SourceSimulationControl."

end LeanSVM.Compiler.SourceSimulationControl
