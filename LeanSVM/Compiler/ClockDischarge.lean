/-
  LeanSVM.Compiler.ClockDischarge (`lean-svm#173`): closes every field of `NamedFrontendTcb` for
  single-declaration programs that allocate entry-frame buffers, fill them with
  `sol_get_clock_sysvar` and load from them.

  One `SafePathW (stackWindow ..)` execution proof (tactic `svm_safe_exec`) gives
  `sourceCorrespondence`, and with the decidable `checkClockTracked` also `monoTrackable`,
  `srcBumpReady` and `boundaryAddrs`.

  Fail-closed restrictions of `checkClockTracked`: no calls to declarations, no join points,
  no `sol_sha256`, and every stack allocation is made at the top of the frame.
-/
import LeanSVM.Compiler.FrontendDischarge

set_option autoImplicit false

namespace LeanSVM.Compiler.ClockDischarge

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerSource LowerSemantics
open EntrypointSemantics LowerCertificate LowerReachEndToEnd ExecutionContract ProgramRefinement
open StrictElfDischargeCursor SourceSimKit SourceSimExec FrontendDischarge LowerReachSafety
open LowerStackAlloc LowerReachAlloc LowerReachClock LowerCursorDisplaced RuntimeFrameSafety

/-! ## 1. Decidable checks -/

local instance : DecidableEq MonoCode := fun a b =>
  decidable_of_iff _ (LowerValue.code_beq a b)

/-- Every alternative of a `cases` node is unreachable code or continues along an edge. -/
def covered (ctx : LowerCtx) (n : LowerNode) (b : MonoCode) : Bool :=
  decide (b = .unreach) || n.succs.any fun j =>
    match ctx.cert.nodes[j]? with
    | some n' => decide (n'.srcCode = b)
    | none => false

/-- The constructor tag a `cases` node relies on: some alternative has no certificate node, because
    lowering knows the scrutinee's tag. -/
def neededTag? (ctx : LowerCtx) (n : LowerNode) : Option (MonoVar × Nat) :=
  match n.srcCode with
  | .cases v alts dflt =>
    if alts.all (fun a => covered ctx n a.2.2) && dflt.all (covered ctx n) then none
    else match n.varMap.lookup v with
      | some (.ctorTag t _) => some (v, t)
      | _ => none
  | _ => none

/-- `n` itself builds the constructor that `n'` relies on. -/
def establishes (n n' : LowerNode) (ctx : LowerCtx) : Bool :=
  match neededTag? ctx n' with
  | none => true
  | some (v, t) =>
    match n.srcCode with
    | .letBind w (.ctor t' _) _ => w == v && t' == t
    | _ => false

/-- `n` builds the constructor tag `t` into `v`. -/
def Builds (n : LowerNode) (v : MonoVar) (t : Nat) : Prop :=
  ∃ args body, n.srcCode = .letBind v (.ctor t args) body

/-- `b` is unreachable code or the source code of a successor of `n` whose tag `n` establishes. -/
def hasSucc (ctx : LowerCtx) (n : LowerNode) (b : MonoCode) : Bool :=
  decide (b = .unreach) || n.succs.any fun j =>
    match ctx.cert.nodes[j]? with
    | some n' => decide (n'.srcCode = b) && establishes n n' ctx
    | none => false

/-- Every `MonoStep` from the code of `n` to reachable code follows a certificate edge. -/
def checkNodeSteps (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .letBind _ (.app fn _) body => (findDecl ctx.source fn).isNone && hasSucc ctx n body
  | .letBind _ (.externCall sym _) body => sym != "sol_sha256" && hasSucc ctx n body
  | .letBind _ _ body => hasSucc ctx n body
  | .cases _ alts dflt =>
    match neededTag? ctx n with
    | none => alts.all (fun a => hasSucc ctx n a.2.2) && dflt.all (hasSucc ctx n)
    | some (_, t) =>
      match alts.find? (fun a => a.1 == t) with
      | some a => hasSucc ctx n a.2.2
      | none => dflt.all (hasSucc ctx n)
  | .jp _ _ _ _ => false
  | .jmp _ _ => false
  | .ret _ => true
  | .unreach => true

/-- The source stack pointer at a node with frontier offset `delta` is within the clock bound. -/
def checkBump (maxBump : Nat) (delta : UInt64) : Bool :=
  let sp := sbpfInitStackSp + delta
  decide (sbpfInitStackSp.toNat - maxBump ≤ sp.toNat ∧ sp.toNat ≤ sbpfInitStackSp.toNat ∧
    sp.toNat % 8 = 0)

/-- A node that allocates does so at the top of the frame and is not a displaced clock buffer. -/
def checkAllocNode (ctx : LowerCtx) (n : LowerNode) (delta : UInt64) : Bool :=
  match n.srcCode with
  | .letBind _ (.app `LeanSVM.rawStackAlloc _) _ => delta == 0 && (displacedClockOff? ctx n).isNone
  | _ => true

/-- The syntactic part of `checkClockTracked`, which `certify` runs first to refuse early. -/
def checkClockShape (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all (checkNodeSteps ctx)

def checkClockTracked (ctx : LowerCtx) (fcert : AllocFrontierCert) (ccert : ClockLayoutCert) : Bool :=
  (match ctx.cert.nodes[ctx.cert.entry]?, findDecl ctx.source ctx.source.entry with
    | some n, some d => decide (n.srcCode = d.body) && (neededTag? ctx n).isNone
    | _, _ => false) &&
  (findDecl ctx.source `LeanSVM.rawStackAlloc).isNone &&
  (List.range ctx.cert.nodes.size).all fun i =>
    match ctx.cert.nodes[i]?, fcert.nodes[i]? with
    | some n, some nf =>
      checkNodeSteps ctx n && checkBump ccert.maxSrcBump nf.delta && checkAllocNode ctx n nf.delta
    | _, _ => false

/-! ## 2. The invariant -/

private theorem star_snoc {m : MonoProgram} {ro : MonoRodata} {a b c : MonoState}
    (hab : MonoStepStar m ro a b) (hbc : MonoStep m ro b c) : MonoStepStar m ro a c := by
  induction hab with
  | refl => exact .step hbc (.refl _)
  | step hs _ ih => exact .step hs (ih hbc)

private theorem succ_of_hasSucc {ctx : LowerCtx} {n : LowerNode} {b : MonoCode}
    (h : hasSucc ctx n b = true) (hb : b ≠ .unreach) :
    ∃ j n', j ∈ n.succs ∧ ctx.cert.nodes[j]? = some n' ∧ n'.srcCode = b ∧
      establishes n n' ctx = true := by
  simp only [hasSucc, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨j, hj, hm⟩
  · exact absurd (of_decide_eq_true h) hb
  · cases hN : ctx.cert.nodes[j]? with
    | none => simp [hN] at hm
    | some n' =>
      simp only [hN, Bool.and_eq_true] at hm
      exact ⟨j, n', hj, hN, of_decide_eq_true hm.1, hm.2⟩

/-- A live entry-frame allocation accounts for any difference from the initial stack pointer. -/
private def Cover (ctx : LowerCtx) (x : Input) (ms : MonoState) (sp : UInt64) : Prop :=
  sp = x.initStackSp ∨
  ∃ (nid : Nat) (nA : LowerNode) (dst : MonoVar) (sizeAtom : MonoAtom) (w : UInt64)
    (rest : List MonoAtom) (body : MonoCode) (env0 : MonoEnv) (k0 : List MonoFrame)
    (mc0 : MonoMach) (s1 : MonoState),
    ctx.cert.nodes[nid]? = some nA ∧
    nA.srcCode = .letBind dst (.app `LeanSVM.rawStackAlloc (sizeAtom :: rest)) body ∧
    evalAtom env0 sizeAtom = some (.scalar w) ∧ displacedClockOff? ctx nA = none ∧
    MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x)
      (.running nA.srcCode env0 k0 mc0) ∧
    MonoStep ctx.source ctx.rodata (.running nA.srcCode env0 k0 mc0) s1 ∧
    MonoStepStar ctx.source ctx.rodata s1 ms ∧ mc0.host.stackSp = x.initStackSp ∧
    sp = mc0.host.stackSp - sourceAlign8 w

/-- The environment carries the tag node `nid` relies on. -/
private def TagOK (ctx : LowerCtx) (nid : Nat) (env : MonoEnv) : Prop :=
  ∀ n v t, ctx.cert.nodes[nid]? = some n → neededTag? ctx n = some (v, t) →
    ∃ fs, env.vars v = some (.ctor t fs)

private def Tracked (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  ∀ code env k mc, ms = .running code env k mc →
    k = [] ∧ (∃ nid, ReachableAllocNode ctx x nid [] ms ∧ TagOK ctx nid env) ∧
      Cover ctx x ms mc.host.stackSp

private theorem Cover.step {ctx : LowerCtx} {x : Input} {a b : MonoState} {sp : UInt64}
    (h : Cover ctx x a sp) (hs : MonoStep ctx.source ctx.rodata a b) : Cover ctx x b sp := by
  rcases h with h | ⟨nid, nA, dst, sa, w, rest, body, e0, k0, mc0, s1, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact .inl h
  · exact .inr ⟨nid, nA, dst, sa, w, rest, body, e0, k0, mc0, s1, h1, h2, h3, h4, h5, h6,
      star_snoc h7 hs, h8⟩

private theorem alloc_scalar {ro : MonoRodata} {xs : List MonoVal} {mc mc' : MonoMach}
    {v : MonoVal} (h : evalPrim ro `LeanSVM.rawStackAlloc xs mc = .val v mc') :
    ∃ w rest, xs = .scalar w :: rest := by
  have hMem : evalMemPrim ro `LeanSVM.rawStackAlloc xs mc = .val v mc' := by
    unfold evalPrim at h
    simp only [show scalarBinOps.lookup `LeanSVM.rawStackAlloc = none from by decide,
      show natBinOps.lookup `LeanSVM.rawStackAlloc = none from by decide,
      show scalarUnOps.lookup `LeanSVM.rawStackAlloc = none from by decide,
      show scalarToNatOps.lookup `LeanSVM.rawStackAlloc = none from by decide,
      show natUnOps.lookup `LeanSVM.rawStackAlloc = none from by decide] at h
    split at h
    all_goals first
      | exact h
      | cases h
  unfold evalMemPrim at hMem
  simp only [show loadOps.lookup `LeanSVM.rawStackAlloc = none from by decide,
    show storeOps.lookup `LeanSVM.rawStackAlloc = none from by decide,
    show rodataOps.lookup `LeanSVM.rawStackAlloc = none from by decide, beq_self_eq_true,
    ↓reduceIte] at hMem
  split at hMem
  · rename_i n hr
    unfold rtArgs at hr
    split at hr
    · cases xs with
      | nil => cases hr
      | cons a rest =>
        simp only [List.take_succ_cons, List.take_zero, Option.some.injEq, List.cons.injEq,
          and_true] at hr
        exact ⟨n, rest, by rw [hr]⟩
    · cases hr
  · cases hMem

private theorem selected_all {P : MonoCode → Bool} {env env' : MonoEnv} {v : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode} {b : MonoCode}
    (h : casesTarget env v alts dflt = some (env', b)) (hA : ∀ a ∈ alts, P a.2.2 = true)
    (hD : dflt.all P = true) : P b = true := by
  have hDef : dflt.map (env, ·) = some (env', b) → P b = true := by
    intro h2
    cases dflt with
    | none => cases h2
    | some d =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
      exact h2.2 ▸ hD
  have hFind : ∀ (q : Nat × List MonoVar × MonoCode → Bool) (fs : List MonoVal),
      (match alts.find? q with
        | some (_, ps, body) => (bindAll env ps fs).map (·, body)
        | none => dflt.map (env, ·)) = some (env', b) → P b = true := by
    intro q fs h
    cases hf : alts.find? q with
    | none =>
      rw [hf] at h
      exact hDef h
    | some alt =>
      obtain ⟨t, ps, body⟩ := alt
      rw [hf] at h
      cases hB : bindAll env ps fs with
      | none => simp [hB] at h
      | some e1 =>
        simp only [hB, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact h.2 ▸ hA _ (List.mem_of_find?_eq_some hf)
  unfold casesTarget at h
  cases hV : env.vars v with
  | none => simp [hV] at h
  | some val =>
    rw [hV] at h
    cases val with
    | scalar u => exact hFind _ _ h
    | nat u => exact hFind _ _ h
    | ctor tag fs => exact hFind _ _ h
    | erased => exact hDef h

private theorem node_checks {ctx : LowerCtx} {fcert : AllocFrontierCert} {ccert : ClockLayoutCert}
    (h : checkClockTracked ctx fcert ccert = true) {nid : Nat} {n : LowerNode} {nf}
    (hn : ctx.cert.nodes[nid]? = some n) (hf : fcert.nodes[nid]? = some nf) :
    checkNodeSteps ctx n = true ∧ checkBump ccert.maxSrcBump nf.delta = true ∧
      checkAllocNode ctx n nf.delta = true := by
  simp only [checkClockTracked, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 nid (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hn).1)
  simp only [hn, hf, Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

private theorem tracked_step {rf : LowerRegFacts.RegFactsCert} {layout : FrameLayoutCert}
    {fcert : AllocFrontierCert} {ccert : ClockLayoutCert} {ctx : LowerCtx} {x : Input}
    (hF : checkAllocFrontierWith rf layout fcert ctx = true)
    (hC : checkClockTracked ctx fcert ccert = true) {a b : MonoState}
    (ha : Tracked ctx x a) (hs : MonoStep ctx.source ctx.rodata a b)
    (hb : ∀ e k mc, b ≠ .running .unreach e k mc) : Tracked ctx x b := by
  intro code' env' k' mc' hEq
  subst hEq
  have hne : code' ≠ .unreach := fun h => hb env' k' mc' (h ▸ rfl)
  cases a with
  | halted y => cases hs
  | trapped => cases hs
  | running code env k mc =>
    obtain ⟨rfl, ⟨nid, hr, hTag⟩, hCov⟩ := ha code env k mc rfl
    obtain ⟨n, nf, hn, hcode, hf, hSp, _, _⟩ :=
      reachable_frontier_inv_with hF hr code env [] mc rfl
    obtain ⟨hSteps, _, hAlloc⟩ := node_checks hC hn hf
    have next : ∀ body, hasSucc ctx n body = true → body = code' → [] = k' →
        MonoStep ctx.source ctx.rodata (.running code env [] mc) (.running code' env' [] mc') →
        (∀ v t, Builds n v t → ∃ fs, env'.vars v = some (.ctor t fs)) →
        ∃ nid', ReachableAllocNode ctx x nid' [] (.running code' env' k' mc') ∧ TagOK ctx nid' env' := by
      intro body h hbody hk hstep hNew
      subst hbody hk
      obtain ⟨j, n', hj, hn', hc', hEst⟩ := succ_of_hasSucc h hne
      refine ⟨j, .stepLocal hr hstep hn hj hn' hc', fun m v t hm ht => ?_⟩
      cases hm.symm.trans hn'
      unfold establishes at hEst
      rw [ht] at hEst
      refine hNew v t ?_
      unfold Builds
      cases hC' : n.srcCode with
      | letBind w rhs _ =>
        rw [hC'] at hEst
        cases rhs with
        | ctor t' args =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hEst
          obtain ⟨rfl, rfl⟩ := hEst
          exact ⟨args, _, rfl⟩
        | _ => cases hEst
      | _ =>
        rw [hC'] at hEst
        cases hEst
    cases hs with
    | @letVal v rhs body _ _ _ val _ hv =>
      have hSucc : hasSucc ctx n code' = true := by
        unfold checkNodeSteps at hSteps
        rw [hcode] at hSteps
        cases rhs with
        | app fn args => exact (Bool.and_eq_true _ _ |>.mp hSteps).2
        | externCall sym args => exact (Bool.and_eq_true _ _ |>.mp hSteps).2
        | atom _ => exact hSteps
        | ctor _ _ => exact hSteps
        | proj _ _ => exact hSteps
      refine ⟨rfl, next _ hSucc rfl rfl (.letVal hv) ?_, ?_⟩
      · intro w t ⟨args, body, hw⟩
        obtain ⟨rfl, rfl, rfl⟩ := MonoCode.letBind.inj (hcode.symm.trans hw)
        simp only [evalRhs] at hv
        cases hE : evalAtoms env args with
        | none => simp [hE] at hv
        | some xs =>
          simp only [hE, RhsOut.val.injEq] at hv
          exact ⟨xs, by simp [MonoEnv.bind, ← hv.1]⟩
      by_cases hA : ∃ args, rhs = .app `LeanSVM.rawStackAlloc args
      · obtain ⟨args, rfl⟩ := hA
        have hNo : findDecl ctx.source `LeanSVM.rawStackAlloc = none := by
          simp only [checkClockTracked, Bool.and_eq_true, Option.isNone_iff_eq_none] at hC
          exact hC.1.2
        simp only [evalRhs, hNo] at hv
        cases hE : evalAtoms env args with
        | none => simp [hE] at hv
        | some xs =>
          simp only [hE] at hv
          obtain ⟨w, rest, rfl⟩ := alloc_scalar hv
          have hW := evalPrim_rawStackAlloc_sp hv
          unfold checkAllocNode at hAlloc
          rw [hcode] at hAlloc
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hAlloc
          have h0 : mc.host.stackSp = x.initStackSp := by rw [hSp, hAlloc.1, UInt64.add_zero]
          cases args with
          | nil => simp [evalAtoms] at hE
          | cons sa as =>
            have hsa : evalAtom env sa = some (.scalar w) := by
              simp only [evalAtoms, Bind.bind, Option.bind] at hE
              cases hx : evalAtom env sa with
              | none => simp [hx] at hE
              | some y =>
                cases hxs : evalAtoms env as with
                | none => simp [hx, hxs] at hE
                | some ys =>
                  simp only [hx, hxs, Pure.pure, Option.some.injEq, List.cons.injEq] at hE
                  rw [hE.1]
            refine .inr ⟨nid, n, v, sa, w, as, code', env, [], mc, _, hn, hcode, hsa, hAlloc.2,
              hcode ▸ hr.toMonoStepStar, hcode ▸ .letVal (by simpa only [evalRhs, hNo, hE] using hv),
              .refl _, h0, hW⟩
      · have hSame : mc'.host.stackSp = mc.host.stackSp := evalRhs_nonAlloc_sp (fun args h => hA ⟨args, h⟩) hv
        exact hSame ▸ hCov.step (.letVal hv)
    | @letCall v rhs body _ _ _ _ _ hc =>
      cases rhs with
      | app fn args =>
        obtain ⟨d, hd, _⟩ := evalRhs_call_decl hc
        unfold checkNodeSteps at hSteps
        rw [hcode] at hSteps
        simp [hd] at hSteps
      | externCall sym args =>
        simp only [evalRhs] at hc
        repeat' split at hc
        all_goals cases hc
      | atom _ =>
        simp only [evalRhs] at hc
        split at hc
        all_goals cases hc
      | ctor _ _ =>
        simp only [evalRhs] at hc
        split at hc
        all_goals cases hc
      | proj _ _ =>
        simp only [evalRhs] at hc
        repeat' split at hc
        all_goals cases hc
    | jpDef =>
      unfold checkNodeSteps at hSteps
      rw [hcode] at hSteps
      cases hSteps
    | jmp _ =>
      unfold checkNodeSteps at hSteps
      rw [hcode] at hSteps
      cases hSteps
    | @casesTake v alts dflt _ _ _ _ _ hc =>
      have hSucc : hasSucc ctx n code' = true := by
        unfold checkNodeSteps at hSteps
        rw [hcode] at hSteps
        cases hNT : neededTag? ctx n with
        | none =>
          simp only [hNT, Bool.and_eq_true, List.all_eq_true] at hSteps
          exact selected_all hc hSteps.1 hSteps.2
        | some p =>
          obtain ⟨u, t⟩ := p
          have hu : u = v := by
            unfold neededTag? at hNT
            rw [hcode] at hNT
            simp only at hNT
            split at hNT
            · cases hNT
            · split at hNT
              · exact (Prod.mk.inj (Option.some.inj hNT)).1.symm
              · cases hNT
          subst hu
          obtain ⟨fs, hfs⟩ := hTag n u t hn hNT
          simp only [hNT] at hSteps
          unfold casesTarget at hc
          rw [hfs] at hc
          simp only [selectAlt] at hc
          cases hf' : alts.find? (fun a => a.1 == t) with
          | none =>
            rw [hf'] at hc hSteps
            cases dflt with
            | none => cases hc
            | some d =>
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
              exact hc.2 ▸ hSteps
          | some alt =>
            obtain ⟨t', ps, body⟩ := alt
            rw [hf'] at hc hSteps
            cases hB : bindAll env ps fs with
            | none => simp [hB] at hc
            | some e1 =>
              simp only [hB, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
              exact hc.2 ▸ hSteps
      refine ⟨rfl, next _ hSucc rfl rfl (.casesTake hc) ?_, hCov.step (.casesTake hc)⟩
      intro w t ⟨args, body, hw⟩
      cases hcode.symm.trans hw

private theorem tracked_all {rf : LowerRegFacts.RegFactsCert} {layout : FrameLayoutCert}
    {fcert : AllocFrontierCert} {ccert : ClockLayoutCert} {ctx : LowerCtx} {x : Input}
    {W : MonoState → Ptr → Nat → Prop}
    (hF : checkAllocFrontierWith rf layout fcert ctx = true)
    (hC : checkClockTracked ctx fcert ccert = true) {a b : MonoState}
    (p : SafePathW W ctx.source ctx.rodata a b) (hHalt : ∃ y, b = .halted y) (ha : Tracked ctx x a) :
    ∀ st, MonoStepStar ctx.source ctx.rodata a st → Tracked ctx x st ∧ SafeMonoStateW W st := by
  induction p with
  | refl s =>
    intro st hst
    obtain ⟨y, rfl⟩ := hHalt
    cases hst with
    | refl => exact ⟨ha, safe_halted _⟩
    | step h _ => cases h
  | @cons a b c hSafe hab rest ih =>
    intro st hst
    cases hst with
    | refl => exact ⟨ha, hSafe⟩
    | step h1 h2 =>
      rw [← monoStep_deterministic hab h1] at h2
      have hb : ∀ e k mc, b ≠ .running .unreach e k mc := by
        intro e k mc hEq
        obtain ⟨y, hy⟩ := hHalt
        subst hy hEq
        cases rest with
        | cons _ hstep tail =>
          cases hstep
          cases tail with
          | cons _ h _ => cases h
      exact ih hHalt (tracked_step hF hC ha hab hb) st h2

/-! ## 3. The whole front-end record -/

/-- Every admitted source state, at the initial stack pointer, has a load-safe lowered execution of
    the entry body whose observable outcome is that of the source dispatcher. -/
def ClockEntry (ctx : LowerCtx) (bcert : BoundaryLoadCert) (param : MonoVar) (body : MonoCode)
    (f : Entrypoint) : Prop :=
  ∀ s : SvmState,
    SafePathW (stackWindow ctx bcert) ctx.source ctx.rodata
      (.running body (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) []
        (machOf (setSp s sbpfInitStackSp)))
      (.halted (outOf (f ACC_MEM_LO (setSp s sbpfInitStackSp))))

/-- The source correspondence of a `ClockEntry` program. -/
theorem sourceCorrespondence_of_clockEntry {c : FullCursorReplayCertificate} {f : Entrypoint}
    {param : MonoVar} {body : MonoCode}
    (hSafe : ClockEntry c.lowerReplay.ctx c.cursorBundle.loads param body f)
    (hEntry : findDecl c.lowerReplay.monoProg c.lowerReplay.monoProg.entry =
      some ⟨c.lowerReplay.monoProg.entry, [param], body⟩) :
    SourceCorrespondenceOn (fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
      f c.lowerReplay.monoProg c.lowerReplay.rodata := by
  have hPath : ∀ x s, RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      MonoState.init c.lowerReplay.monoProg x =
        .running body (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) [] (machOf s) ∧
      SafePathW (stackWindow c.lowerReplay.ctx c.cursorBundle.loads) c.lowerReplay.monoProg
        c.lowerReplay.rodata
        (.running body (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) [] (machOf s))
        (.halted (outOf (f ACC_MEM_LO s))) := by
    intro x s hR hSp
    have hM : (⟨x.initMem, x.hostState⟩ : MonoMach) = machOf s := by
      simp only [machOf, MonoMach.mk.injEq]
      exact ⟨hR.inputRep.1, hR.inputRep.2.2⟩
    have hs : setSp s sbpfInitStackSp = s := setSp_self (hR.inputRep.2.1.symm.trans hSp)
    refine ⟨?_, hs ▸ hSafe s⟩
    rw [← hM, ← hR.ptrEq]
    unfold MonoState.init
    rw [hEntry]
    rfl
  have hPtr : ∀ x s, (RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp) →
      MonoHalts c.lowerReplay.monoProg c.lowerReplay.rodata x (outOf (f ACC_MEM_LO s)) := by
    intro x s h
    obtain ⟨hInit, p⟩ := hPath x s h.1 h.2
    unfold MonoHalts
    rw [hInit]
    exact p.toStar
  intro x s _ hP code s' hRun
  refine ⟨_, hPtr x s hP, ?_⟩
  rw [hP.1.ptrEq] at hRun
  unfold SolanaM.runEntry at hRun
  cases hR : f ACC_MEM_LO s with
  | ok u s1 =>
    rw [hR] at hRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRun
    exact OutputRep.of_exact rfl rfl rfl
  | err e s1 =>
    rw [hR] at hRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRun
    exact OutputRep.of_exact rfl rfl rfl

theorem namedFrontendTcb_of_clockEntry {c : FullCursorReplayCertificate} {f : Entrypoint}
    {param : MonoVar} {body : MonoCode}
    (hSafe : ClockEntry c.lowerReplay.ctx c.cursorBundle.loads param body f)
    (hEntry : findDecl c.lowerReplay.monoProg c.lowerReplay.monoProg.entry =
      some ⟨c.lowerReplay.monoProg.entry, [param], body⟩)
    (hC : checkClockTracked c.lowerReplay.ctx c.cursorBundle.alloc c.cursorBundle.clock = true)
    (hSyms : c.cursorBundle.loads.extraSyscallSyms = [])
    (hErr : NeverErr0 (f ACC_MEM_LO)) :
    NamedFrontendTcb c f := by
  have hF : checkAllocFrontierWith c.lowerReplay.regFacts.cert c.cursorBundle.frame
      c.cursorBundle.alloc c.lowerReplay.ctx = true := by
    have hB := c.hCursorBundle
    simp only [checkCursorReplayBundleWith, Bool.and_eq_true] at hB
    exact hB.1.1.1.1.1.2
  have hPath : ∀ x s, RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      MonoState.init c.lowerReplay.monoProg x =
        .running body (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) [] (machOf s) ∧
      SafePathW (stackWindow c.lowerReplay.ctx c.cursorBundle.loads) c.lowerReplay.monoProg
        c.lowerReplay.rodata
        (.running body (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) [] (machOf s))
        (.halted (outOf (f ACC_MEM_LO s))) := by
    intro x s hR hSp
    have hM : (⟨x.initMem, x.hostState⟩ : MonoMach) = machOf s := by
      simp only [machOf, MonoMach.mk.injEq]
      exact ⟨hR.inputRep.1, hR.inputRep.2.2⟩
    have hs : setSp s sbpfInitStackSp = s := setSp_self (hR.inputRep.2.1.symm.trans hSp)
    refine ⟨?_, hs ▸ hSafe s⟩
    rw [← hM, ← hR.ptrEq]
    unfold MonoState.init
    rw [hEntry]
    rfl
  have hAll : ∀ x s, RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
        (MonoState.init c.lowerReplay.monoProg x) st →
        Tracked c.lowerReplay.ctx x st ∧
          SafeMonoStateW (stackWindow c.lowerReplay.ctx c.cursorBundle.loads) st := by
    intro x s hR hSp st hst
    obtain ⟨hInit, p⟩ := hPath x s hR hSp
    rw [hInit] at hst
    refine tracked_all (ccert := c.cursorBundle.clock) hF hC p ⟨_, rfl⟩ ?_ st hst
    intro code env k mc hms
    have hE := hC
    simp only [checkClockTracked, Bool.and_eq_true] at hE
    have hE1 := hE.1.1
    have hEntry' : findDecl c.lowerReplay.ctx.source c.lowerReplay.ctx.source.entry =
        some ⟨c.lowerReplay.monoProg.entry, [param], body⟩ := hEntry
    rw [hEntry'] at hE1
    cases hN : c.lowerReplay.ctx.cert.nodes[c.lowerReplay.ctx.cert.entry]? with
    | none => simp [hN] at hE1
    | some n =>
      simp only [hN, Bool.and_eq_true, Option.isNone_iff_eq_none] at hE1
      have hcode : n.srcCode = body := of_decide_eq_true hE1.1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := MonoState.running.inj hms
      refine ⟨rfl, ⟨_, .init (show MonoState.init c.lowerReplay.ctx.source x = _ from hInit) hN
        hcode hR.inputRep.host_stackSp, fun m v t hm ht => ?_⟩, .inl ?_⟩
      · cases hm.symm.trans hN
        cases hE1.2.symm.trans ht
      · exact hR.inputRep.2.1.symm
  have hSrc := sourceCorrespondence_of_clockEntry hSafe hEntry
  have hBoundary : ∀ x s, RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
        (MonoState.init c.lowerReplay.monoProg x) st →
        BoundaryAddrsInAccountMem c.cursorBundle.loads c.lowerReplay.ctx x st := by
    intro x s hR hSp st hst
    obtain ⟨hT, hS⟩ := hAll x s hR hSp st hst
    refine ⟨fun n hn dst fn args body' env k mc w addr hm hNC hLk hArg => ?_,
      fun n hn dst args body' _ _ _ _ _ _ _ hNC _ => ?_⟩
    · rcases hS.1 dst fn args body' env k mc w addr (hNC ▸ hm) hLk hArg with h | h
      · exact .inl h
      obtain ⟨code, env1, k1, mc1, hms, hLo, hHi, hNodes⟩ := h
      rw [hm] at hms
      obtain ⟨rfl, rfl, rfl, rfl⟩ := MonoState.running.inj hms
      refine .inr ⟨?_, ?_⟩
      · have := List.all_eq_true.mp hNodes n hn
        simpa only [decide_true, Bool.not_true, Bool.false_or] using this
      · obtain ⟨_, _, hCov⟩ := hT _ _ _ _ hm
        have hSz : 0 < memSizeNat w := by
          cases w
          all_goals decide
        rcases hCov with h0 | ⟨nid, nA, d, sa, sz, rest, b, e0, k0, mc0, s1, h1, h2, h3, h4, h5,
          h6, h7, h8, h9⟩
        · rw [h0, hSp] at hLo
          omega
        refine ⟨nid, nA, d, sa, sz, rest, b, e0, k0, mc0, s1, h1, h2, h3, h4, h5, h6, h7, ?_⟩
        have h8' : mc0.host.stackSp = sbpfInitStackSp := h8.trans hSp
        have hle : (sourceAlign8 sz).toNat ≤ mc0.host.stackSp.toNat := by
          apply Decidable.byContradiction
          intro hgt
          have h1' := (sourceAlign8 sz).toNat_lt
          have h2' : mc0.host.stackSp.toNat < (sourceAlign8 sz).toNat := Nat.not_le.mp hgt
          rw [h9, UInt64.toNat_sub] at hLo
          rw [h8'] at hLo h2'
          rw [Nat.mod_eq_of_lt (by omega)] at hLo
          omega
        refine ⟨hle, ?_, ?_⟩
        · rw [← h9]
          exact hLo
        · rw [h8']
          exact hHi
    · have hT' := hC
      simp only [checkClockTracked, Bool.and_eq_true, List.all_eq_true] at hT'
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hn
      have := hT'.2 i (List.mem_range.mpr (by simpa using hi))
      have hN : c.lowerReplay.ctx.cert.nodes[i]? = some n := by
        rw [← Array.getElem?_toList, List.getElem?_eq_getElem hi, hget]
      cases hf : c.cursorBundle.alloc.nodes[i]? with
      | none => simp [hN, hf] at this
      | some nf =>
        simp only [hN, hf, Bool.and_eq_true] at this
        have hSteps := this.1.1
        unfold checkNodeSteps at hSteps
        rw [hNC] at hSteps
        simp at hSteps
  have hTrack : ∀ x s, RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      MonoTrackable c.lowerReplay.ctx x := by
    intro x s hR hSp code env k mc hst
    obtain ⟨hT, _⟩ := hAll x s hR hSp (.running code env k mc) hst
    obtain ⟨rfl, ⟨nid, hr, _⟩, _⟩ := hT code env k mc rfl
    exact ⟨nid, [], hr⟩
  have hBump : ∀ x s, RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
        (MonoState.init c.lowerReplay.monoProg x) st → SrcBumpReady c.cursorBundle.clock x st := by
    intro x s hR hSp st hst code env k mc hms
    subst hms
    obtain ⟨hT, _⟩ := hAll x s hR hSp _ hst
    obtain ⟨rfl, ⟨nid, hr, _⟩, _⟩ := hT code env k mc rfl
    obtain ⟨n, nf, hn, _, hf, hsp, _, _⟩ := reachable_frontier_inv_with hF hr code env [] mc rfl
    have hB := (node_checks hC hn hf).2.1
    simp only [checkBump, decide_eq_true_eq] at hB
    rw [hsp, hSp]
    exact hB
  exact
    { sourceCorrespondence := hSrc.orRefuses
      boundaryAddrs := fun _ => hBoundary
      monoTrackable := fun _ => hTrack
      srcBumpReady := fun _ => hBump
      extraSyscalls := fun _ h => absurd hSyms h
      errNonZero := fun _ s errCode post _ _ h => hErr s errCode post h }

end LeanSVM.Compiler.ClockDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ClockDischarge."
