/- LeanSVM.Compiler.LowerReachAlloc — M13b (`#169` / `lean-svm#74`): node-indexed allocation frontier
   certificate, `reachable_allocationReady`, `reachable_frontier`, & `ReachableFrontierAt` bridge. -/
import LeanSVM.Compiler.LowerReachSafety
import LeanSVM.Compiler.StackHostFree
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.LowerReachAlloc
open LeanSVM LeanSVM.Verify LeanSVM.Compiler Proofs LowerObservation LowerProofs LowerSource LowerSemantics
open LowerCertificate LowerHelperABI LowerScratchObs LowerStackAlloc LowerABIEndToEnd LowerABIEndToEnd.Cursor
open ProgramRefinement ProgramMachine RuntimeFrameSafety LowerReachSafety
attribute [local instance] LowerValue.instDecidableEqMonoCode

/-! ### 1. Static Allocation-Frontier Certificate (`AllocFrontierCert`) -/
/-- Per-node static cursor offset (`mc.host.stackSp = x.initStackSp + delta`) and expected return offset. -/
structure NodeFrontier where
  delta : UInt64
  retDelta? : Option UInt64
  deriving DecidableEq, Repr
structure AllocFrontierCert where
  nodes : Array NodeFrontier
  constU64 : List (Nat × MonoVar × UInt64) := []
  deriving DecidableEq, Repr
def nodeConsts (fcert : AllocFrontierCert) (nid : Nat) : List (MonoVar × UInt64) :=
  fcert.constU64.filterMap fun t => if t.1 == nid then some (t.2.1, t.2.2) else none
def allocArgU64? (fcert : AllocFrontierCert) (nid : Nat) : List MonoAtom → Option UInt64
  | .lit (.uint64 w) :: _ => some w
  | .var v :: _ => (nodeConsts fcert nid).lookup v
  | _ => none
def checkSuccIdxWith (frontAt : Nat → Option NodeFrontier) (succs : List Nat) (p : Nat → NodeFrontier → Bool) : Bool :=
  succs.all fun j => match frontAt j with | some nf' => p j nf' | none => false
def checkSuccIdx (fcert : AllocFrontierCert) (succs : List Nat) (p : Nat → NodeFrontier → Bool) : Bool :=
  checkSuccIdxWith (fcert.nodes[·]?) succs p
def constOkAfterBind (dst : MonoVar) (val? : Option UInt64) (prev next : List (MonoVar × UInt64)) : Bool :=
  next.all fun p =>
    (match val? with | some w => p.1 == dst && p.2 == w | none => false) ||
    (p.1 != dst && prev.contains p)
/-- `checkNodeFrontier` with the lookups of other nodes as functions: the certificate reads them
through a tree, since in the kernel `nodes[j]?` walks a list. -/
def checkNodeFrontierWith (nodeAt : Nat → Option LowerNode) (frontAt : Nat → Option NodeFrontier)
    (layout : FrameLayoutCert) (fcert : AllocFrontierCert)
    (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx) (nid : Nat) (n : LowerNode) (nf : NodeFrontier) : Bool :=
  let siteOk := match nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n, n.callDepth? with
    | some site, some d => !checkStackAllocNodeCert rf ctx n || (decide (d ≤ layout.maxDepth) &&
        (nf.delta == UInt64.ofNat (4096 * d) + signExt16 site.off + UInt64.ofNat (align8 site.bytes)))
    | _, _ => true
  let cs := nodeConsts fcert nid
  let sameSucc (cOk : List (MonoVar × UInt64) → Bool) := checkSuccIdxWith frontAt n.succs fun j nf' =>
    nf'.delta == nf.delta && nf'.retDelta? == nf.retDelta? && cOk (nodeConsts fcert j)
  let stepOk := match n.srcCode with
    | .letBind dst (.app fn args) body => match findDecl ctx.source fn with
      | some d => n.succs.all fun cid => match nodeAt cid, frontAt cid with
        | some nc, some fc => nc.srcCode != d.body || (fc.delta == nf.delta &&
            (nodeConsts fcert cid).isEmpty &&
            n.succs.all fun rid => match nodeAt rid, frontAt rid with
              | some nr, some fr => nr.srcCode != body ||
                  (fc.retDelta? == some fr.delta && fr.retDelta? == nf.retDelta? &&
                    (nodeConsts fcert rid).isEmpty)
              | _, _ => false)
        | _, _ => false
      | none => if fn == `LeanSVM.rawStackAlloc then match allocArgU64? fcert nid args with
          | some w =>
            checkSuccIdxWith frontAt n.succs fun j nf' =>
              nf'.delta == nf.delta - sourceAlign8 w && nf'.retDelta? == nf.retDelta? &&
                constOkAfterBind dst none cs (nodeConsts fcert j)
          | none => false
        else sameSucc (constOkAfterBind dst none cs)
    | .letBind dst (.atom (.lit (.uint64 w))) _ => sameSucc (constOkAfterBind dst (some w) cs)
    | .letBind dst _ _ => sameSucc (constOkAfterBind dst none cs)
    | .jp _ _ _ _ => sameSucc (fun next => next.all fun p => cs.contains p)
    | .jmp _ _ => sameSucc List.isEmpty
    | .cases _ _ _ => sameSucc List.isEmpty
    | .ret _ => nf.retDelta? == none || nf.retDelta? == some nf.delta
    | .unreach => true
  siteOk && stepOk
def checkNodeFrontier (layout : FrameLayoutCert) (fcert : AllocFrontierCert)
    (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx) (nid : Nat) (n : LowerNode) (nf : NodeFrontier) : Bool :=
  checkNodeFrontierWith (ctx.cert.nodes[·]?) (fcert.nodes[·]?) layout fcert rf ctx nid n nf
/-- The frontier check of the node at index `i`: see `LeanSVM.Compiler.CertChunk`, which checks
    the nodes in pieces. -/
def checkFrontierNode (rf : LowerRegFacts.RegFactsCert) (layout : FrameLayoutCert)
    (fcert : AllocFrontierCert) (ctx : LowerCtx) (i : Nat) : Bool :=
  match ctx.cert.nodes[i]?, fcert.nodes[i]? with
  | some n, some nf => checkNodeFrontier layout fcert rf ctx i n nf
  | _, _ => false

def checkFrontierHead (fcert : AllocFrontierCert) (ctx : LowerCtx) : Bool :=
  (fcert.nodes.size == ctx.cert.nodes.size) &&
  (match fcert.nodes[ctx.cert.entry]? with
    | some fe => fe.delta == 0 && fe.retDelta? == none && (nodeConsts fcert ctx.cert.entry).isEmpty
    | none => false)

def checkAllocFrontierWith (rf : LowerRegFacts.RegFactsCert) (layout : FrameLayoutCert)
    (fcert : AllocFrontierCert) (ctx : LowerCtx) : Bool :=
  checkFrontierHead fcert ctx &&
  (List.range ctx.cert.nodes.size).all (checkFrontierNode rf layout fcert ctx)

def checkAllocFrontier (layout : FrameLayoutCert) (fcert : AllocFrontierCert) (ctx : LowerCtx) : Bool :=
  checkAllocFrontierWith (LowerRegFacts.computeRegFacts ctx.target) layout fcert ctx

/-! ### 2. Small-Step `MonoStep` Stack-Pointer Lemmas -/
theorem evalPrim_rawStackAlloc_sp {ro : MonoRodata} {w : UInt64} {rest : List MonoVal}
    {mc mc' : MonoMach} {v : MonoVal} (h : evalPrim ro `LeanSVM.rawStackAlloc (.scalar w :: rest) mc = .val v mc') :
    mc'.host.stackSp = mc.host.stackSp - sourceAlign8 w := by
  have hMem : evalMemPrim ro `LeanSVM.rawStackAlloc (.scalar w :: rest) mc = .val v mc' := by
    unfold evalPrim at h
    split at h
    all_goals try cases h
    all_goals simpa [show scalarBinOps.lookup `LeanSVM.rawStackAlloc = none from by decide,
      show scalarUnOps.lookup `LeanSVM.rawStackAlloc = none from by decide,
      show scalarToNatOps.lookup `LeanSVM.rawStackAlloc = none from by decide] using h
  unfold evalMemPrim at hMem
  simp only [show loadOps.lookup `LeanSVM.rawStackAlloc = none from by decide,
    show storeOps.lookup `LeanSVM.rawStackAlloc = none from by decide,
    show rodataOps.lookup `LeanSVM.rawStackAlloc = none from by decide, beq_self_eq_true, ↓reduceIte] at hMem
  by_cases hLen : (MonoVal.scalar w :: rest).length = 1 ∨ (MonoVal.scalar w :: rest).length = 2
  · simp only [rtArgs, hLen, ↓reduceIte, List.take_succ_cons, List.take_zero, RhsOut.val.injEq] at hMem
    exact hMem.2 ▸ rfl
  · simp only [rtArgs, hLen, ↓reduceIte] at hMem
    cases hMem
theorem evalRhs_call_decl {m : MonoProgram} {ro : MonoRodata} {e : MonoEnv} {mc : MonoMach}
    {fn : Lean.Name} {args : List MonoAtom} {cb : MonoCode} {e' : MonoEnv}
    (h : evalRhs m ro e mc (.app fn args) = .call cb e') : ∃ d, findDecl m fn = some d ∧ d.body = cb := by
  simp only [evalRhs] at h
  cases hEv : evalAtoms e args with
  | none => simp [hEv] at h
  | some xs =>
    cases hD : findDecl m fn with
    | none =>
      have hP : evalPrim ro fn xs mc ≠ .call cb e' := by
        unfold evalPrim evalMemPrim
        repeat' split
        all_goals intro hBad
        all_goals cases hBad
      exact absurd (by simpa [hEv, hD] using h) hP
    | some d =>
      simp only [hEv, hD] at h
      cases hB : bindAll MonoEnv.empty d.params xs with
      | none => simp [hB] at h
      | some _ => exact ⟨d, rfl, (RhsOut.call.inj (by simpa [hB] using h)).1⟩
theorem evalRhs_nonAlloc_sp {m : MonoProgram} {ro : MonoRodata} {e : MonoEnv}
    {mc mc' : MonoMach} {rhs : MonoRhs} {v : MonoVal}
    (hNot : ∀ args, rhs = .app `LeanSVM.rawStackAlloc args → False)
    (h : evalRhs m ro e mc rhs = .val v mc') : mc'.host.stackSp = mc.host.stackSp := by
  cases rhs with
  | app fn args =>
    have hBeq : (fn == `LeanSVM.rawStackAlloc) = false := beq_false_of_ne (fun hEq => hNot args (hEq ▸ rfl))
    simp only [evalRhs] at h
    repeat' split at h
    all_goals try cases h
    unfold evalPrim at h
    repeat' split at h
    all_goals try (unfold evalMemPrim at h
                   simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at h
                   repeat' split at h)
    all_goals cases h
    all_goals rfl
  | externCall _ _ =>
    simp only [evalRhs] at h
    repeat' split at h
    all_goals cases h
    all_goals exact StackHostFree.call_stackSp (by assumption)
  | atom _ | ctor _ _ | proj _ _ =>
    simp only [evalRhs] at h
    repeat' split at h
    all_goals cases h
    all_goals rfl
/-! ### 3. Node-Indexed Reachability (`ReachableAllocNode`) & `reachable_frontier` -/
/-- Node-indexed reachability along `MonoStep`, tracking active node `nid` and resume stack `rk`. -/
inductive ReachableAllocNode (ctx : LowerCtx) (x : Input) : Nat → List Nat → MonoState → Prop where
  | init {code env mc n} : MonoState.init ctx.source x = .running code env [] mc →
      ctx.cert.nodes[ctx.cert.entry]? = some n → n.srcCode = code → x.hostState.stackSp = x.initStackSp →
      ReachableAllocNode ctx x ctx.cert.entry [] (.running code env [] mc)
  | stepLocal {nid nid' rk code code' env env' k mc mc' n n'} :
      ReachableAllocNode ctx x nid rk (.running code env k mc) →
      MonoStep ctx.source ctx.rodata (.running code env k mc) (.running code' env' k mc') →
      ctx.cert.nodes[nid]? = some n → nid' ∈ n.succs → ctx.cert.nodes[nid']? = some n' → n'.srcCode = code' →
      ReachableAllocNode ctx x nid' rk (.running code' env' k mc')
  | stepCall {nid cid rid rk dst fn args body cb env env' k mc n nc nr} :
      ReachableAllocNode ctx x nid rk (.running (.letBind dst (.app fn args) body) env k mc) →
      evalRhs ctx.source ctx.rodata env mc (.app fn args) = .call cb env' →
      ctx.cert.nodes[nid]? = some n → cid ∈ n.succs → rid ∈ n.succs →
      ctx.cert.nodes[cid]? = some nc → nc.srcCode = cb → ctx.cert.nodes[rid]? = some nr → nr.srcCode = body →
      ReachableAllocNode ctx x cid (rid :: rk) (.running cb env' (.call dst body env :: k) mc)
  | stepRet {nid rid rk v dst body env e0 k mc val nr} :
      ReachableAllocNode ctx x nid (rid :: rk) (.running (.ret v) env (.call dst body e0 :: k) mc) →
      env.vars v = some val → ctx.cert.nodes[rid]? = some nr → nr.srcCode = body →
      ReachableAllocNode ctx x rid rk (.running body (e0.bind dst val) k mc)
theorem ReachableAllocNode.toMonoStepStar {ctx : LowerCtx} {x : Input} {nid : Nat} {rk : List Nat}
    {ms : MonoState} (hr : ReachableAllocNode ctx x nid rk ms) :
    MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) ms := by
  have hT : ∀ {a b c}, MonoStepStar ctx.source ctx.rodata a b →
      MonoStep ctx.source ctx.rodata b c → MonoStepStar ctx.source ctx.rodata a c := fun hab hbc => by
    induction hab with | refl => exact .step hbc (.refl _) | step hs _ ih => exact .step hs (ih hbc)
  induction hr with
  | init hInit _ _ => exact hInit ▸ .refl _ | stepLocal _ hStep _ _ _ _ ih => exact hT ih hStep
  | stepCall _ hCall _ _ _ _ _ _ _ ih => exact hT ih (.letCall hCall)
  | stepRet _ hRet _ _ ih => exact hT ih (.retFrame hRet)
/-- Node-indexed allocation readiness parameterized by an external `RegFactsCert`. -/
def NodeAllocationReadyCert (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx) (x : Input)
    (nid : Nat) (ms : MonoState) : Prop :=
  ∀ code env k mc, ms = .running code env k mc → ∀ n, ctx.cert.nodes[nid]? = some n → n.srcCode = code →
    ∀ site, nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n = some site →
    ∀ d, n.callDepth? = some d → checkStackAllocNodeCert rf ctx n = true →
      mc.host.stackSp = (x.initStackSp + UInt64.ofNat (4096 * d) + signExt16 site.off) +
        UInt64.ofNat (align8 site.bytes)
def NodeReachableFrontierCert (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx) (x : Input) : Prop :=
  ∀ nid rk ms, ReachableAllocNode ctx x nid rk ms → NodeAllocationReadyCert rf ctx x nid ms
/-- Node-indexed allocation readiness (curative for `lean-svm#74`). -/
def NodeAllocationReady (ctx : LowerCtx) (x : Input) (nid : Nat) (ms : MonoState) : Prop :=
  ∀ code env k mc, ms = .running code env k mc → ∀ n, ctx.cert.nodes[nid]? = some n → n.srcCode = code →
    ∀ site, nodeSite? ctx n = some site → ∀ d, n.callDepth? = some d → checkStackAllocNode ctx n = true →
      mc.host.stackSp = (x.initStackSp + UInt64.ofNat (4096 * d) + signExt16 site.off) +
        UInt64.ofNat (align8 site.bytes)
def NodeReachableFrontier (ctx : LowerCtx) (x : Input) : Prop :=
  ∀ nid rk ms, ReachableAllocNode ctx x nid rk ms → NodeAllocationReady ctx x nid ms
private def StackRetInv (fcert : AllocFrontierCert) : Option UInt64 → List Nat → Prop
  | none, [] => True
  | some rd, rid :: rk =>
    ∃ fr, fcert.nodes[rid]? = some fr ∧ fr.delta = rd ∧ (nodeConsts fcert rid).isEmpty = true ∧
      StackRetInv fcert fr.retDelta? rk
  | _, _ => False
private def ConstEnvInv (fcert : AllocFrontierCert) (nid : Nat) (env : MonoEnv) : Prop :=
  ∀ p ∈ nodeConsts fcert nid, env.vars p.1 = some (.scalar p.2)
private theorem list_lookup_mem : ∀ {l : List (MonoVar × UInt64)} {k : MonoVar} {v : UInt64},
    l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hEq
      have hV := Option.some.inj h
      subst hV
      exact (beq_iff_eq.mp hEq) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (list_lookup_mem h)
theorem allocArgU64_evalAtom {fcert : AllocFrontierCert} {nid : Nat} {env : MonoEnv}
    {a : MonoAtom} {rest : List MonoAtom} {w : UInt64}
    (hEnv : ∀ p ∈ nodeConsts fcert nid, env.vars p.1 = some (.scalar p.2))
    (hArg : allocArgU64? fcert nid (a :: rest) = some w) :
    evalAtom env a = some (.scalar w) := by
  cases a with
  | lit l =>
    cases l
    all_goals simp only [allocArgU64?] at hArg
    all_goals try cases hArg
    rfl
  | var v =>
    simp only [allocArgU64?] at hArg
    exact hEnv (v, w) (list_lookup_mem hArg)
  | erased =>
    simp only [allocArgU64?] at hArg
    cases hArg
private theorem constOkAfterBind_sound {dst : MonoVar} {val? : Option UInt64} {v : MonoVal}
    {e0 : MonoEnv} {prev next : List (MonoVar × UInt64)}
    (hOk : constOkAfterBind dst val? prev next = true)
    (hPrev : ∀ p ∈ prev, e0.vars p.1 = some (.scalar p.2))
    (hVal : ∀ w, val? = some w → v = .scalar w) :
    ∀ p ∈ next, (e0.bind dst v).vars p.1 = some (.scalar p.2) := by
  intro p hp
  have hP := List.all_eq_true.mp hOk p hp
  simp only [MonoEnv.bind]
  rcases Bool.or_eq_true _ _ |>.mp hP with hEq | hNe
  · cases val? with
    | none => cases hEq
    | some w =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hEq
      simp only [hEq.1, ↓reduceIte, hVal w rfl, hEq.2]
  · simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq] at hNe
    simp only [hNe.1, ↓reduceIte]
    exact hPrev p hNe.2
private theorem checkAllocFrontierWith_parts {rf : LowerRegFacts.RegFactsCert}
    {layout : FrameLayoutCert} {fcert : AllocFrontierCert} {ctx : LowerCtx}
    (h : checkAllocFrontierWith rf layout fcert ctx = true) :
    fcert.nodes.size = ctx.cert.nodes.size ∧
    (∃ fe, fcert.nodes[ctx.cert.entry]? = some fe ∧ fe.delta = 0 ∧ fe.retDelta? = none ∧
      (nodeConsts fcert ctx.cert.entry).isEmpty = true) ∧
    (∀ (i : Nat) n nf, ctx.cert.nodes[i]? = some n → fcert.nodes[i]? = some nf →
      checkNodeFrontier layout fcert rf ctx i n nf = true) := by
  unfold checkAllocFrontierWith checkFrontierHead at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1.1, ?_, fun i n nf hn hnf => by
    simpa [checkFrontierNode, hn, hnf] using h.2 i (Array.getElem?_eq_some_iff.mp hn).1⟩
  cases hE : fcert.nodes[ctx.cert.entry]? with
  | none => simp [hE] at h
  | some fe =>
    have hFe := h.1.2
    simp only [hE, Bool.and_eq_true, beq_iff_eq] at hFe
    exact ⟨fe, rfl, hFe.1.1, hFe.1.2, hFe.2⟩
private theorem checkAllocFrontier_parts {layout : FrameLayoutCert} {fcert : AllocFrontierCert} {ctx : LowerCtx}
    (h : checkAllocFrontier layout fcert ctx = true) :
    fcert.nodes.size = ctx.cert.nodes.size ∧
    (∃ fe, fcert.nodes[ctx.cert.entry]? = some fe ∧ fe.delta = 0 ∧ fe.retDelta? = none ∧
      (nodeConsts fcert ctx.cert.entry).isEmpty = true) ∧
    (∀ (i : Nat) n nf, ctx.cert.nodes[i]? = some n → fcert.nodes[i]? = some nf →
      checkNodeFrontier layout fcert (LowerRegFacts.computeRegFacts ctx.target) ctx i n nf = true) :=
  checkAllocFrontierWith_parts h
theorem reachable_frontier_inv_with {rf : LowerRegFacts.RegFactsCert}
    {layout : FrameLayoutCert} {fcert : AllocFrontierCert}
    {ctx : LowerCtx} {x : Input} {nid : Nat} {rk : List Nat} {ms : MonoState}
    (hCert : checkAllocFrontierWith rf layout fcert ctx = true) (hr : ReachableAllocNode ctx x nid rk ms) :
    ∀ code env k mc, ms = .running code env k mc →
      ∃ n nf, ctx.cert.nodes[nid]? = some n ∧ n.srcCode = code ∧ fcert.nodes[nid]? = some nf ∧
        mc.host.stackSp = x.initStackSp + nf.delta ∧ StackRetInv fcert nf.retDelta? rk ∧
        ConstEnvInv fcert nid env := by
  obtain ⟨hSz, ⟨fe, hFe, hFeD, hFeR, hFeC⟩, hNodes⟩ := checkAllocFrontierWith_parts hCert
  have hAt : ∀ {s p j nf'}, checkSuccIdx fcert s p = true → j ∈ s → fcert.nodes[j]? = some nf' → p j nf' = true :=
    fun h hj hnf => by simpa [hnf] using List.all_eq_true.mp h _ hj
  have hLk : ∀ {i n}, ctx.cert.nodes[i]? = some n → ∃ nf, fcert.nodes[i]? = some nf := fun {i _} hn =>
    ⟨fcert.nodes[i]'(hSz ▸ (Array.getElem?_eq_some_iff.mp hn).1), Array.getElem?_eq_getElem _⟩
  induction hr with
  | @init _ _ mc _ hInit hN hCode hx =>
    rintro _ _ _ _ ⟨⟩
    have hSp0 : mc.host.stackSp = x.initStackSp := by
      unfold MonoState.init at hInit
      repeat' split at hInit
      all_goals cases hInit
      all_goals exact hx
    exact ⟨_, fe, hN, hCode, hFe, by rw [hSp0, hFeD, UInt64.add_zero], hFeR ▸ trivial,
      fun p hp => by simp [List.isEmpty_iff.mp hFeC] at hp⟩
  | @stepLocal nid0 _ _ _ _ e0 _ _ _ mc1 _ _ _ hStep hN hSucc hN' hCode' ih =>
    rintro _ _ _ _ ⟨⟩
    obtain ⟨_, nf, hN0, hCode0, hNf, hSp, hStack, hEnv⟩ := ih _ _ _ _ rfl
    cases hN.symm.trans hN0
    obtain ⟨nf', hNf'⟩ := hLk hN'
    have hStepOk := ((Bool.and_eq_true _ _).mp (hNodes _ _ _ hN hNf)).2
    simp only [show checkSuccIdxWith (fcert.nodes[·]?) = checkSuccIdx fcert from rfl] at hStepOk
    refine ⟨_, nf', hN', hCode', hNf', ?_⟩
    cases hStep with
    | letVal hRhs =>
      rename_i dst rhs v _
      have hNA : ∀ {val? : Option UInt64}
          (hS : checkSuccIdx fcert _ (fun j nf' => nf'.delta == nf.delta && nf'.retDelta? == nf.retDelta? &&
            constOkAfterBind dst val? (nodeConsts fcert _) (nodeConsts fcert j)) = true),
          (∀ args, rhs = .app `LeanSVM.rawStackAlloc args → False) →
          (∀ w, val? = some w → v = .scalar w) →
          mc1.host.stackSp = x.initStackSp + nf'.delta ∧ StackRetInv fcert nf'.retDelta? _ ∧
            ConstEnvInv fcert _ (e0.bind dst v) := fun hS hNot hVal => by
        have hJ := (Bool.and_eq_true _ _).mp (hAt hS hSucc hNf')
        have hJ1 := (Bool.and_eq_true _ _).mp hJ.1
        exact ⟨by rw [evalRhs_nonAlloc_sp hNot hRhs, hSp, beq_iff_eq.mp hJ1.1],
          (beq_iff_eq.mp hJ1.2) ▸ hStack, constOkAfterBind_sound hJ.2 hEnv hVal⟩
      cases rhs with
      | app fn args =>
        simp only [hCode0] at hStepOk
        cases hDecl : findDecl ctx.source fn with
        | some d =>
          simp only [evalRhs, hDecl] at hRhs
          repeat' split at hRhs
          all_goals cases hRhs
        | none =>
          simp only [hDecl] at hStepOk
          by_cases hFn : fn = `LeanSVM.rawStackAlloc
          · subst hFn
            simp only [beq_self_eq_true, ↓reduceIte] at hStepOk
            cases hArg : allocArgU64? fcert nid0 args with
            | none => simp [hArg] at hStepOk
            | some w =>
              simp only [hArg] at hStepOk
              rcases args with _ | ⟨a0, restArgs⟩
              · cases hArg
              · have hJ := (Bool.and_eq_true _ _).mp (hAt hStepOk hSucc hNf')
                have hJ1 := (Bool.and_eq_true _ _).mp hJ.1
                have hEv0 := allocArgU64_evalAtom hEnv hArg
                simp only [evalRhs, evalAtoms, hEv0, hDecl, Bind.bind, Option.bind, Pure.pure] at hRhs
                cases hRest : evalAtoms e0 restArgs with
                | none => simp [hRest] at hRhs
                | some _ => exact ⟨by rw [evalPrim_rawStackAlloc_sp (by simpa [hRest] using hRhs), hSp,
                    beq_iff_eq.mp hJ1.1, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc],
                  (beq_iff_eq.mp hJ1.2) ▸ hStack, constOkAfterBind_sound hJ.2 hEnv (fun _ h => nomatch h)⟩
          · exact hNA (val? := none) (by simpa [beq_false_of_ne hFn] using hStepOk)
              (fun _ hA => hFn (MonoRhs.app.inj hA).1) (fun _ h => nomatch h)
      | atom a =>
        cases a with
        | lit l =>
          cases l with
          | uint64 w =>
            have hVw : v = .scalar w := by
              simp only [evalRhs, evalAtom, litVal] at hRhs
              cases hRhs
              rfl
            exact hNA (val? := some w) (by simpa [hCode0] using hStepOk) (fun _ hA => nomatch hA)
              (fun _ hEq => Option.some.inj hEq ▸ hVw)
          | uint8 _ | uint16 _ | uint32 _ | nat _ | bool _ | unit =>
            exact hNA (val? := none) (by simpa [hCode0] using hStepOk) (fun _ hA => nomatch hA)
              (fun _ h => nomatch h)
        | var _ | erased =>
          exact hNA (val? := none) (by simpa [hCode0] using hStepOk) (fun _ hA => nomatch hA)
            (fun _ h => nomatch h)
      | ctor _ _ | proj _ _ | externCall _ _ =>
        exact hNA (val? := none) (by simpa [hCode0] using hStepOk) (fun _ hA => nomatch hA)
          (fun _ h => nomatch h)
    | jpDef =>
      have hJ := (Bool.and_eq_true _ _).mp (hAt (by simpa [hCode0] using hStepOk) hSucc hNf')
      have hJ1 := (Bool.and_eq_true _ _).mp hJ.1
      exact ⟨by rw [hSp, beq_iff_eq.mp hJ1.1], (beq_iff_eq.mp hJ1.2) ▸ hStack,
        fun p hp => hEnv p (by simpa [List.contains_eq_mem] using List.all_eq_true.mp hJ.2 p hp)⟩
    | jmp _ | casesTake _ =>
      have hJ := (Bool.and_eq_true _ _).mp (hAt (by simpa [hCode0] using hStepOk) hSucc hNf')
      have hJ1 := (Bool.and_eq_true _ _).mp hJ.1
      exact ⟨by rw [hSp, beq_iff_eq.mp hJ1.1], (beq_iff_eq.mp hJ1.2) ▸ hStack,
        fun p hp => by simp [List.isEmpty_iff.mp hJ.2] at hp⟩
  | stepCall _ hCall hN hCid hRid hNc hCc hNr hCr ih =>
    rintro _ _ _ _ ⟨⟩
    obtain ⟨_, nf, hN0, hCode0, hNf, hSp, hStack, _⟩ := ih _ _ _ _ rfl
    cases hN.symm.trans hN0
    obtain ⟨fc, hFc⟩ := hLk hNc
    obtain ⟨fr, hFr⟩ := hLk hNr
    obtain ⟨d, hDecl, hDb⟩ := evalRhs_call_decl hCall
    have hC := List.all_eq_true.mp (by simpa [hCode0, hDecl] using ((Bool.and_eq_true _ _).mp (hNodes _ _ _ hN hNf)).2)
      _ hCid
    simp only [hNc, hFc, hCc, hDb, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at hC
    have hR := hC.2 _ hRid
    simp only [hNr, hFr, hCr, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hR
    exact ⟨_, fc, hNc, hCc, hFc, by rw [hSp, hC.1.1],
      hR.1.1 ▸ ⟨fr, hFr, rfl, hR.2, hR.1.2 ▸ hStack⟩,
      fun p hp => by simp [List.isEmpty_iff.mp hC.1.2] at hp⟩
  | stepRet _ _ hNr hCr ih =>
    rintro _ _ _ _ ⟨⟩
    obtain ⟨_, nf, hN0, hCode0, hNf, hSp, hStack, _⟩ := ih _ _ _ _ rfl
    have hStepOk := ((Bool.and_eq_true _ _).mp (hNodes _ _ _ hN0 hNf)).2
    simp only [hCode0, Bool.or_eq_true, beq_iff_eq] at hStepOk
    cases hRetD : nf.retDelta? with
    | none => simp [hRetD, StackRetInv] at hStack
    | some rd =>
      rw [hRetD] at hStack hStepOk
      obtain ⟨fr, hFr, hFrD, hFrC, hStack'⟩ := hStack
      exact ⟨_, fr, hNr, hCr, hFr, by rw [hSp, ← Option.some.inj (hStepOk.resolve_left (by simp)), ← hFrD],
        hStack', fun p hp => by simp [List.isEmpty_iff.mp hFrC] at hp⟩

private theorem reachable_frontier_inv {layout : FrameLayoutCert} {fcert : AllocFrontierCert}
    {ctx : LowerCtx} {x : Input} {nid : Nat} {rk : List Nat} {ms : MonoState}
    (hCert : checkAllocFrontier layout fcert ctx = true) (hr : ReachableAllocNode ctx x nid rk ms) :
    ∀ code env k mc, ms = .running code env k mc →
      ∃ n nf, ctx.cert.nodes[nid]? = some n ∧ n.srcCode = code ∧ fcert.nodes[nid]? = some nf ∧
        mc.host.stackSp = x.initStackSp + nf.delta ∧ StackRetInv fcert nf.retDelta? rk ∧
        ConstEnvInv fcert nid env :=
  reachable_frontier_inv_with hCert hr

/-- Exact static frontier delta (`mc.host.stackSp = x.initStackSp + nf.delta`) at any `ReachableAllocNode`,
    parameterized by an external `RegFactsCert`. -/
theorem reachable_frontier_delta_with {rf : LowerRegFacts.RegFactsCert} {layout : FrameLayoutCert}
    {fcert : AllocFrontierCert} {ctx : LowerCtx} {x : Input} {nid : Nat} {rk : List Nat} {ms : MonoState}
    (hCert : checkAllocFrontierWith rf layout fcert ctx = true) (hr : ReachableAllocNode ctx x nid rk ms)
    {code env k mc} (hms : ms = .running code env k mc) :
    ∃ n nf, ctx.cert.nodes[nid]? = some n ∧ n.srcCode = code ∧ fcert.nodes[nid]? = some nf ∧
      mc.host.stackSp = x.initStackSp + nf.delta :=
  let ⟨n, nf, h1, h2, h3, h4, _, _⟩ := reachable_frontier_inv_with hCert hr _ _ _ _ hms
  ⟨n, nf, h1, h2, h3, h4⟩

/-- Exact static frontier delta (`mc.host.stackSp = x.initStackSp + nf.delta`) at any `ReachableAllocNode`. -/
theorem reachable_frontier_delta {layout : FrameLayoutCert} {fcert : AllocFrontierCert}
    {ctx : LowerCtx} {x : Input} {nid : Nat} {rk : List Nat} {ms : MonoState}
    (hCert : checkAllocFrontier layout fcert ctx = true) (hr : ReachableAllocNode ctx x nid rk ms)
    {code env k mc} (hms : ms = .running code env k mc) :
    ∃ n nf, ctx.cert.nodes[nid]? = some n ∧ n.srcCode = code ∧ fcert.nodes[nid]? = some nf ∧
      mc.host.stackSp = x.initStackSp + nf.delta :=
  reachable_frontier_delta_with hCert hr hms

/-- Exact static constant `UInt64` bindings at any `ReachableAllocNode`,
    parameterized by an external `RegFactsCert`. -/
theorem reachable_frontier_constU64_with {rf : LowerRegFacts.RegFactsCert} {layout : FrameLayoutCert}
    {fcert : AllocFrontierCert} {ctx : LowerCtx} {x : Input} {nid : Nat} {rk : List Nat} {ms : MonoState}
    (hCert : checkAllocFrontierWith rf layout fcert ctx = true) (hr : ReachableAllocNode ctx x nid rk ms)
    {code env k mc} (hms : ms = .running code env k mc) :
    ∀ p ∈ nodeConsts fcert nid, env.vars p.1 = some (.scalar p.2) :=
  let ⟨_, _, _, _, _, _, _, hC⟩ := reachable_frontier_inv_with hCert hr _ _ _ _ hms
  hC

/-- Exact static constant `UInt64` bindings at any `ReachableAllocNode`. -/
theorem reachable_frontier_constU64 {layout : FrameLayoutCert} {fcert : AllocFrontierCert}
    {ctx : LowerCtx} {x : Input} {nid : Nat} {rk : List Nat} {ms : MonoState}
    (hCert : checkAllocFrontier layout fcert ctx = true) (hr : ReachableAllocNode ctx x nid rk ms)
    {code env k mc} (hms : ms = .running code env k mc) :
    ∀ p ∈ nodeConsts fcert nid, env.vars p.1 = some (.scalar p.2) :=
  reachable_frontier_constU64_with hCert hr hms
/-! ### 4. Core M13b Theorems: `reachable_frontier`, `reachable_allocationReady`, & Legacy Bridge -/
/-- External-facts `reachable_frontier_with`: discharges `NodeReachableFrontierCert rf` without
    invoking `computeRegFacts`. -/
theorem reachable_frontier_with {rf : LowerRegFacts.RegFactsCert} {layout : FrameLayoutCert}
    {fcert : AllocFrontierCert} {ctx : LowerCtx}
    (hCert : checkAllocFrontierWith rf layout fcert ctx = true) (x : Input) :
    NodeReachableFrontierCert rf ctx x := by
  intro nid rk ms hr code env k mc hms n hn _ site hsite d hd hchk
  obtain ⟨_, nf, hN0, _, hNf, hSp, _, _⟩ := reachable_frontier_inv_with hCert hr code env k mc hms
  cases hn.symm.trans hN0
  have hSiteOk := ((Bool.and_eq_true _ _).mp ((checkAllocFrontierWith_parts hCert).2.2 nid n nf hn hNf)).1
  simp only [hsite, hd, hchk, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSiteOk
  simp only [hSp, hSiteOk.2, UInt64.add_assoc]
/-- M13b core theorem 1 (`reachable_frontier`): universal discharge of the node-indexed frontier
    obligation across helper calls, loops, sequential `stackAlloc`s, and duplicate fragments. -/
theorem reachable_frontier {layout : FrameLayoutCert} {fcert : AllocFrontierCert} {ctx : LowerCtx}
    (hCert : checkAllocFrontier layout fcert ctx = true) (x : Input) : NodeReachableFrontier ctx x :=
  reachable_frontier_with hCert x
private theorem allocBuf_inFrameSlot {sp : Ptr} {maxBytes : Nat} {site : Site} {k : Nat}
    (hMax : maxBytes ≤ 4096) (hLo : -(maxBytes : Int) ≤ site.off.toInt)
    (hHi : site.off.toInt + (align8 site.bytes : Int) ≤ 0) (hk : k < align8 site.bytes) :
    inFrameSlot sp maxBytes (sp + signExt16 site.off + UInt64.ofNat k) := by
  let q := k / 8
  let offQ := Int16.ofInt (site.off.toInt + (8 * q : Int))
  have hA8 : align8 site.bytes = ((site.bytes + 7) / 8) * 8 := rfl
  have hSz : (Int16.size : Int) = 65536 := by decide
  have hOffQ : offQ.toInt = site.off.toInt + (8 * q : Int) :=
    Int16.toInt_ofInt.trans (Int.bmod_eq_of_le (by omega) (by omega))
  have hSE : signExt16 offQ = signExt16 site.off + UInt64.ofNat (8 * q) := by
    rw [signExt16_ofInt, signExt16_ofInt, hOffQ, UInt64.ofInt_add]
    exact congrArg _ (UInt64.toNat_inj.mp (by
      simp only [UInt64.ofInt, UInt64.toNat_ofNat']
      have : (8 * q : Int) % (2 ^ 64 : Int) = ((8 * q) % 2 ^ 64 : Nat) := by omega
      change ((8 * q : Int) % (2 ^ 64 : Int)).toNat % 2 ^ 64 = (8 * q) % 2 ^ 64
      rw [this, Int.toNat_natCast, Nat.mod_mod]))
  refine ⟨offQ, k % 8, by omega, by omega, by omega, ?_⟩
  rw [show k = 8 * q + k % 8 from by omega, UInt64.ofNat_add]
  simp only [hSE, UInt64.add_assoc, show (8 * q + k % 8) % 8 = k % 8 from by omega]
/-- M13b core theorem 2 (`reachable_allocationReady`): dynamic Mono allocation cursor matches
    statically assigned IR frame address, strictly inside `frameSlotRegion layout x` and
    `backendPrivate`, strictly below `ACC_MEM_LO`, and disjoint from all active caller frames. -/
theorem reachable_allocationReady {layout : FrameLayoutCert} {fcert : AllocFrontierCert}
    {ctx : LowerCtx} {x : Input} {nid : Nat} {rk : List Nat} {code env k mc n site d}
    (hLay : checkFrameLayout layout ctx.target = true) (hCert : checkAllocFrontier layout fcert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + layout.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * layout.maxDepth ≤ STACK_MEM_HI.toNat)
    (hr : ReachableAllocNode ctx x nid rk (.running code env k mc))
    (hn : ctx.cert.nodes[nid]? = some n) (_hcode : n.srcCode = code)
    (hsite : nodeSite? ctx n = some site) (hd : n.callDepth? = some d) (hchk : checkStackAllocNode ctx n = true) :
    let spFrame := x.initStackSp + UInt64.ofNat (4096 * d)
    let allocPtr := spFrame + signExt16 site.off
    mc.host.stackSp = allocPtr + UInt64.ofNat (align8 site.bytes) ∧
    mc.host.stackSp - sourceAlign8 (UInt64.ofNat site.bytes) = allocPtr ∧ d ≤ layout.maxDepth ∧
    (∀ i < align8 site.bytes,
      inFrameSlot spFrame layout.maxFrameBytes (allocPtr + UInt64.ofNat i) ∧
      frameSlotRegion layout x (allocPtr + UInt64.ofNat i) ∧ backendPrivate (allocPtr + UInt64.ofNat i) ∧
      (allocPtr + UInt64.ofNat i).toNat < ACC_MEM_LO.toNat ∧
      (∀ d' < d, ∀ alloc' base' total', alloc' ≤ layout.maxFrameBytes → total' ≤ layout.maxFrameBytes →
        ¬ inFrameSlot (x.initStackSp + UInt64.ofNat (4096 * d')) alloc' (allocPtr + UInt64.ofNat i) ∧
        ¬ inFrameSpill (x.initStackSp + UInt64.ofNat (4096 * d')) base' total' (allocPtr + UInt64.ofNat i))) := by
  obtain ⟨_, _, _, _, _, site', f, _, _, _, hsite', hfn, _, hLaySites, _, _, _, _⟩ := checkStackAllocNode_sound hchk
  cases hsite.symm.trans hsite'
  obtain ⟨_, nf, hN0, _, hNf, hSp, _⟩ := reachable_frontier_inv hCert hr code env k mc rfl
  cases hn.symm.trans hN0
  have hSiteOk := ((Bool.and_eq_true _ _).mp ((checkAllocFrontier_parts hCert).2.2 nid n nf hn hNf)).1
  unfold nodeSite? at hsite
  unfold checkStackAllocNode at hchk
  simp only [hsite, hd, hchk, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hSiteOk
  have hFront : mc.host.stackSp = x.initStackSp + UInt64.ofNat (4096 * d) + signExt16 site.off +
      UInt64.ofNat (align8 site.bytes) := by simp only [hSp, hSiteOk.2, UInt64.add_assoc]
  have hFB : f.stackAllocBytes ≤ layout.maxFrameBytes ∧ layout.maxFrameBytes ≤ 4096 := by
    simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hLay
    refine ⟨?_, hLay.1.1.2⟩
    unfold IRLoc.func? at hfn
    cases hLbl : n.irLoc.helperLabel? with
    | none => cases Option.some.inj (by simpa [hLbl] using hfn)
              exact (by simpa [checkFuncLayout] using hLay.1.2 : (_ ∧ _) ∧ _).1.2
    | some _ =>
      have hH := hLay.2 f (List.mem_of_find?_eq_some (by simpa [hLbl, findHelper?] using hfn))
      cases hLook : lookupRank layout.helperRanks f.labelPrefix with
      | none => simp [hLook] at hH
      | some _ => exact (by simpa [hLook, checkFuncLayout] using hH : (_ ∧ _) ∧ _).1.2
  have hObs := frameSlotRegion_sub_observation hFB.2 hSpLo hSpHi
  refine ⟨hFront, by rw [hFront, alignment_word site.bytes hLaySites.size_bound, UInt64.add_sub_cancel],
    hSiteOk.1, fun i hi => ?_⟩
  have hSlotLo : -(f.stackAllocBytes : Int) ≤ site.off.toInt := hLaySites.2.2.1.2.1
  have hInSlot := allocBuf_inFrameSlot (sp := x.initStackSp + UInt64.ofNat (4096 * d)) hFB.2 (by omega)
    hLaySites.2.2.2.1 hi
  exact ⟨hInSlot, ⟨d, hSiteOk.1, hInSlot⟩, hObs.1 _ ⟨d, hSiteOk.1, hInSlot⟩, hObs.2.1 _ ⟨d, hSiteOk.1, hInSlot⟩,
    fun d' hd' alloc' base' total' hA' hT' => hObs.2.2.2.2 hd' hSiteOk.1 (Nat.le_refl _) hA' hT' _ hInSlot⟩
def checkNoCodeAliasWith (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n1 => ctx.cert.nodes.toList.all fun n2 =>
    n1.srcCode != n2.srcCode || match nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n1.irLoc) ctx n1,
      n1.callDepth?, nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n2.irLoc) ctx n2, n2.callDepth? with
      | some s1, some d1, some s2, some d2 =>
        !(checkStackAllocNodeCert rf ctx n1 && checkStackAllocNodeCert rf ctx n2) ||
          ((UInt64.ofNat (4096 * d1) + signExt16 s1.off + UInt64.ofNat (align8 s1.bytes)) ==
            (UInt64.ofNat (4096 * d2) + signExt16 s2.off + UInt64.ofNat (align8 s2.bytes)))
      | _, _, _, _ => true
def checkNoCodeAlias (ctx : LowerCtx) : Bool :=
  checkNoCodeAliasWith (LowerRegFacts.computeRegFacts ctx.target) ctx
def MonoTrackable (ctx : LowerCtx) (x : Input) : Prop :=
  ∀ code env k mc, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x)
    (.running code env k mc) → ∃ nid rk, ReachableAllocNode ctx x nid rk (.running code env k mc)
/-- Bridge to `ReachableFrontierCertAt rf` for externally supplied `RegFactsCert` (zero `computeRegFacts`). -/
theorem reachableFrontierCertAt_of_nodeFrontier {rf : LowerRegFacts.RegFactsCert}
    {layout : FrameLayoutCert} {fcert : AllocFrontierCert}
    {ctx : LowerCtx} {x : Input} (hCert : checkAllocFrontierWith rf layout fcert ctx = true)
    (hNoAlias : checkNoCodeAliasWith rf ctx = true) (hTrack : MonoTrackable ctx x)
    (hSiteNode : ∀ (nid : Nat) n, ctx.cert.nodes[nid]? = some n → ∀ n2 ∈ ctx.cert.nodes.toList, n2.srcCode = n.srcCode →
        (∃ s2 d2, nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n2.irLoc) ctx n2 = some s2 ∧
          n2.callDepth? = some d2 ∧ checkStackAllocNodeCert rf ctx n2 = true) →
        ∃ s1 d1, nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n = some s1 ∧
          n.callDepth? = some d1 ∧ checkStackAllocNodeCert rf ctx n = true) :
    ReachableFrontierCertAt rf ctx x := by
  rintro _ hs code env k mc rfl
  obtain ⟨nid, rk, hr⟩ := hTrack code env k mc hs
  obtain ⟨n1, _, hN1, hC1, _, _, _⟩ := reachable_frontier_inv_with hCert hr code env k mc rfl
  intro n2 hMem2 hC2 s2 hS2 d2 hD2 hChk2
  obtain ⟨s1, d1, hS1, hD1, hChk1⟩ := hSiteNode nid n1 hN1 n2 hMem2 (hC2.trans hC1.symm) ⟨s2, d2, hS2, hD2, hChk2⟩
  have hMem1 := (Array.getElem?_eq_some_iff.mp hN1).2 ▸ Array.getElem_mem_toList (Array.getElem?_eq_some_iff.mp hN1).1
  have hNA := List.all_eq_true.mp (List.all_eq_true.mp hNoAlias n1 hMem1) n2 hMem2
  have hF1 := reachable_frontier_with hCert x nid rk _ hr code env k mc rfl n1 hN1 hC1 s1 hS1 d1 hD1 hChk1
  simp only [hC1.trans hC2.symm, bne_self_eq_false, Bool.false_or, hS1, hD1, hS2, hD2, hChk1, hChk2,
    Bool.and_self, Bool.not_true, beq_iff_eq] at hNA
  simp only [hF1, UInt64.add_assoc, hNA]
/-- Bridge to legacy `LowerABIEndToEnd.Cursor.ReachableFrontierAt` when `checkNoCodeAlias` holds. -/
theorem reachableFrontierAt_of_nodeFrontier {layout : FrameLayoutCert} {fcert : AllocFrontierCert}
    {ctx : LowerCtx} {x : Input} (hCert : checkAllocFrontier layout fcert ctx = true)
    (hNoAlias : checkNoCodeAlias ctx = true) (hTrack : MonoTrackable ctx x)
    (hSiteNode : ∀ (nid : Nat) n, ctx.cert.nodes[nid]? = some n → ∀ n2 ∈ ctx.cert.nodes.toList, n2.srcCode = n.srcCode →
        (∃ s2 d2, nodeSite? ctx n2 = some s2 ∧ n2.callDepth? = some d2 ∧ checkStackAllocNode ctx n2 = true) →
        ∃ s1 d1, nodeSite? ctx n = some s1 ∧ n.callDepth? = some d1 ∧ checkStackAllocNode ctx n = true) :
    ReachableFrontierAt ctx x :=
  reachableFrontierCertAt_of_nodeFrontier hCert hNoAlias hTrack hSiteNode
/-! ### 5. Concrete Non-Vacuous Witness: Repeated `stackAlloc` + Helper Call + `#74` Separation -/
def wAllocCode : MonoCode := .letBind 2 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 16), .erased]) (.jmp 9 [.var 2])
def wHelperBody : MonoCode := .letBind 1 (.atom (.lit (.uint64 0))) (.ret 1)
def wEntryBody : MonoCode := .jp 9 [5] (.ret 5) (.jp 9 [4] (.letBind 3 (.app `wHelper [.var 0]) wAllocCode) wAllocCode)
def wSource : MonoProgram := { entry := `wEntry, decls := [⟨`wEntry, [0], wEntryBody⟩, ⟨`wHelper, [0], wHelperBody⟩] }
def wProg : Program :=
  { entry := ⟨"wEntry", "", true, #[0], #[⟨0, #[], #[.stackAddr 1 (-16), .call (some 2) "wHelper" #[0],
      .stackAddr 3 (-32)], .ret 3⟩], 32, 4⟩,
    helpers := #[⟨"wHelper", "wHelper", false, #[0], #[⟨0, #[], #[.constImm 1 0], .ret 1⟩], 0, 2⟩],
    rodata := ByteArray.empty }
def wLayout : FrameLayoutCert := { maxDepth := 1, maxFrameBytes := 64, entryRank := 1, helperRanks := [("wHelper", 0)] }
def wNodes : Array LowerNode := #[
  ⟨0, wEntryBody, ⟨none, 0, 0⟩, [], [], some 0, .control, [1], .direct none⟩,
  ⟨1, .jp 9 [4] (.letBind 3 (.app `wHelper [.var 0]) wAllocCode) wAllocCode, ⟨none, 0, 0⟩, [], [], some 0, .control,
    [2], .direct none⟩,
  ⟨2, wAllocCode, ⟨none, 0, 0⟩, [], [], some 0, .mem, [3], .direct none⟩,
  ⟨3, .jmp 9 [.var 2], ⟨none, 0, 1⟩, [(2, .ctorTag 0 [.reg 1, .erased])], [], some 0, .control, [4], .direct none⟩,
  ⟨4, .letBind 3 (.app `wHelper [.var 0]) wAllocCode, ⟨none, 0, 1⟩, [], [], some 0, .helperCall, [5, 7], .direct none⟩,
  ⟨5, wHelperBody, ⟨some "wHelper", 0, 0⟩, [], [], some 1, .val, [6], .direct none⟩,
  ⟨6, .ret 1, ⟨some "wHelper", 0, 1⟩, [], [], some 1, .helperRet, [], .direct none⟩,
  ⟨7, wAllocCode, ⟨none, 0, 2⟩, [], [], some 0, .mem, [8], .direct none⟩,
  ⟨8, .jmp 9 [.var 2], ⟨none, 0, 3⟩, [(2, .ctorTag 0 [.reg 3, .erased])], [], some 0, .control, [9], .direct none⟩,
  ⟨9, .ret 5, ⟨none, 0, 3⟩, [], [], some 0, .ret, [], .direct none⟩ ]
def wCtx : LowerCtx := ⟨wSource, [], wProg, ⟨wNodes, 0, #[]⟩⟩
def wFrontierCert : AllocFrontierCert :=
  ⟨#[⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨-16, none⟩, ⟨-16, none⟩,
     ⟨-16, some (-16)⟩, ⟨-16, some (-16)⟩, ⟨-16, none⟩, ⟨-32, none⟩, ⟨-32, none⟩], []⟩
/-- Non-vacuous M13b witness: repeated `rawStackAlloc` (`-16`, `-32`) with identical `srcCode`
    separated by `wHelper`, proving `NodeReachableFrontier`, `reachable_allocationReady` on both
    sites, and failure of legacy `AllocationReady` at node 2 (curing `lean-svm#74`). -/
theorem witness_m13b_repeated_alloc_and_helper (mem : UInt64 → UInt8) (host : Host) :
    let x := LowerReachSafety.witnessInput mem host
    NodeReachableFrontier wCtx x ∧ ∃ env2 mc2 env7 mc7,
      ReachableAllocNode wCtx x 2 [] (.running wAllocCode env2 [] mc2) ∧
      ReachableAllocNode wCtx x 7 [] (.running wAllocCode env7 [] mc7) ∧
      mc2.host.stackSp = x.initStackSp ∧ mc7.host.stackSp = x.initStackSp - 16 ∧
      (∀ i < 16, frameSlotRegion wLayout x (x.initStackSp + signExt16 (-16) + UInt64.ofNat i) ∧
        (x.initStackSp + signExt16 (-16) + UInt64.ofNat i).toNat < ACC_MEM_LO.toNat) ∧
      (∀ i < 16, frameSlotRegion wLayout x (x.initStackSp + signExt16 (-32) + UInt64.ofNat i) ∧
        (x.initStackSp + signExt16 (-32) + UInt64.ofNat i).toNat < ACC_MEM_LO.toNat) ∧
      ¬ AllocationReady wCtx x (.running wAllocCode env2 [] mc2) := by
  let x := LowerReachSafety.witnessInput mem host
  have hCert : checkAllocFrontier wLayout wFrontierCert wCtx = true := by decide
  let sp1 : UInt64 := (STACK_MEM_LO + 4096) - sourceAlign8 16
  let mc1 : MonoMach := ⟨mem, { host with stackSp := sp1 }⟩
  let e1 := (MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)).bindJp 9 [5] (.ret 5)
  let e2 := e1.bindJp 9 [4] (.letBind 3 (.app `wHelper [.var 0]) wAllocCode)
  let e4 : MonoEnv := (⟨e1.vars, e1.jps⟩ : MonoEnv).bind 4 (okVal (.scalar sp1))
  have hr2 : ReachableAllocNode wCtx x 2 [] (.running wAllocCode e2 [] ⟨mem, x.hostState⟩) :=
    .stepLocal (.stepLocal (.init rfl rfl rfl rfl) .jpDef rfl List.mem_cons_self rfl rfl)
      .jpDef rfl List.mem_cons_self rfl rfl
  have hr7 : ReachableAllocNode wCtx x 7 [] (.running wAllocCode (e4.bind 3 (.scalar 0)) [] mc1) :=
    .stepRet (.stepLocal (.stepCall (.stepLocal (.stepLocal hr2 (.letVal rfl) rfl List.mem_cons_self rfl rfl)
      (.jmp rfl) rfl List.mem_cons_self rfl rfl) rfl rfl List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      rfl rfl rfl rfl) (.letVal rfl) rfl List.mem_cons_self rfl rfl) rfl rfl rfl
  have hLo : STACK_MEM_LO.toNat + 64 ≤ (STACK_MEM_LO + 4096).toNat := by decide
  have hHi : (STACK_MEM_LO + 4096).toNat + 4096 * 1 ≤ STACK_MEM_HI.toNat := by decide
  have hR2 := reachable_allocationReady (x := x) (by decide) hCert hLo hHi hr2 rfl rfl
    (show nodeSite? wCtx wNodes[2] = some ⟨16, -16, 1, [], []⟩ from rfl) rfl (by decide)
  have hR7 := reachable_allocationReady (x := x) (by decide) hCert hLo hHi hr7 rfl rfl
    (show nodeSite? wCtx wNodes[7] = some ⟨16, -32, 3, [], []⟩ from rfl) rfl (by decide)
  refine ⟨reachable_frontier hCert x, e2, ⟨mem, x.hostState⟩, e4.bind 3 (.scalar 0), mc1, hr2, hr7,
    rfl, rfl,
    fun i hi => by simpa only [show UInt64.ofNat (4096 * 0) = 0 from rfl, UInt64.add_zero] using
      ⟨(hR2.2.2.2 i hi).2.1, (hR2.2.2.2 i hi).2.2.2.1⟩,
    fun i hi => by simpa only [show UInt64.ofNat (4096 * 0) = 0 from rfl, UInt64.add_zero] using
      ⟨(hR7.2.2.2 i hi).2.1, (hR7.2.2.2 i hi).2.2.2.1⟩,
    fun hBad => (show (STACK_MEM_LO + 4096 : UInt64) ≠
      ((STACK_MEM_LO + 4096) + UInt64.ofNat (4096 * 0) + signExt16 (-32)) + UInt64.ofNat (align8 16)
      from by decide) (hBad wAllocCode e2 [] ⟨mem, x.hostState⟩ rfl wNodes[7]
      (Array.getElem_mem_toList (by decide)) rfl ⟨16, -32, 3, [], []⟩ rfl 0 rfl (by decide))⟩
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReachAlloc."
end LeanSVM.Compiler.LowerReachAlloc
