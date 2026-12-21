/- LeanSVM.Compiler.LowerReachEndToEnd — M13d (`#169` / `lean-svm#76`): boundary load & SHA-slice
   certificate (`BoundaryLoadCert`, `checkBoundaryLoads`, `reachable_boundaryLoadsOutsidePrivate`)
   and unified cursor replay discharge (`CursorReplayBundle`, `cursorConditions_of_replay`). -/
import LeanSVM.Compiler.LowerReachSafety
import LeanSVM.Compiler.LowerReachAlloc
import LeanSVM.Compiler.LowerReachClock
import LeanSVM.Compiler.LowerProgramReplay
import LeanSVM.Verify.CheckedProgramAutoCore
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.LowerReachEndToEnd
open LeanSVM Verify Compiler CompileProofs Proofs LowerObservation LowerProofs LowerSource LowerSemantics
open LowerCertificate LowerHelperABI LowerScratchObs LowerStackAlloc LowerABIEndToEnd LowerCursorDisplaced
open ProgramRefinement ProgramMachine CertifiedAdmissibility RuntimeFrameSafety LowerReachSafety
open LowerReachAlloc LowerReachClock LowerProgramReplay CertifiedProgramAuto CheckedProgramAuto
attribute [local instance] LowerValue.instDecidableEqMonoCode

/-! ### 1. Boundary Load & SHA-Slice Certificate (`BoundaryLoadCert`) -/
/-- Permitted account-memory load/SHA nodes, extra syscall symbols, and live `rawStackAlloc` load/SHA nodes. -/
structure BoundaryLoadCert where
  allowedLoadNodes : List Nat
  allowedShaNodes : List Nat
  extraSyscallSyms : List String := []
  allowedStackLoadNodes : List Nat := []
  allowedStackShaNodes : List Nat := []
  deriving DecidableEq, Repr
def isAutoSafeSyscall (sym : String) : Bool :=
  sym == "sol_log_64_" || sym == "sol_memset_" || sym == "sol_get_clock_sysvar" ||
    sym == "sol_get_rent_sysvar"
def checkBoundaryNode (bcert : BoundaryLoadCert) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .letBind _ (.app fn args) _ => match loadOps.lookup fn with
    | none => true
    | some w =>
      let okAcc := bcert.allowedLoadNodes.contains n.id && match args.head? with
        | some (.lit (.uint64 addr)) => decide (ACC_MEM_LO.toNat ≤ addr.toNat ∧ addr.toNat + memSizeNat w ≤ 2 ^ 64)
        | some _ => true | none => false
      let okStack := bcert.allowedStackLoadNodes.contains n.id && match args.head? with
        | some (.var _) => true
        | _ => false
      okAcc || okStack
  | .letBind _ (.externCall sym args) _ =>
    if isAutoSafeSyscall sym then true
    else if sym == "sol_sha256" then
      (bcert.allowedShaNodes.contains n.id || bcert.allowedStackShaNodes.contains n.id) &&
        (args.length == 3)
    else bcert.extraSyscallSyms.contains sym
  | _ => true
def checkBoundaryLoads (fcert : FrameLayoutCert) (bcert : BoundaryLoadCert) (ctx : LowerCtx) : Bool :=
  decide (fcert.maxFrameBytes ≤ 4096) && ctx.cert.nodes.toList.all (checkBoundaryNode bcert)
/-- Frame-0 ABI call-packing distance spans `[lo, hi)` (`sp - lo .. sp - hi`) for node `n`. -/
def abiNodeSpans (ctx : LowerCtx) (n : LowerNode) : List (Nat × Nat) :=
  if n.callDepth? == some 0 then
    match callSyntax? ctx n, siteMode? ctx n with
    | some call, some m =>
      if bufferSafe ctx n call m then
        (bufferOffsets call m).map fun off =>
          let lo := (-off.toInt).toNat
          (lo, lo - 8)
      else []
    | _, _ => []
  else []
/-- Frame-0 displaced-clock distance span `[lo, hi)` (`sp - lo .. sp - hi`) for node `n`. -/
def clockNodeSpans (ctx : LowerCtx) (n : LowerNode) : List (Nat × Nat) :=
  if n.callDepth? == some 0 then
    match displacedClockOff? ctx n with
    | some off =>
      let lo := (-off.toInt).toNat
      [(lo, lo - 40)]
    | none => []
  else []
/-- Convert a frontier delta `delta ≤ 0` (`delta = 0` or `2^64 - hiDist`) to its distance below `initStackSp`. -/
def nodeDeltaHiDist (delta : UInt64) : Nat :=
  if delta == 0 then 0 else 2 ^ 64 - delta.toNat
/-- Computable check ensuring every non-displaced-clock `rawStackAlloc` block stays within `maxSrcBump`,
    never aliases a displaced-clock node's code, and is disjoint from all frame-0 ABI/clock compiler scratch. -/
def checkStackAllocScratchDisjoint (acert : AllocFrontierCert) (ccert : ClockLayoutCert)
    (ctx : LowerCtx) : Bool :=
  (findDecl ctx.source `LeanSVM.rawStackAlloc).isNone &&
  acert.nodes.size == ctx.cert.nodes.size &&
  (List.range ctx.cert.nodes.size).all fun i =>
    match ctx.cert.nodes[i]?, acert.nodes[i]? with
    | some n, some nf =>
      match n.srcCode with
      | .letBind _ (.app fn args) _ =>
        if fn == `LeanSVM.rawStackAlloc then
          match allocArgU64? acert i args with
          | some w =>
            let hiD := nodeDeltaHiDist nf.delta
            let loD := hiD + (sourceAlign8 w).toNat
            decide (loD ≤ ccert.maxSrcBump) &&
            if (displacedClockOff? ctx n).isSome then
              match args with | .lit (.uint64 40) :: _ => true | _ => false
            else
              ctx.cert.nodes.toList.all (fun nC =>
                !(displacedClockOff? ctx nC).isSome || (n.srcCode != nC.srcCode)) &&
              ctx.cert.nodes.toList.all fun nS =>
                (abiNodeSpans ctx nS ++ clockNodeSpans ctx nS).all fun p =>
                  decide (loD ≤ p.2 ∨ p.1 ≤ hiD)
          | none => false
        else !(displacedClockOff? ctx n).isSome
      | _ => !(displacedClockOff? ctx n).isSome
    | _, _ => false
/-- Half-open byte span `[p, p + n)` lying strictly in observable account/input memory without wrap. -/
def BytesInAccountMem (p : Ptr) (n : Nat) : Prop := ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + n ≤ 2 ^ 64
/-- Half-open byte span `[p, p + n)` enclosed without wrap inside a live user `rawStackAlloc` buffer
    allocated prior to `ms` at a non-displaced-clock node in `ctx`. -/
def BytesInLiveStackAlloc (ctx : LowerCtx) (x : Input) (ms : MonoState) (p : Ptr) (n : Nat) : Prop :=
  ∃ (nid : Nat) (nAlloc : LowerNode) (dst : MonoVar) (sizeAtom : MonoAtom) (w : UInt64)
      (rest : List MonoAtom) (body : MonoCode) (env0 : MonoEnv) (k0 : List MonoFrame)
      (mc0 : MonoMach) (s1 : MonoState),
    ctx.cert.nodes[nid]? = some nAlloc ∧
    nAlloc.srcCode = .letBind dst (.app `LeanSVM.rawStackAlloc (sizeAtom :: rest)) body ∧
    evalAtom env0 sizeAtom = some (.scalar w) ∧
    displacedClockOff? ctx nAlloc = none ∧
    MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x)
      (.running nAlloc.srcCode env0 k0 mc0) ∧
    MonoStep ctx.source ctx.rodata (.running nAlloc.srcCode env0 k0 mc0) s1 ∧
    MonoStepStar ctx.source ctx.rodata s1 ms ∧
    (sourceAlign8 w).toNat ≤ mc0.sp.toNat ∧
    (mc0.sp - sourceAlign8 w).toNat ≤ p.toNat ∧ p.toNat + n ≤ mc0.sp.toNat
/-- Every descriptor word and referenced slice byte of a `sol_sha256` slice vector lies in account memory. -/
def SlicesInAccountMem (s : SvmState) (p : Ptr) : Nat → Prop
  | 0 => True
  | n + 1 => BytesInAccountMem p 8 ∧ BytesInAccountMem (p + 8) 8 ∧
      BytesInAccountMem (s.readU64 p) (s.readU64 (p + 8)).toNat ∧ SlicesInAccountMem s (p + 16) n
/-- Boundary descriptor & slice confinement for `sol_sha256`: account memory or (when authorized) live stack alloc. -/
def SlicesInBoundaryMem (ctx : LowerCtx) (x : Input) (ms : MonoState)
    (allowStack : Bool) (s : SvmState) (p : Ptr) : Nat → Prop
  | 0 => True
  | n + 1 =>
    let bytesOk (q : Ptr) (len : Nat) :=
      BytesInAccountMem q len ∨ (allowStack = true ∧ BytesInLiveStackAlloc ctx x ms q len)
    bytesOk p 8 ∧ bytesOk (p + 8) 8 ∧
    bytesOk (s.readU64 p) (s.readU64 (p + 8)).toNat ∧
    SlicesInBoundaryMem ctx x ms allowStack s (p + 16) n
/-- Source-level boundary confinement for dynamic raw loads and `sol_sha256` slices (account memory OR
    explicitly declared live `rawStackAlloc` buffers). -/
def BoundaryAddrsInAccountMem (bcert : BoundaryLoadCert) (ctx : LowerCtx) (x : Input)
    (ms : MonoState) : Prop :=
  (∀ n ∈ ctx.cert.nodes.toList, ∀ dst fn args body env k mc w addr,
    ms = .running n.srcCode env k mc → n.srcCode = .letBind dst (.app fn args) body →
    loadOps.lookup fn = some w → args.head?.bind (evalAtom env) = some (.scalar addr) →
    BytesInAccountMem addr (memSizeNat w) ∨
      (bcert.allowedStackLoadNodes.contains n.id = true ∧
        BytesInLiveStackAlloc ctx x ms addr (memSizeNat w))) ∧
  (∀ n ∈ ctx.cert.nodes.toList, ∀ dst args body env k mc p cnt out,
    ms = .running n.srcCode env k mc → n.srcCode = .letBind dst (.externCall "sol_sha256" args) body →
    evalAtoms env args = some [.scalar p, .scalar cnt, .scalar out] →
    SlicesInBoundaryMem ctx x ms (bcert.allowedStackShaNodes.contains n.id)
      (SvmState.ofMemMeta mc.mem mc.host) p cnt.toNat)
/-- Optional syscall framing obligation for symbols in `bcert.extraSyscallSyms`. -/
def ExtraSyscallSafe (bcert : BoundaryLoadCert) (region : Ptr → Prop) (ms : MonoState) : Prop :=
  ∀ dst sym args body env k mc xs callArgs rv mem host mem2,
    ms = .running (.letBind dst (.externCall sym args) body) env k mc → sym ∈ bcert.extraSyscallSyms →
    evalAtoms env args = some xs → sysArgs xs = some callArgs → MemAgreeOutside region mc.mem mem2 →
    solanaSyscallSem.call sym callArgs mc.mem mc.host = some (rv, mem, host) →
    ∃ mem', solanaSyscallSem.call sym callArgs mem2 mc.host = some (rv, mem', host) ∧
      MemAgreeOutside region mem mem'
theorem extraSyscallSafe_nil {bcert : BoundaryLoadCert} (hNil : bcert.extraSyscallSyms = [])
    (region : Ptr → Prop) (ms : MonoState) : ExtraSyscallSafe bcert region ms :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hMem => nomatch (hNil ▸ hMem)
private theorem addr_add_toNat_bound {p : Ptr} {i n : Nat} (hNW : p.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    (p + UInt64.ofNat i).toNat = p.toNat + i := by
  have hiMod : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  change (p.toNat + i % 2 ^ 64) % 2 ^ 64 = p.toNat + i
  rw [hiMod]
  exact Nat.mod_eq_of_lt (by omega)
theorem bytesVisible_of_bounds {R : Ptr → Prop} :
    ∀ {n : Nat} {p : Ptr}, p.toNat + n ≤ 2 ^ 64 →
      (∀ i < n, ¬ R (p + UInt64.ofNat i)) → LowerSyscallFraming.BytesVisible R p n
  | 0, _, _, _ => trivial
  | 1, p, _, hVis => ⟨by simpa using hVis 0 (by decide), trivial⟩
  | n + 2, p, hHi, hVis => by
    have h1 : (p + 1).toNat = p.toNat + 1 := addr_add_toNat_bound (i := 1) hHi (by omega)
    refine ⟨by simpa using hVis 0 (by omega), bytesVisible_of_bounds (n := n + 1) (p := p + 1)
      (by omega) fun i hi => ?_⟩
    have hAdd : (p + 1) + UInt64.ofNat i = p + UInt64.ofNat (i + 1) := by
      rw [UInt64.add_assoc]
      exact congrArg (p + ·) (UInt64.toNat_inj.mp (by
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
        have h1M : (1 : UInt64).toNat = 1 := rfl
        rw [h1M, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega))
    rw [hAdd]
    exact hVis (i + 1) (by omega)
theorem wordVisible_of_bounds {R : Ptr → Prop} {p : Ptr}
    (hHi : p.toNat + 8 ≤ 2 ^ 64) (hVis : ∀ i < 8, ¬ R (p + UInt64.ofNat i)) :
    LowerSyscallFraming.WordVisible R p := by
  have h1 : (p + 1).toNat = p.toNat + 1 := addr_add_toNat_bound (i := 1) hHi (by decide)
  have h2 : (p + 2).toNat = p.toNat + 2 := addr_add_toNat_bound (i := 2) hHi (by decide)
  have h3 : (p + 3).toNat = p.toNat + 3 := addr_add_toNat_bound (i := 3) hHi (by decide)
  have h4 : (p + 4).toNat = p.toNat + 4 := addr_add_toNat_bound (i := 4) hHi (by decide)
  have h5 : ((p + 4) + 1).toNat = p.toNat + 5 := by
    rw [show ((p + 4) + 1 : Ptr) = (p + 4) + UInt64.ofNat 1 from rfl,
      addr_add_toNat_bound (n := 4) (by omega) (by decide), h4]
  have h6 : ((p + 4) + 2).toNat = p.toNat + 6 := by
    rw [show ((p + 4) + 2 : Ptr) = (p + 4) + UInt64.ofNat 2 from rfl,
      addr_add_toNat_bound (n := 4) (by omega) (by decide), h4]
  have h7 : ((p + 4) + 3).toNat = p.toNat + 7 := by
    rw [show ((p + 4) + 3 : Ptr) = (p + 4) + UInt64.ofNat 3 from rfl,
      addr_add_toNat_bound (n := 4) (by omega) (by decide), h4]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by simpa using hVis 0 (by decide)
  · exact by simpa using hVis 1 (by decide)
  · exact by simpa using hVis 2 (by decide)
  · exact by simpa using hVis 3 (by decide)
  · exact by simpa using hVis 4 (by decide)
  · rw [show ((p + 4) + 1 : Ptr) = p + UInt64.ofNat 5 from by
      apply UInt64.toNat_inj.mp
      rw [h5, addr_add_toNat_bound hHi (by decide)]]
    exact hVis 5 (by decide)
  · rw [show ((p + 4) + 2 : Ptr) = p + UInt64.ofNat 6 from by
      apply UInt64.toNat_inj.mp
      rw [h6, addr_add_toNat_bound hHi (by decide)]]
    exact hVis 6 (by decide)
  · rw [show ((p + 4) + 3 : Ptr) = p + UInt64.ofNat 7 from by
      apply UInt64.toNat_inj.mp
      rw [h7, addr_add_toNat_bound hHi (by decide)]]
    exact hVis 7 (by decide)
theorem bytesVisible_of_accountMem {R : Ptr → Prop}
    (hVis : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ R a) :
    ∀ {n : Nat} {p : Ptr}, BytesInAccountMem p n → LowerSyscallFraming.BytesVisible R p n :=
  fun hB => bytesVisible_of_bounds hB.2 fun i hi =>
    hVis _ (by
      rw [addr_add_toNat_bound hB.2 hi]
      have := hB.1
      omega)
theorem wordVisible_of_accountMem {R : Ptr → Prop} {p : Ptr}
    (hVis : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ R a) (hB : BytesInAccountMem p 8) :
    LowerSyscallFraming.WordVisible R p :=
  wordVisible_of_bounds hB.2 fun i hi =>
    hVis _ (by
      rw [addr_add_toNat_bound hB.2 hi]
      have := hB.1
      omega)
theorem slicesVisible_of_accountMem {R : Ptr → Prop} {s : SvmState}
    (hVis : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ R a) :
    ∀ {n : Nat} {p : Ptr}, SlicesInAccountMem s p n → LowerSyscallFraming.SlicesVisible R s p n
  | 0, _, _ => trivial
  | _ + 1, _, ⟨hw1, hw2, hdat, hrest⟩ =>
    ⟨wordVisible_of_accountMem hVis hw1, wordVisible_of_accountMem hVis hw2,
     bytesVisible_of_accountMem hVis hdat, slicesVisible_of_accountMem hVis hrest⟩
theorem slicesVisible_of_boundaryMem {ctx : LowerCtx} {x : Input} {ms : MonoState}
    {allowStack : Bool} {R : Ptr → Prop} {s : SvmState}
    (hAccVis : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ R a)
    (hStkVis : allowStack = true → ∀ p n, BytesInLiveStackAlloc ctx x ms p n →
      p.toNat + n ≤ 2 ^ 64 ∧ ∀ i < n, ¬ R (p + UInt64.ofNat i)) :
    ∀ {n : Nat} {p : Ptr}, SlicesInBoundaryMem ctx x ms allowStack s p n →
      LowerSyscallFraming.SlicesVisible R s p n
  | 0, _, _ => trivial
  | _ + 1, _, ⟨hw1, hw2, hdat, hrest⟩ =>
    let wOk {q : Ptr} (hq : BytesInAccountMem q 8 ∨
        (allowStack = true ∧ BytesInLiveStackAlloc ctx x ms q 8)) : LowerSyscallFraming.WordVisible R q :=
      hq.elim (wordVisible_of_accountMem hAccVis) fun h =>
        let hs := hStkVis h.1 q 8 h.2
        wordVisible_of_bounds hs.1 hs.2
    let bOk {q : Ptr} {len : Nat} (hq : BytesInAccountMem q len ∨
        (allowStack = true ∧ BytesInLiveStackAlloc ctx x ms q len)) : LowerSyscallFraming.BytesVisible R q len :=
      hq.elim (bytesVisible_of_accountMem hAccVis) fun h =>
        let hs := hStkVis h.1 q len h.2
        bytesVisible_of_bounds hs.1 hs.2
    ⟨wOk hw1, wOk hw2, bOk hdat, slicesVisible_of_boundaryMem hAccVis hStkVis hrest⟩
private theorem monoStepStar_total {m ro} : ∀ {s₀ s₁ s₂ : MonoState},
    MonoStepStar m ro s₀ s₁ → MonoStepStar m ro s₀ s₂ →
    MonoStepStar m ro s₁ s₂ ∨ MonoStepStar m ro s₂ s₁
  | _, _, _, .refl _, h2 => Or.inl h2
  | _, _, _, h1, .refl _ => Or.inr h1
  | _, _, _, .step h1 r1, .step h2 r2 => by
    have hEq := monoStep_deterministic h1 h2
    subst hEq
    exact monoStepStar_total r1 r2
private theorem alloc_arg_eq_40_of_check {a0 : MonoAtom} {rest : List MonoAtom}
    (h : (match a0 :: rest with | .lit (.uint64 40) :: _ => true | _ => false) = true) :
    a0 = .lit (.uint64 40) := by
  cases a0 with
  | lit v =>
    cases v with
    | uint64 w0 =>
      by_cases hW40 : w0 = 40
      · subst hW40
        rfl
      · exfalso
        have hM : (match MonoAtom.lit (MonoLit.uint64 w0) :: rest with
            | .lit (.uint64 40) :: _ => true | _ => false) = false := by
          split
          · next hEq =>
            cases hEq
            exact absurd rfl hW40
          · rfl
        rw [hM] at h
        exact Bool.false_ne_true h
    | uint8 _ | uint16 _ | uint32 _ | nat _ | bool _ | unit => cases h
  | var _ | erased => cases h

private theorem checkDisjoint_node {acert : AllocFrontierCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} (hDisj : checkStackAllocScratchDisjoint acert ccert ctx = true)
    {i : Nat} {n : LowerNode} {nf : NodeFrontier}
    (hn : ctx.cert.nodes[i]? = some n) (hnf : acert.nodes[i]? = some nf) :
    (findDecl ctx.source `LeanSVM.rawStackAlloc = none) ∧
    (∀ dst fn args body, n.srcCode = .letBind dst (.app fn args) body → fn = `LeanSVM.rawStackAlloc →
      ∃ a0 rest w, args = a0 :: rest ∧ allocArgU64? acert i args = some w ∧
        nodeDeltaHiDist nf.delta + (sourceAlign8 w).toNat ≤ ccert.maxSrcBump ∧
        (if (displacedClockOff? ctx n).isSome then a0 = .lit (.uint64 40) ∧ w = 40
         else (∀ nC ∈ ctx.cert.nodes.toList, (displacedClockOff? ctx nC).isSome → n.srcCode ≠ nC.srcCode) ∧
           ∀ nS ∈ ctx.cert.nodes.toList, ∀ sp ∈ abiNodeSpans ctx nS ++ clockNodeSpans ctx nS,
             nodeDeltaHiDist nf.delta + (sourceAlign8 w).toNat ≤ sp.2 ∨
               sp.1 ≤ nodeDeltaHiDist nf.delta)) ∧
    ((displacedClockOff? ctx n).isSome →
      ∃ dst rest body, n.srcCode = .letBind dst (.app `LeanSVM.rawStackAlloc (.lit (.uint64 40) :: rest)) body) := by
  unfold checkStackAllocScratchDisjoint at hDisj
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hDisj
  obtain ⟨⟨hNoDecl, _⟩, hAll⟩ := hDisj
  have hi := hAll i (Array.getElem?_eq_some_iff.mp hn).1
  simp only [hn, hnf] at hi
  refine ⟨hNoDecl, fun dst fn args body hCode hFn => ?_, fun hClk => ?_⟩
  · rw [hCode, hFn] at hi
    simp only [↓reduceIte] at hi
    cases hArg : allocArgU64? acert i args with
    | none => simp [hArg] at hi
    | some w =>
      simp only [hArg, Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases args with _ | ⟨a0, rest⟩
      · cases hArg
      · refine ⟨a0, rest, w, rfl, rfl, hi.1, ?_⟩
        cases hIs : (displacedClockOff? ctx n).isSome with
        | true =>
          simp only [hIs, ↓reduceIte] at hi
          have hA40 := alloc_arg_eq_40_of_check hi.2
          subst hA40
          simp only [allocArgU64?, Option.some.injEq] at hArg
          exact ⟨rfl, hArg.symm⟩
        | false =>
          simp only [hIs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            List.all_eq_true] at hi
          refine ⟨fun nC hnC hClkC hEq => ?_, fun nS hnS sp hSp => ?_⟩
          · have hC := hi.2.1 nC hnC
            rw [hClkC, Bool.not_true, Bool.false_or, ← hFn, ← hCode, hEq, bne_self_eq_false] at hC
            cases hC
          · exact of_decide_eq_true (hi.2.2 nS hnS sp hSp)
  · cases hC : n.srcCode with
    | letBind dst rhs body =>
      cases rhs with
      | app fn args =>
        by_cases hFn : fn = `LeanSVM.rawStackAlloc
        · subst hFn
          simp only [hC, ↓reduceIte] at hi
          cases hArg : allocArgU64? acert i args with
          | none => simp [hArg] at hi
          | some w =>
            simp only [hArg, hClk, ↓reduceIte, Bool.and_eq_true] at hi
            rcases args with _ | ⟨a0, rest⟩
            · cases hArg
            · have hA40 := alloc_arg_eq_40_of_check hi.2
              subst hA40
              exact ⟨dst, rest, body, rfl⟩
        · simp only [hC, hClk, Bool.not_true] at hi
          split at hi
          · next hEq => exact absurd hEq hFn
          · cases hi
      | _ =>
        simp only [hC, hClk, Bool.not_true] at hi
        cases hi
    | _ =>
      simp only [hC, hClk, Bool.not_true] at hi
      cases hi
private theorem checkAllocFrontierWith_nodes_size {rf : LowerRegFacts.RegFactsCert}
    {layout : FrameLayoutCert} {acert : AllocFrontierCert}
    {ctx : LowerCtx} (h : checkAllocFrontierWith rf layout acert ctx = true) :
    acert.nodes.size = ctx.cert.nodes.size := by
  unfold checkAllocFrontierWith at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1
private theorem step_rawStackAlloc_sp {ctx : LowerCtx} {dst : MonoVar} {sizeAtom : MonoAtom} {w : UInt64}
    {rest : List MonoAtom} {body : MonoCode} {env : MonoEnv} {k : List MonoFrame}
    {mc : MonoMach} {s1 : MonoState} {c1 : MonoCode} {e1 : MonoEnv} {k1 : List MonoFrame}
    {mc1 : MonoMach} (hNoDecl : findDecl ctx.source `LeanSVM.rawStackAlloc = none)
    (hSize : evalAtom env sizeAtom = some (.scalar w))
    (hStep : MonoStep ctx.source ctx.rodata
      (.running (.letBind dst (.app `LeanSVM.rawStackAlloc (sizeAtom :: rest)) body) env k mc) s1)
    (hs1 : s1 = .running c1 e1 k1 mc1) :
    mc1.sp = mc.sp - sourceAlign8 w := by
  subst hs1
  cases hStep with
  | letVal hRhs =>
    simp only [evalRhs, hNoDecl, evalAtoms, hSize, Bind.bind, Option.bind] at hRhs
    cases hEv : evalAtoms env rest with
    | none => simp [hEv] at hRhs
    | some xs =>
      simp only [hEv, Pure.pure] at hRhs
      exact evalPrim_rawStackAlloc_sp hRhs
  | letCall hRhs =>
    obtain ⟨d, hd, _⟩ := evalRhs_call_decl hRhs
    rw [hNoDecl] at hd
    cases hd
private theorem monoStepStar_running_pred {m ro} : ∀ {s1 s2 : MonoState} {c e k mc},
    MonoStep m ro s1 s2 → MonoStepStar m ro s2 (.running c e k mc) →
    ∃ c' e' k' mc', s2 = .running c' e' k' mc'
  | _, _, c, e, k, mc, _, .refl _ => ⟨c, e, k, mc, rfl⟩
  | _, .running c' e' k' mc', _, _, _, _, _, .step _ _ => ⟨c', e', k', mc', rfl⟩
  | _, .halted _, _, _, _, _, _, .step h _ => by cases h
  | _, .trapped, _, _, _, _, _, .step h _ => by cases h
private theorem monoStepStar_sp_le {rf : LowerRegFacts.RegFactsCert}
    {fcert : FrameLayoutCert} {acert : AllocFrontierCert}
    {ccert : ClockLayoutCert} {ctx : LowerCtx} {x : Input}
    (hClock : checkClockLayout fcert ccert ctx = true)
    (hAlloc : checkAllocFrontierWith rf fcert acert ctx = true)
    (hDisj : checkStackAllocScratchDisjoint acert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady ccert x s) :
    ∀ {s1 s2 : MonoState}, MonoStepStar ctx.source ctx.rodata s1 s2 →
      MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s1 →
      ∀ {c1 e1 k1 mc1 c2 e2 k2 mc2},
        s1 = .running c1 e1 k1 mc1 → s2 = .running c2 e2 k2 mc2 → mc2.sp.toNat ≤ mc1.sp.toNat := by
  intro s1 s2 h12
  induction h12 with
  | refl =>
    intro _ _ _ _ _ _ _ _ _ h1 h2
    cases h1.symm.trans h2
    exact Nat.le_refl _
  | step hStep hRest ih =>
    intro hs1 c1 e1 k1 mc1 c2 e2 k2 mc2 h1 h2
    subst h1
    subst h2
    obtain ⟨cm, em, km, mcm, rfl⟩ := monoStepStar_running_pred hStep hRest
    have hIH := ih (monoStepStar_trans hs1 (.step hStep (.refl _))) rfl rfl
    have hLe : mcm.sp.toNat ≤ mc1.sp.toNat := by
      cases hStep with
      | jpDef | jmp _ | casesTake _ | retFrame _ | letCall _ => exact Nat.le_refl _
      | letVal hRhs =>
        rename_i dst rhs _
        by_cases hAllocRhs : ∃ args, rhs = .app `LeanSVM.rawStackAlloc args
        · obtain ⟨args, rfl⟩ := hAllocRhs
          obtain ⟨nid, rk, hNode⟩ := hTrack _ _ _ _ hs1
          obtain ⟨n, nf, hn, hCode, hnf, _⟩ := reachable_frontier_delta_with hAlloc hNode rfl
          have hEnvC := reachable_frontier_constU64_with hAlloc hNode rfl
          obtain ⟨hNoDecl, hChk, _⟩ := checkDisjoint_node hDisj hn hnf
          obtain ⟨a0, rest, w, rfl, hArgW, hLoD, _⟩ := hChk dst `LeanSVM.rawStackAlloc args _ hCode rfl
          have hSpStep := step_rawStackAlloc_sp (dst := dst) (body := cm) (k := k1)
            (c1 := cm) (k1 := k1) (mc1 := mcm) hNoDecl (allocArgU64_evalAtom hEnvC hArgW) (.letVal hRhs) rfl
          have hBmp := (hBump _ hs1 _ _ _ _ rfl).1
          obtain ⟨_, hMaxF, _, _, hClk40, _⟩ := checkClockLayout_parts hClock
          have hClkP : ccert.maxSrcBump ≤ fcert.maxFrameBytes := by omega
          have hLo4096 : 4096 ≤ STACK_MEM_LO.toNat := by decide
          have hSub : (sourceAlign8 w).toNat ≤ mc1.sp.toNat := by omega
          rw [hSpStep, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSub)]
          omega
        · rw [evalRhs_nonAlloc_sp (fun args hEq => hAllocRhs ⟨args, hEq⟩) hRhs]
          exact Nat.le_refl _
    exact Nat.le_trans hIH hLe
/-- Live non-displaced-clock `rawStackAlloc` byte spans are outside compiler-scratch `lowerPrivate`,
    parameterized by an external `RegFactsCert`. -/
theorem liveStackAlloc_outside_lowerPrivate_with {rf : LowerRegFacts.RegFactsCert}
    {fcert : FrameLayoutCert} {acert : AllocFrontierCert}
    {ccert : ClockLayoutCert} {ctx : LowerCtx} {x : Input} {ms : MonoState} {p : Ptr} {sz : Nat}
    (hLay : checkFrameLayout fcert ctx.target = true) (hD : checkCertCallDepths fcert ctx = true)
    (hAlloc : checkAllocFrontierWith rf fcert acert ctx = true) (hClock : checkClockLayout fcert ccert ctx = true)
    (hDisj : checkStackAllocScratchDisjoint acert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady ccert x s)
    (hLive : BytesInLiveStackAlloc ctx x ms p sz) :
    p.toNat + sz ≤ 2 ^ 64 ∧ ∀ i < sz, ¬ lowerPrivate ctx x (p + UInt64.ofNat i) := by
  obtain ⟨nid, nAlloc, dst, sizeAtom, w, rest, body, env0, k0, mc0, s1, hnAlloc, hCodeAlloc, hSizeAtom,
    hNoClkAlloc, hs0, hs01, hs1m, hAlignLe, hPLo, hPHi⟩ := hLive
  obtain ⟨nid', rk', hr0⟩ := hTrack _ _ _ _ hs0
  obtain ⟨n', nf', hn', hCode', hnf', hSp0⟩ := reachable_frontier_delta_with hAlloc hr0 rfl
  have hEnv0 := reachable_frontier_constU64_with hAlloc hr0 rfl
  obtain ⟨hNoDecl, hChk', _⟩ := checkDisjoint_node hDisj hn' hnf'
  obtain ⟨a0', rest', w', hArgs', hArgW', hBumpD, hRest'⟩ := hChk' dst `LeanSVM.rawStackAlloc _ _
    (hCodeAlloc.symm.trans hCode'.symm).symm rfl
  obtain ⟨hA0Eq, _⟩ := List.cons.inj hArgs'
  have hEvW' : evalAtom env0 a0' = some (.scalar w') := allocArgU64_evalAtom hEnv0 (hArgs' ▸ hArgW')
  have hW : w' = w := by
    rw [← hA0Eq, hSizeAtom] at hEvW'
    cases hEvW'
    rfl
  subst w'
  have hNotClk' : (displacedClockOff? ctx n').isSome = false := by
    by_cases hIs : (displacedClockOff? ctx n').isSome
    · exfalso
      have hSz := checkAllocFrontierWith_nodes_size hAlloc
      have hLt := (Array.getElem?_eq_some_iff.mp hnAlloc).1
      have hAllocChk := (checkDisjoint_node hDisj hnAlloc
        (Array.getElem?_eq_getElem (hSz ▸ hLt))).2.1 dst _ _ _ hCodeAlloc rfl
      obtain ⟨_, _, _, _, _, _, hClkNo⟩ := hAllocChk
      simp only [hNoClkAlloc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hClkNo
      have hn'Mem := (Array.getElem?_eq_some_iff.mp hn').2 ▸
        Array.getElem_mem_toList (Array.getElem?_eq_some_iff.mp hn').1
      exact hClkNo.1 n' hn'Mem hIs hCode'.symm
    · exact Bool.eq_false_iff.mpr hIs
  simp only [hNotClk', Bool.false_eq_true, ↓reduceIte] at hRest'
  have hBmp0 := hBump _ hs0 _ _ _ _ rfl
  obtain ⟨_, hMaxF, hMinSB, _, hSrcMaxF40, _⟩ := checkClockLayout_parts hClock
  have hSrcMaxF : ccert.maxSrcBump ≤ fcert.maxFrameBytes := by omega
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMc0Dist : mc0.sp.toNat = x.initStackSp.toNat - nodeDeltaHiDist nf'.delta := by
    unfold nodeDeltaHiDist
    by_cases hZ : nf'.delta = 0
    · simp only [hZ, beq_self_eq_true, ↓reduceIte]
      rw [hSp0, hZ, UInt64.add_zero]
      omega
    · simp only [beq_false_of_ne hZ, Bool.false_eq_true, ↓reduceIte]
      have hLt : mc0.sp.toNat < x.initStackSp.toNat := by
        rcases Nat.lt_or_eq_of_le hBmp0.2.1 with h | hEq
        · exact h
        · exfalso
          have hSpEq : mc0.sp = x.initStackSp := UInt64.toNat_inj.mp hEq
          rw [hSp0] at hSpEq
          have hAddEq := congrArg UInt64.toNat hSpEq
          rw [UInt64.toNat_add] at hAddEq
          have hD0Nat : nf'.delta.toNat = 0 := by
            by_cases hNo : x.initStackSp.toNat + nf'.delta.toNat < 2 ^ 64
            · rw [Nat.mod_eq_of_lt hNo] at hAddEq
              omega
            · have hWrap : x.initStackSp.toNat + nf'.delta.toNat ≥ 2 ^ 64 := Nat.le_of_not_lt hNo
              have hModEq := Nat.mod_eq_sub_mod hWrap
              have hSubLt : x.initStackSp.toNat + nf'.delta.toNat - 2 ^ 64 < 2 ^ 64 := by
                have := x.initStackSp.toNat_lt
                have := nf'.delta.toNat_lt
                omega
              rw [hModEq, Nat.mod_eq_of_lt hSubLt] at hAddEq
              have := nf'.delta.toNat_lt
              omega
          exact hZ (UInt64.toNat_inj.mp hD0Nat)
      have hAddEq := congrArg UInt64.toNat hSp0
      rw [UInt64.toNat_add] at hAddEq
      by_cases hNo : x.initStackSp.toNat + nf'.delta.toNat < 2 ^ 64
      · have hM := Nat.mod_eq_of_lt hNo
        rw [hM] at hAddEq
        omega
      · have hWrap : x.initStackSp.toNat + nf'.delta.toNat ≥ 2 ^ 64 := Nat.le_of_not_lt hNo
        have hModEq := Nat.mod_eq_sub_mod hWrap
        have hSubLt : x.initStackSp.toNat + nf'.delta.toNat - 2 ^ 64 < 2 ^ 64 := by
          have := x.initStackSp.toNat_lt
          have := nf'.delta.toNat_lt
          omega
        rw [hModEq, Nat.mod_eq_of_lt hSubLt] at hAddEq
        omega
  have hSubMc0 : (mc0.sp - sourceAlign8 w).toNat = x.initStackSp.toNat -
      (nodeDeltaHiDist nf'.delta + (sourceAlign8 w).toNat) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAlignLe), hMc0Dist]
    omega
  refine ⟨by omega, fun i hi hLP => ?_⟩
  have hQToNat : (p + UInt64.ofNat i).toNat = p.toNat + i :=
    addr_add_toNat_bound (by omega) hi
  rcases hLP with hAbi | hIrClk | hSrcClk
  · rcases abiScratchPrivate_cases hLay hD hSpLo hSpHi hAbi with hGe |
        ⟨nS, hnS, call, m, off, hCDS, hCallS, hSiteS, hBufS, hOffS, hsLo, _, hQLo, hQHi⟩
    · omega
    · have hMemS : ((-off.toInt).toNat, (-off.toInt).toNat - 8) ∈ abiNodeSpans ctx nS := by
        unfold abiNodeSpans
        simp only [hCDS, beq_self_eq_true, ↓reduceIte, hCallS, hSiteS, hBufS]
        exact List.mem_map.mpr ⟨off, hOffS, rfl⟩
      have hD := hRest'.2 nS hnS _ (List.mem_append_left _ hMemS)
      omega
  · have hIrNodes := (clockNodes_bounds hClock).2.2
    rcases irClockPrivate_cases hMaxF hSpLo hSpHi hIrNodes hIrClk with hGe |
        ⟨nS, hnS, off, hCDS, hOffS, hcLo, _, hQLo, hQHi⟩
    · omega
    · have hMemS : ((-off.toInt).toNat, (-off.toInt).toNat - 40) ∈ clockNodeSpans ctx nS := by
        unfold clockNodeSpans
        simp only [hCDS, beq_self_eq_true, ↓reduceIte, hOffS]
        exact List.mem_singleton.mpr rfl
      have hD := hRest'.2 nS hnS _ (List.mem_append_right _ hMemS)
      omega
  · obtain ⟨code_c, env_c, k_c, mc_c, nc, off_c, hs_c, hn_c, hCode_c, hoff_c, hInSpan⟩ := hSrcClk
    have hNeCode : nc.srcCode ≠ nAlloc.srcCode := fun hEq => by
      have hIs : (displacedClockOff? ctx nc).isSome = true := by simp [hoff_c]
      exact hRest'.1 nc hn_c hIs (hCode'.trans hEq.symm)
    obtain ⟨nid_c, hNcLt, hNcEq⟩ := List.mem_iff_getElem.mp hn_c
    have hn_c_get : ctx.cert.nodes[nid_c]? = some nc := Array.getElem?_eq_getElem hNcLt ▸ congrArg some hNcEq
    have hnf_c_get : acert.nodes[nid_c]? =
        some (acert.nodes[nid_c]'((checkAllocFrontierWith_nodes_size hAlloc) ▸ hNcLt)) :=
      Array.getElem?_eq_getElem _
    have hNodeC := checkDisjoint_node hDisj hn_c_get hnf_c_get
    obtain ⟨dst_c, rest_c, body_c, hCodeC⟩ := hNodeC.2.2 (by simp [hoff_c])
    have hClkShape : code_c =
        .letBind dst_c (.app `LeanSVM.rawStackAlloc (.lit (.uint64 40) :: rest_c)) body_c :=
      hCode_c.symm.trans hCodeC
    rcases monoStepStar_total hs_c hs0 with hPre | hPost
    · cases hPre with
      | refl => exact absurd hCode_c hNeCode
      | step hSC hRest0 =>
        obtain ⟨cm, em, km, mc_c1, rfl⟩ := monoStepStar_running_pred hSC hRest0
        have hSpC1 := step_rawStackAlloc_sp hNoDecl (w := 40) rfl (c1 := cm) (e1 := em) (k1 := km) (mc1 := mc_c1)
          (hClkShape ▸ hSC) rfl
        have hLe0 := monoStepStar_sp_le hClock hAlloc hDisj hSpLo hTrack hBump hRest0
          (monoStepStar_trans hs_c (.step hSC (.refl _))) rfl rfl
        have hBmpC := (hBump _ hs_c _ _ _ _ rfl).1
        have hLo4096 : 4096 ≤ STACK_MEM_LO.toNat := by decide
        have hSA40 : sourceAlign8 40 = 40 := by decide
        have h40 : (40 : UInt64).toNat ≤ mc_c.sp.toNat := by
          have h40U : (40 : UInt64).toNat = 40 := rfl
          omega
        rw [hSA40] at hSpC1
        rw [hSpC1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h40)] at hLe0
        have hInLo := hInSpan.1
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h40)] at hInLo
        have h40U : (40 : UInt64).toNat = 40 := rfl
        omega
    · cases hPost with
      | refl => exact absurd hCode_c hNeCode
      | step hSA hRestC =>
        obtain ⟨cm, em, km, mc1, rfl⟩ := monoStepStar_running_pred hSA hRestC
        have hSpA1 := step_rawStackAlloc_sp hNoDecl hSizeAtom (c1 := cm) (e1 := em) (k1 := km) (mc1 := mc1)
          (hCodeAlloc ▸ hSA) rfl
        have hLeC := monoStepStar_sp_le hClock hAlloc hDisj hSpLo hTrack hBump hRestC
          (monoStepStar_trans hs0 (.step hSA (.refl _))) rfl rfl
        rw [hSpA1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAlignLe)] at hLeC
        have hBmpC := (hBump _ hs_c _ _ _ _ rfl).1
        have hLo4096 : 4096 ≤ STACK_MEM_LO.toNat := by decide
        have h40 : (40 : UInt64).toNat ≤ mc_c.sp.toNat := by
          have h40U : (40 : UInt64).toNat = 40 := rfl
          omega
        have hInHi := hInSpan.2
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h40)] at hInHi
        have h40U : (40 : UInt64).toNat = 40 := rfl
        omega
/-- Backward-compatible `liveStackAlloc_outside_lowerPrivate` using `computeRegFacts`. -/
theorem liveStackAlloc_outside_lowerPrivate {fcert : FrameLayoutCert} {acert : AllocFrontierCert}
    {ccert : ClockLayoutCert} {ctx : LowerCtx} {x : Input} {ms : MonoState} {p : Ptr} {sz : Nat}
    (hLay : checkFrameLayout fcert ctx.target = true) (hD : checkCertCallDepths fcert ctx = true)
    (hAlloc : checkAllocFrontier fcert acert ctx = true) (hClock : checkClockLayout fcert ccert ctx = true)
    (hDisj : checkStackAllocScratchDisjoint acert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady ccert x s)
    (hLive : BytesInLiveStackAlloc ctx x ms p sz) :
    p.toNat + sz ≤ 2 ^ 64 ∧ ∀ i < sz, ¬ lowerPrivate ctx x (p + UInt64.ofNat i) :=
  liveStackAlloc_outside_lowerPrivate_with hLay hD hAlloc hClock hDisj hSpLo hSpHi hTrack hBump hLive
private theorem evalAtoms_length {e : MonoEnv} :
    ∀ {args : List MonoAtom} {xs : List MonoVal}, evalAtoms e args = some xs → xs.length = args.length
  | [], _, h => by cases Option.some.inj (by simpa [evalAtoms] using h)
                   rfl
  | a :: as, _, h => by
    simp only [evalAtoms, Bind.bind, Option.bind] at h
    cases ha : evalAtom e a with
    | none => simp [ha] at h
    | some _ =>
      cases hr : evalAtoms e as with
      | none => simp [ha, hr] at h
      | some _ =>
        cases Option.some.inj (by simpa [ha, hr] using h)
        exact congrArg Nat.succ (evalAtoms_length hr)
private theorem sysArgs_len3 {xs : List MonoVal} {ca} (hLen : xs.length = 3)
    (hSys : sysArgs xs = some ca) : ∃ p n out, xs = [.scalar p, .scalar n, .scalar out] ∧ ca = (p, n, out, 0, 0) := by
  rcases xs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩
  all_goals try simp at hLen
  unfold sysArgs at hSys
  rcases v1 with _ | _ | _ | _
  all_goals try cases hSys
  rcases v2 with _ | _ | _ | _
  all_goals try cases hSys
  rcases v3 with _ | _ | _ | _
  all_goals try cases hSys
  exact ⟨_, _, _, rfl, rfl⟩
/-- Boundary access only requires visibility of account memory and of the authorized live buffers. -/
theorem boundaryAccess_of_visible {fcert : FrameLayoutCert} {bcert : BoundaryLoadCert}
    {ctx : LowerCtx} {x : Input} (hBnd : checkBoundaryLoads fcert bcert ctx = true)
    (hVis : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → ¬ lowerPrivate ctx x a)
    (hStackVis : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ∀ n ∈ ctx.cert.nodes.toList,
        (bcert.allowedStackLoadNodes.contains n.id = true ∨
          bcert.allowedStackShaNodes.contains n.id = true) →
      ∀ p nB, BytesInLiveStackAlloc ctx x s p nB →
        p.toNat + nB ≤ 2 ^ 64 ∧ ∀ i < nB, ¬ lowerPrivate ctx x (p + UInt64.ofNat i))
    (hAcc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem bcert ctx x s)
    (hExtra : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe bcert (lowerPrivate ctx x) s) :
    ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryLoadsOutsidePrivate ctx { x with privateRegion := lowerPrivate ctx x } s := by
  have hAllNodes := ((Bool.and_eq_true _ _).mp hBnd).2
  intro s hs ⟨n, hn, env0, k0, mc0, hms⟩
  have hNode := List.all_eq_true.mp hAllNodes n hn
  obtain ⟨hLoadAcc, hShaAcc⟩ := hAcc s hs
  have hSha : Sha256ReadsOutsidePrivate { x with privateRegion := lowerPrivate ctx x } s := by
    intro dst args body env k mc p cnt out hEq hEv
    obtain ⟨hCode, rfl, rfl, rfl⟩ := MonoState.running.inj (hEq.symm.trans hms)
    exact slicesVisible_of_boundaryMem hVis (fun hStk => hStackVis s hs n hn (Or.inr hStk))
      (hShaAcc n hn dst args body env k mc p cnt out hms hCode.symm hEv)
  refine ⟨?_, hSha, ?_⟩
  · intro dst fn args body env k mc w addr hEq hLk hHead i hi
    obtain ⟨hCode, rfl, rfl, rfl⟩ := MonoState.running.inj (hEq.symm.trans hms)
    rcases hLoadAcc n hn dst fn args body env k mc w addr hms hCode.symm hLk hHead with hB | hStk
    · have hGe := addr_add_toNat_bound hB.2 hi
      exact hVis _ (by have := hB.1
                       omega)
    · exact (hStackVis s hs n hn (Or.inl hStk.1) addr (memSizeNat w) hStk.2).2 i hi
  · intro dst sym args body env k mc xs callArgs rv mem host mem2 hEq hEv hSys hAgree hCall
    obtain ⟨hCode, rfl, rfl, rfl⟩ := MonoState.running.inj (hEq.symm.trans hms)
    simp only [checkBoundaryNode, hCode.symm] at hNode
    by_cases hLog : sym = "sol_log_64_"
    · subst hLog
      exact LowerEffects.respects_log64 (lowerPrivate ctx x) callArgs mc.mem mem2 mc.host rv mem host hAgree hCall
    · by_cases hMem : sym = "sol_memset_"
      · subst hMem
        exact LowerEffects.respects_memset (lowerPrivate ctx x) callArgs mc.mem mem2 mc.host rv mem host hAgree hCall
      · by_cases hClk : sym = "sol_get_clock_sysvar"
        · subst hClk
          exact LowerCursorDisplaced.respects_clock (lowerPrivate ctx x) callArgs mc.mem mem2 mc.host
            rv mem host hAgree hCall
        · by_cases hRnt : sym = "sol_get_rent_sysvar"
          · subst hRnt
            exact LowerCursorDisplaced.respects_rent (lowerPrivate ctx x) callArgs mc.mem mem2 mc.host
              rv mem host hAgree hCall
          · have hAutoF : isAutoSafeSyscall sym = false := by
              simp [isAutoSafeSyscall, beq_false_of_ne hLog, beq_false_of_ne hMem,
                beq_false_of_ne hClk, beq_false_of_ne hRnt]
            simp only [hAutoF, Bool.false_eq_true, ↓reduceIte] at hNode
            by_cases hS256 : sym = "sol_sha256"
            · subst hS256
              simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hNode
              obtain ⟨p, cnt, out, rfl, rfl⟩ := sysArgs_len3 ((evalAtoms_length hEv).trans hNode.2) hSys
              exact sha256_respects_of_slices hAgree (hSha dst args body env k mc p cnt out hEq hEv) hCall
            · simp only [beq_false_of_ne hS256, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem,
                decide_eq_true_eq] at hNode
              exact (hExtra s hs) dst sym args body env k mc xs callArgs rv mem host mem2
                hEq hNode hEv hSys hAgree hCall

/-- M13d core theorem 1 (`reachable_boundaryLoadsOutsidePrivate`): discharges
    `BoundaryLoadsOutsidePrivate` from `checkBoundaryLoads`, `lowerPrivate ctx`,
    and live stack-alloc safety (`hStackVis`). -/
theorem reachable_boundaryLoadsOutsidePrivate {fcert : FrameLayoutCert} {bcert : BoundaryLoadCert}
    {ccert : ClockLayoutCert} {ctx : LowerCtx} {x : Input}
    (hLay : checkFrameLayout fcert ctx.target = true) (hD : checkCertCallDepths fcert ctx = true)
    (hClock : checkClockLayout fcert ccert ctx = true) (hBnd : checkBoundaryLoads fcert bcert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady ccert x s)
    (hStackVis : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ∀ n ∈ ctx.cert.nodes.toList,
        (bcert.allowedStackLoadNodes.contains n.id = true ∨
          bcert.allowedStackShaNodes.contains n.id = true) →
      ∀ p nB, BytesInLiveStackAlloc ctx x s p nB →
        p.toNat + nB ≤ 2 ^ 64 ∧ ∀ i < nB, ¬ lowerPrivate ctx x (p + UInt64.ofNat i))
    (hAcc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem bcert ctx x s)
    (hExtra : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe bcert (lowerPrivate ctx x) s) :
    ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryLoadsOutsidePrivate ctx { x with privateRegion := lowerPrivate ctx x } s := by
  exact boundaryAccess_of_visible hBnd
    (lowerPrivate_sub_observation_of_clock hLay hD hClock hSpLo hSpHi hBump).2.2.2 hStackVis hAcc hExtra

/-! ### 2. Unified `CursorReplayBundle` & `cursorConditions_of_replay` -/
/-- Unified static certificate bundle covering all M13a-d cursor-scratch obligations. -/
structure CursorReplayBundle where
  frame : FrameLayoutCert
  alloc : AllocFrontierCert
  clock : ClockLayoutCert
  loads : BoundaryLoadCert
  deriving DecidableEq, Repr
def checkSiteNodeConsistencyWith (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n1 => ctx.cert.nodes.toList.all fun n2 =>
    n1.srcCode != n2.srcCode ||
    !((nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n2.irLoc) ctx n2).isSome &&
      n2.callDepth?.isSome && checkStackAllocNodeCert rf ctx n2) ||
    ((nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n1.irLoc) ctx n1).isSome &&
      n1.callDepth?.isSome && checkStackAllocNodeCert rf ctx n1)
def checkSiteNodeConsistency (ctx : LowerCtx) : Bool :=
  checkSiteNodeConsistencyWith (LowerRegFacts.computeRegFacts ctx.target) ctx
def checkCursorReplayBundleWith (rf : LowerRegFacts.RegFactsCert) (b : CursorReplayBundle)
    (ctx : LowerCtx) : Bool :=
  checkFrameLayout b.frame ctx.target && checkCertCallDepths b.frame ctx &&
  checkAllocFrontierWith rf b.frame b.alloc ctx && checkNoCodeAliasWith rf ctx &&
  checkSiteNodeConsistencyWith rf ctx && checkClockLayout b.frame b.clock ctx &&
  checkBoundaryLoads b.frame b.loads ctx &&
  (b.loads.allowedStackLoadNodes.isEmpty && b.loads.allowedStackShaNodes.isEmpty ||
    checkStackAllocScratchDisjoint b.alloc b.clock ctx)
def checkCursorReplayBundle (b : CursorReplayBundle) (ctx : LowerCtx) : Bool :=
  checkCursorReplayBundleWith (LowerRegFacts.computeRegFacts ctx.target) b ctx
/-- All five cursor-side runtime obligations parameterized by an external `RegFactsCert`
    (zero `computeRegFacts` required). -/
structure CursorObligationsCert (rf : LowerRegFacts.RegFactsCert) (priv : Input → Ptr → Prop)
    (ctx : LowerCtx) (x : Input) : Prop where
  scratch : ReachableScratchAt priv ctx x
  access : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    BoundaryLoadsOutsidePrivate ctx { x with privateRegion := priv x } s
  frontier : ReachableFrontierCertAt rf ctx x
  clock : ReachableDisplacedClockAt priv ctx x
  privSub : ∀ a, priv x a → backendPrivate a ∧ a.toNat < ACC_MEM_LO.toNat
/-- All five cursor-side runtime obligations bundled for `LowerABIEndToEnd` and consumer kits. -/
structure CursorObligations (priv : Input → Ptr → Prop) (ctx : LowerCtx) (x : Input) : Prop where
  scratch : ReachableScratchAt priv ctx x
  access : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    BoundaryLoadsOutsidePrivate ctx { x with privateRegion := priv x } s
  frontier : Cursor.ReachableFrontierAt ctx x
  clock : ReachableDisplacedClockAt priv ctx x
  privSub : ∀ a, priv x a → backendPrivate a ∧ a.toNat < ACC_MEM_LO.toNat
private theorem siteNodeConsistencyWith_sound {rf : LowerRegFacts.RegFactsCert} {ctx : LowerCtx}
    (h : checkSiteNodeConsistencyWith rf ctx = true) :
    ∀ (nid : Nat) n, ctx.cert.nodes[nid]? = some n → ∀ n2 ∈ ctx.cert.nodes.toList, n2.srcCode = n.srcCode →
      (∃ s2 d2, nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n2.irLoc) ctx n2 = some s2 ∧
        n2.callDepth? = some d2 ∧ checkStackAllocNodeCert rf ctx n2 = true) →
      ∃ s1 d1, nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n = some s1 ∧
        n.callDepth? = some d1 ∧ checkStackAllocNodeCert rf ctx n = true := by
  intro nid n hn n2 hn2 hCode ⟨s2, d2, hS2, hD2, hC2⟩
  have hMem1 := (Array.getElem?_eq_some_iff.mp hn).2 ▸ Array.getElem_mem_toList (Array.getElem?_eq_some_iff.mp hn).1
  have hPair := List.all_eq_true.mp (List.all_eq_true.mp h n hMem1) n2 hn2
  simp only [hCode.symm, bne_self_eq_false, hS2, hD2, hC2, Option.isSome_some, Bool.and_true,
    Bool.not_true, Bool.false_or, Bool.and_eq_true] at hPair
  obtain ⟨⟨hS1, hD1⟩, hC1⟩ := hPair
  exact ⟨_, _, (Option.isSome_iff_exists.mp hS1).choose_spec, (Option.isSome_iff_exists.mp hD1).choose_spec, hC1⟩
/-- Syntactic check that a cursor-scratch certificate has zero `rawStackAlloc` sites and
    zero displaced-clock sites (true for alloc-free programs such as `Percolator.Matcher`). -/
def checkNoAllocOrClockWith (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n =>
    (nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n).isNone &&
      (displacedClockOff? ctx n).isNone

/-- Alloc-free & clock-free external-facts cursor replay discharge: discharges ALL five
    `CursorObligationsCert` obligations WITHOUT requiring `MonoTrackable` or `SrcBumpReady`! -/
theorem cursorConditions_of_replay_cert_noAlloc {rf : LowerRegFacts.RegFactsCert}
    {b : CursorReplayBundle} {ctx : LowerCtx} {x : Input}
    (hBundle : checkCursorReplayBundleWith rf b ctx = true)
    (hNoAC : checkNoAllocOrClockWith rf ctx = true)
    (hNoStackL : b.loads.allowedStackLoadNodes = [])
    (hNoStackS : b.loads.allowedStackShaNodes = [])
    (hSpLo : STACK_MEM_LO.toNat + b.frame.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * b.frame.maxDepth ≤ STACK_MEM_HI.toNat)
    (hAcc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem b.loads ctx x s)
    (hExtra : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe b.loads (lowerPrivate ctx x) s) :
    CursorObligationsCert rf (lowerPrivate ctx) ctx x := by
  simp only [checkCursorReplayBundleWith, Bool.and_eq_true] at hBundle
  obtain ⟨⟨⟨⟨⟨⟨⟨hLay, hDepths⟩, _⟩, _⟩, _⟩, _⟩, hBnd⟩, _⟩ := hBundle
  have hEmpty : ∀ n ∈ ctx.cert.nodes.toList,
      nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n = none ∧
      displacedClockOff? ctx n = none := by
    simpa only [checkNoAllocOrClockWith, List.all_eq_true, Bool.and_eq_true,
      Option.isNone_iff_eq_none] using hNoAC
  have hNoClock : ∀ n ∈ ctx.cert.nodes.toList, ∀ off, displacedClockOff? ctx n ≠ some off :=
    fun n hn _ => by simp only [(hEmpty n hn).2, ne_eq, reduceCtorEq, not_false_eq_true]
  have hObs := lowerPrivate_sub_observation (x := x) hLay hDepths hSpLo hSpHi
    (fun _ ⟨n, hn, _, _, _, off, _⟩ => (hNoClock n hn _ off).elim)
    (fun _ ⟨_, _, _, _, n, _, _, hn, _, off, _⟩ => (hNoClock n hn _ off).elim)
  refine ⟨reachableScratchAt_of_layout hLay hDepths x, ?_, ?_, ?_,
    fun a ha => ⟨hObs.2.1 a ha, hObs.2.2.1 a ha⟩⟩
  · exact boundaryAccess_of_visible hBnd hObs.2.2.2
      (fun _ _ _ _ hAl => by
        rcases hAl with hL | hS
        · simp [hNoStackL] at hL
        · simp [hNoStackS] at hS)
      hAcc hExtra
  · intro _ _ _ _ _ _ _ n hn _ site hSite _ _ _
    rw [(hEmpty n hn).1] at hSite
    cases hSite
  · intro _ _ _ _ _ _ _ n hn _ _ _ off
    exact (hNoClock n hn _ off).elim

/-- External-facts cursor replay discharge (`cursorConditions_of_replay_cert`): discharges all five
    cursor-side obligations using an externally supplied `RegFactsCert` (zero `computeRegFacts`). -/
theorem cursorConditions_of_replay_cert {rf : LowerRegFacts.RegFactsCert}
    {b : CursorReplayBundle} {ctx : LowerCtx} {x : Input}
    (hBundle : checkCursorReplayBundleWith rf b ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + b.frame.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * b.frame.maxDepth ≤ STACK_MEM_HI.toNat)
    (hSpAlign : x.initStackSp.toNat % 8 = 0) (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady b.clock x s)
    (hAcc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem b.loads ctx x s)
    (hExtra : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe b.loads (lowerPrivate ctx x) s) :
    CursorObligationsCert rf (lowerPrivate ctx) ctx x := by
  simp only [checkCursorReplayBundleWith, Bool.and_eq_true] at hBundle
  obtain ⟨⟨⟨⟨⟨⟨⟨hLay, hDepths⟩, hAlloc⟩, hNoAlias⟩, hSiteC⟩, hClock⟩, hBnd⟩, hDisjOr⟩ := hBundle
  have hObs := lowerPrivate_sub_observation_of_clock hLay hDepths hClock hSpLo hSpHi hBump
  have hStackVis : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ∀ n ∈ ctx.cert.nodes.toList,
        (b.loads.allowedStackLoadNodes.contains n.id = true ∨
          b.loads.allowedStackShaNodes.contains n.id = true) →
      ∀ p nB, BytesInLiveStackAlloc ctx x s p nB →
        p.toNat + nB ≤ 2 ^ 64 ∧ ∀ i < nB, ¬ lowerPrivate ctx x (p + UInt64.ofNat i) := by
    intro s _ n _ hAllowed p nB hLive
    rcases Bool.or_eq_true _ _ |>.mp hDisjOr with hEmpty | hDisj
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at hEmpty
      rcases hAllowed with hL | hS
      · rw [hEmpty.1] at hL
        cases hL
      · rw [hEmpty.2] at hS
        cases hS
    · exact liveStackAlloc_outside_lowerPrivate_with hLay hDepths hAlloc hClock hDisj hSpLo hSpHi
        hTrack hBump hLive
  exact ⟨reachableScratchAt_of_layout hLay hDepths x,
    reachable_boundaryLoadsOutsidePrivate hLay hDepths hClock hBnd hSpLo hSpHi hBump hStackVis hAcc hExtra,
    reachableFrontierCertAt_of_nodeFrontier hAlloc hNoAlias hTrack (siteNodeConsistencyWith_sound hSiteC),
    reachable_clock hClock hSpLo hSpHi hSpAlign hBump, fun a ha => ⟨hObs.2.1 a ha, hObs.2.2.1 a ha⟩⟩
/-- M13d core theorem 2 (`cursorConditions_of_replay`): discharges ALL five cursor-side runtime
    obligations into compiler-scratch `lowerPrivate ctx` (excluding user `rawStackAlloc` buffers). -/
theorem cursorConditions_of_replay {b : CursorReplayBundle} {ctx : LowerCtx} {x : Input}
    (hBundle : checkCursorReplayBundle b ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + b.frame.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * b.frame.maxDepth ≤ STACK_MEM_HI.toNat)
    (hSpAlign : x.initStackSp.toNat % 8 = 0) (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady b.clock x s)
    (hAcc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem b.loads ctx x s)
    (hExtra : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe b.loads (lowerPrivate ctx x) s) :
    CursorObligations (lowerPrivate ctx) ctx x :=
  let h := cursorConditions_of_replay_cert hBundle hSpLo hSpHi hSpAlign hTrack hBump hAcc hExtra
  ⟨h.scratch, h.access, h.frontier, h.clock, h.privSub⟩
/-- Lift `CursorObligationsCert` directly into `LowerProgramReplay.cursor_sound_checked`
    (zero `computeRegFacts` or `computeNarrowFacts` equations required). -/
theorem lowerRefinesCursorAt_of_replay_cert (r : LowerProgramReplay .cursorScratch)
    {x : Input} (hObs : CursorObligationsCert r.regFacts.cert (lowerPrivate r.ctx) r.ctx x) :
    LowerRefinesCursorAt (lowerPrivate r.ctx) r.monoProg r.rodata r.target x :=
  r.cursor_sound_checked (lowerPrivate r.ctx) x hObs.scratch hObs.access hObs.frontier hObs.clock
/-- Lift `CursorObligations` directly into `LowerProgramReplay.cursor_sound`. -/
theorem lowerRefinesCursorAt_of_replay (r : LowerProgramReplay .cursorScratch)
    (hRf : r.regFacts.cert = LowerRegFacts.computeRegFacts r.target)
    (hNf : r.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts r.target)
    {x : Input} (hObs : CursorObligations (lowerPrivate r.ctx) r.ctx x) :
    LowerRefinesCursorAt (lowerPrivate r.ctx) r.monoProg r.rodata r.target x :=
  r.cursor_sound hRf hNf (lowerPrivate r.ctx) x hObs.scratch hObs.access hObs.frontier hObs.clock
/-- Discharge `CertifiedProgramAuto.CursorScratchRuntimeObligations` from `CursorObligations`. -/
theorem cursorScratchRuntimeObligations_of_replay {env entry opts sz hex}
    {art : StrictElfArtifact env entry opts sz hex} {dispatch : Ptr → SolanaM Unit}
    {x : Input} {s : SvmState} (hCS : art.evidence.cursorScratch = true)
    (hCorr : EntrypointSemantics.SourceCorrespondence dispatch art.evidence.monoProg art.evidence.rodata)
    (hObs : CursorObligations
      (lowerPrivate ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩)
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩ (abiObservationInput x))
    (hAdm : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x)
    (hRep : EntrypointSemantics.InputRep x s) :
    CursorScratchRuntimeObligations art dispatch
      (lowerPrivate ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩) x s :=
  ⟨hCS, hCorr, hObs.scratch, hObs.access, hObs.frontier, hObs.clock,
    fun a ha => Or.inl (hObs.privSub a ha).1.2, hAdm, hRep⟩
/-- Discharge `CheckedProgramAuto.CheckedCursorRuntimeObligations` from `CursorObligations`. -/
theorem checkedCursorRuntimeObligations_of_replay {sz hex} {art : CheckedArtifact sz hex}
    {dispatch : Ptr → SolanaM Unit}
    {x : Input} {s : SvmState} (hCS : art.evidence.cursorScratch = true)
    (hCorr : EntrypointSemantics.SourceCorrespondence dispatch art.evidence.monoProg art.evidence.rodata)
    (hObs : CursorObligations
      (lowerPrivate ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩)
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩ (abiObservationInput x))
    (hAdm : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x)
    (hRep : EntrypointSemantics.InputRep x s) :
    CheckedCursorRuntimeObligations art dispatch
      (lowerPrivate ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩) x s :=
  ⟨hCS, hCorr, hObs.scratch, hObs.access, hObs.frontier, hObs.clock,
    fun a ha => Or.inl (hObs.privSub a ha).1.2, hAdm, hRep⟩

/-! ### 3. Concrete Non-Vacuous End-to-End Witness & Negative Rejection Checks -/
def e2eClockCode : MonoCode :=
  .letBind 20 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 40), .erased])
    (.letBind 21 (.proj 0 20) (.letBind 22 (.externCall "sol_get_clock_sysvar" [.var 21])
      (.letBind 23 (.app `LeanSVM.rawLoadU64 [.var 21, .erased]) (.letBind 24 (.proj 0 23) (.ret 24)))))
def e2eAllocCode : MonoCode := .letBind 4 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 16), .erased]) (.ret 3)
def e2eCallCode : MonoCode := .letBind 3 (.app `e2eHelper [.var 0]) e2eAllocCode
def e2eLoadCode : MonoCode := .letBind 2 (.app `LeanSVM.rawLoadU64 [.var 0, .erased]) e2eCallCode
def e2eBranchCode : MonoCode := .cases 1 [(0, [], e2eLoadCode), (1, [], e2eClockCode)] none
def e2eEntryBody : MonoCode := .letBind 1 (.atom (.lit (.uint64 0))) e2eBranchCode
def e2eHelperBody : MonoCode := .letBind 10 (.atom (.lit (.uint64 7))) (.ret 10)
def e2eSource : MonoProgram :=
  ⟨`e2eEntry, [⟨`e2eEntry, [0], e2eEntryBody⟩, ⟨`e2eHelper, [0], e2eHelperBody⟩]⟩
def e2eHelperIR : Func :=
  { name := "e2eHelper", labelPrefix := "e2eHelper", isEntry := false, params := #[0], stackAllocBytes := 16,
    nextVReg := 2, blocks := #[⟨0, #[], #[.storeStackImm .b8 (-8) 0, .constImm 1 7], .ret 1⟩] }
def e2eEntryIR : Func :=
  { name := "e2eEntry", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 112, nextVReg := 9,
    blocks := #[⟨0, #[], #[.constImm 1 0], .brCmpImm .eq 1 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.load .b8 2 0 0, .stackAddr 3 (-16), .storeStack .b8 (-16) 0,
        .call (some 4) "e2eHelper" #[3], .stackAddr 5 (-16)], .ret 4⟩,
      ⟨2, #[], #[.stackAddr 6 (-56), .syscall (some 7) "sol_get_clock_sysvar" #[6], .load .b8 8 6 0], .ret 8⟩] }
def e2eProg : Program := { entry := e2eEntryIR, helpers := #[e2eHelperIR], rodata := ByteArray.empty }
def e2eNodes : Array LowerNode := #[
  ⟨0, e2eEntryBody, ⟨none, 0, 0⟩, [], [], some 0, .val, [1], .direct none⟩,
  ⟨1, e2eBranchCode, ⟨none, 0, 1⟩, [], [], some 0, .control, [2, 8], .direct none⟩,
  ⟨2, e2eLoadCode, ⟨none, 1, 0⟩, [], [], some 0, .mem, [3], .direct none⟩,
  ⟨3, e2eCallCode, ⟨none, 1, 1⟩, [], [], some 0, .argPack, [4, 6], .direct none⟩,
  ⟨4, e2eHelperBody, ⟨some "e2eHelper", 0, 0⟩, [], [], some 1, .val, [5], .direct none⟩,
  ⟨5, .ret 10, ⟨some "e2eHelper", 0, 1⟩, [], [], some 1, .helperRet, [], .direct none⟩,
  ⟨6, e2eAllocCode, ⟨none, 1, 4⟩, [], [], some 0, .mem, [7], .direct none⟩,
  ⟨7, .ret 3, ⟨none, 1, 5⟩, [(4, .ctorTag 0 [.reg 5, .erased])], [], some 0, .ret, [], .direct none⟩,
  ⟨8, e2eClockCode, ⟨none, 2, 0⟩, [], [], some 0, .mem, [9], .direct none⟩,
  ⟨9, .ret 24, ⟨none, 2, 3⟩, [], [], some 0, .ret, [], .direct none⟩ ]
def e2eCtx : LowerCtx := ⟨e2eSource, [], e2eProg, ⟨e2eNodes, 0, #[]⟩⟩
def e2eBundle : CursorReplayBundle :=
  ⟨⟨1, 128, 1, [("e2eHelper", 0)]⟩, ⟨#[⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨0, some 0⟩,
    ⟨0, some 0⟩, ⟨0, none⟩, ⟨-16, none⟩, ⟨0, none⟩, ⟨-40, none⟩], []⟩, ⟨-56, -96, 40, 112⟩,
    ⟨[2], [], [], [], []⟩⟩
private inductive DetTrace (m : MonoProgram) (ro : MonoRodata) : MonoState → List MonoState → Prop where
  | nil (s : MonoState) : (∀ s', ¬ MonoStep m ro s s') → DetTrace m ro s []
  | cons {s s' rest} : MonoStep m ro s s' → DetTrace m ro s' rest → DetTrace m ro s (s' :: rest)
private theorem star_mem_detTrace {m ro} : ∀ {s₀ s : MonoState} {ts : List MonoState},
    DetTrace m ro s₀ ts → MonoStepStar m ro s₀ s → s = s₀ ∨ s ∈ ts
  | _, _, _, _, .refl _ => Or.inl rfl | _, _, _, .nil _ hNo, .step h1 _ => absurd h1 (hNo _)
  | _, _, _, .cons hStep hRest, .step h1 hStar => by
    have hEq := monoStep_deterministic h1 hStep
    subst hEq
    exact (star_mem_detTrace hRest hStar).elim (fun h => Or.inr (h ▸ List.mem_cons_self))
      (fun h => Or.inr (List.mem_cons_of_mem _ h))
private theorem noLoad_noSha {bcert : BoundaryLoadCert} {ctx : LowerCtx} {x : Input}
    {code : MonoCode} {env k mc}
    (hNL : ∀ dst fn args body w, code = .letBind dst (.app fn args) body → loadOps.lookup fn = some w → False)
    (hNS : ∀ dst args body, code = .letBind dst (.externCall "sol_sha256" args) body → False) :
    BoundaryAddrsInAccountMem bcert ctx x (.running code env k mc) :=
  ⟨fun _ _ dst fn args body _ _ _ w _ h hC hLk _ =>
      False.elim (hNL dst fn args body w ((MonoState.running.inj h).1.trans hC) hLk),
   fun _ _ dst args body _ _ _ _ _ _ h hC _ =>
      False.elim (hNS dst args body ((MonoState.running.inj h).1.trans hC))⟩
/-- Non-vacuous M13d witness exercising `cursorConditions_of_replay` with ABI scratch (`-16`/`4088`),
    `rawStackAlloc` (`-16`), displaced clock (`-56`/`-96`), and boundary account load (`ACC_MEM_LO`). -/
theorem witness_m13d_endToEnd (mem : UInt64 → UInt8) (host : Host) :
    let x := LowerReachSafety.witnessInput mem host
    checkCursorReplayBundle e2eBundle e2eCtx = true ∧
    displacedClockOff? e2eCtx e2eNodes[8] = some (-56 : Int16) ∧
    CursorObligations (lowerPrivate e2eCtx) e2eCtx x := by
  let x := LowerReachSafety.witnessInput mem host
  let mc0 : MonoMach := ⟨mem, host, STACK_MEM_LO + 4096⟩
  let sp1 : UInt64 := (STACK_MEM_LO + 4096) - sourceAlign8 16
  let mc1 : MonoMach := ⟨mem, { host with stackSp := sp1 }, sp1⟩
  let eh0 := MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)
  let e1 := eh0.bind 1 (.scalar 0)
  let e2 := e1.bind 2 (okVal (.scalar (loadBytes mem ACC_MEM_LO .b8)))
  let e3 := e2.bind 3 (.scalar 7)
  let s0 : MonoState := .running e2eEntryBody eh0 [] mc0
  let s1 : MonoState := .running e2eBranchCode e1 [] mc0
  let s2 : MonoState := .running e2eLoadCode e1 [] mc0
  let s3 : MonoState := .running e2eCallCode e2 [] mc0
  let s4 : MonoState := .running e2eHelperBody eh0 [.call 3 e2eAllocCode e2] mc0
  let s5 : MonoState := .running (.ret 10) (eh0.bind 10 (.scalar 7)) [.call 3 e2eAllocCode e2] mc0
  let s6 : MonoState := .running e2eAllocCode e3 [] mc0
  let s7 : MonoState := .running (.ret 3) (e3.bind 4 (okVal (.scalar sp1))) [] mc1
  let sh : MonoState := .halted ⟨7, mem, { host with stackSp := sp1 }⟩
  have hTr : DetTrace e2eSource [] s0 [s1, s2, s3, s4, s5, s6, s7, sh] :=
    .cons (.letVal rfl) (.cons (.casesTake rfl) (.cons (.letVal rfl) (.cons (.letCall rfl)
      (.cons (.letVal rfl) (.cons (.retFrame rfl) (.cons (.letVal rfl) (.cons (.retTop rfl)
        (.nil _ (fun _ h => by dsimp only [sh] at h
                               cases h)))))))))
  have hReach : ∀ s, MonoStepStar e2eSource [] (MonoState.init e2eSource x) s →
      s = s0 ∨ s = s1 ∨ s = s2 ∨ s = s3 ∨ s = s4 ∨ s = s5 ∨ s = s6 ∨ s = s7 ∨ s = sh := fun s hs => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      star_mem_detTrace hTr (show MonoStepStar e2eSource [] s0 s from hs)
  have hr0 : ReachableAllocNode e2eCtx x 0 [] s0 := .init rfl rfl rfl
  have hr1 : ReachableAllocNode e2eCtx x 1 [] s1 := .stepLocal hr0 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr2 : ReachableAllocNode e2eCtx x 2 [] s2 := .stepLocal hr1 (.casesTake rfl) rfl List.mem_cons_self rfl rfl
  have hr3 : ReachableAllocNode e2eCtx x 3 [] s3 := .stepLocal hr2 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr4 : ReachableAllocNode e2eCtx x 4 [6] s4 :=
    .stepCall hr3 rfl rfl List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl rfl rfl
  have hr5 : ReachableAllocNode e2eCtx x 5 [6] s5 := .stepLocal hr4 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr6 : ReachableAllocNode e2eCtx x 6 [] s6 := .stepRet hr5 rfl rfl rfl
  have hr7 : ReachableAllocNode e2eCtx x 7 [] s7 := .stepLocal hr6 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hBundle : checkCursorReplayBundle e2eBundle e2eCtx = true := by decide +kernel
  have hTrack : MonoTrackable e2eCtx x := fun _ _ _ _ hs => match hReach _ hs with
    | .inl h => ⟨0, [], h ▸ hr0⟩ | .inr (.inl h) => ⟨1, [], h ▸ hr1⟩ | .inr (.inr (.inl h)) => ⟨2, [], h ▸ hr2⟩
    | .inr (.inr (.inr (.inl h))) => ⟨3, [], h ▸ hr3⟩ | .inr (.inr (.inr (.inr (.inl h)))) => ⟨4, [6], h ▸ hr4⟩
    | .inr (.inr (.inr (.inr (.inr (.inl h))))) => ⟨5, [6], h ▸ hr5⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))) => ⟨6, [], h ▸ hr6⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))) => ⟨7, [], h ▸ hr7⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))) => absurd h (by simp [sh])
  have hSp0 : (STACK_MEM_LO + 4096).toNat - 40 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat ≤ (STACK_MEM_LO + 4096).toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  have hSp1 : (STACK_MEM_LO + 4096).toNat - 40 ≤ ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat ∧
      ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat ≤ (STACK_MEM_LO + 4096).toNat ∧
      ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat % 8 = 0 := by decide
  have hBump : ∀ s, MonoStepStar e2eSource [] (MonoState.init e2eSource x) s →
      SrcBumpReady e2eBundle.clock x s := fun s hs _ _ _ _ hms => by
    rcases hReach s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hms
                   exact hSp0)
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hms
      exact hSp1
    · exact absurd hms (by simp [sh])
  have hAcc : ∀ s, MonoStepStar e2eSource [] (MonoState.init e2eSource x) s →
      BoundaryAddrsInAccountMem e2eBundle.loads e2eCtx x s := fun s hs => by
    rcases hReach s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ h hC hLk hHd => ?_,
              fun _ _ _ _ _ _ _ _ _ _ _ h hC _ => nomatch ((MonoState.running.inj h).1.trans hC)⟩
      obtain ⟨hEqC, rfl, rfl, rfl⟩ := MonoState.running.inj h
      cases hEqC.trans hC
      simp only [loadOps, List.lookup, beq_self_eq_true] at hLk
      cases hLk
      simp only [List.head?_cons, Option.bind_some, evalAtom, e1, eh0, MonoEnv.bind] at hHd
      cases hHd
      exact Or.inl ⟨by decide, by decide⟩
    · exact noLoad_noSha (fun _ _ _ _ _ h hLk => by
        cases h
        rw [show loadOps.lookup `e2eHelper = none from by decide] at hLk
        cases hLk) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h hLk => by
        cases h
        rw [show loadOps.lookup `LeanSVM.rawStackAlloc = none from by decide] at hLk
        cases hLk) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => absurd h (by simp [sh]),
             fun _ _ _ _ _ _ _ _ _ _ _ h _ _ => absurd h (by simp [sh])⟩
  obtain ⟨hLo, hHi, hAl⟩ : STACK_MEM_LO.toNat + 128 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat + 4096 * 1 ≤ STACK_MEM_HI.toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  exact ⟨hBundle, by decide +kernel, cursorConditions_of_replay hBundle hLo hHi hAl
    hTrack hBump hAcc (fun _ _ => extraSyscallSafe_nil rfl _ _)⟩
/-- Negative rejection checks: undeclared loads, stack-region literal loads, unapproved syscalls, SHA-256. -/
theorem boundaryLoads_rejects_invalid :
    let mkBad (c : MonoCode) (r : LowerRule) : LowerCtx :=
      { e2eCtx with cert := ⟨#[⟨0, c, ⟨none, 0, 0⟩, [], [], some 0, r, [], .direct none⟩], 0, #[]⟩ }
    checkBoundaryLoads e2eBundle.frame ⟨[], [], [], [], []⟩ e2eCtx = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[0], [], [], [], []⟩
      (mkBad (.letBind 1 (.app `LeanSVM.rawLoadU64 [.lit (.uint64 STACK_MEM_LO), .erased]) (.ret 1)) .mem) = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[], [], [], [0], []⟩
      (mkBad (.letBind 1 (.app `LeanSVM.rawLoadU64 [.lit (.uint64 STACK_MEM_LO), .erased]) (.ret 1)) .mem) = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[], [], [], [], []⟩
      (mkBad (.letBind 1 (.externCall "sol_invoke_signed_c" [.var 0]) (.ret 1)) .syscall) = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[], [], [], [], []⟩
      (mkBad (.letBind 1 (.externCall "sol_sha256" [.var 0, .var 1, .var 2]) (.ret 1)) .syscall) = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def alCallCode : MonoCode := .letBind 4 (.app `alHelper [.var 0]) (.ret 4)
def alLoadCode : MonoCode := .letBind 3 (.app `LeanSVM.rawLoadU64 [.var 2, .erased]) alCallCode
def alProjCode : MonoCode := .letBind 2 (.proj 0 1) alLoadCode
def alAllocCode : MonoCode := .letBind 1 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 16), .erased]) alProjCode
def alHelperBody : MonoCode := .letBind 10 (.atom (.lit (.uint64 7))) (.ret 10)
def alSource : MonoProgram :=
  ⟨`alEntry, [⟨`alEntry, [0], alAllocCode⟩, ⟨`alHelper, [0], alHelperBody⟩]⟩
def alHelperIR : Func :=
  { name := "alHelper", labelPrefix := "alHelper", isEntry := false, params := #[0], stackAllocBytes := 24,
    nextVReg := 2, blocks := #[⟨0, #[], #[.storeStackImm .b8 (-8) 0, .constImm 1 7], .ret 1⟩] }
def alEntryIR : Func :=
  { name := "alEntry", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 128, nextVReg := 6,
    blocks := #[⟨0, #[], #[.stackAddr 1 (-16), .mov 2 1, .load .b8 3 2 0,
      .stackAddr 4 (-40), .storeStack .b8 (-40) 0, .call (some 5) "alHelper" #[4]], .ret 5⟩] }
def alProg : Program := { entry := alEntryIR, helpers := #[alHelperIR], rodata := ByteArray.empty }
def alNodes : Array LowerNode := #[
  ⟨0, alAllocCode, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩,
  ⟨1, alProjCode, ⟨none, 0, 1⟩, [(0, .reg 0), (1, .ctorTag 0 [.reg 1, .erased])], [], some 0, .val, [2],
    .direct none⟩,
  ⟨2, alLoadCode, ⟨none, 0, 2⟩, [(0, .reg 0), (1, .ctorTag 0 [.reg 1, .erased]), (2, .reg 2)], [], some 0,
    .mem, [3], .direct none⟩,
  ⟨3, alCallCode, ⟨none, 0, 3⟩,
    [(0, .reg 0), (1, .ctorTag 0 [.reg 1, .erased]), (2, .reg 2), (3, .ctorTag 0 [.reg 3, .erased])], [],
    some 0, .argPack, [4, 6], .direct none⟩,
  ⟨4, alHelperBody, ⟨some "alHelper", 0, 0⟩, [(0, .reg 0)], [], some 1, .val, [5], .direct none⟩,
  ⟨5, .ret 10, ⟨some "alHelper", 0, 1⟩, [(0, .reg 0), (10, .reg 1)], [], some 1, .helperRet, [],
    .direct none⟩,
  ⟨6, .ret 4, ⟨none, 0, 6⟩, [(0, .reg 0), (4, .reg 5)], [], some 0, .ret, [], .direct none⟩ ]
def alCtx : LowerCtx := ⟨alSource, [], alProg, ⟨alNodes, 0, #[]⟩⟩
def alBundle : CursorReplayBundle :=
  ⟨⟨1, 128, 1, [("alHelper", 0)]⟩,
   ⟨#[⟨0, none⟩, ⟨-16, none⟩, ⟨-16, none⟩, ⟨-16, none⟩, ⟨-16, some (-16)⟩, ⟨-16, some (-16)⟩, ⟨-16, none⟩], []⟩,
   ⟨-80, -120, 40, 128⟩,
   { allowedLoadNodes := [], allowedShaNodes := [], allowedStackLoadNodes := [2] }⟩

/-- Fix #5 non-vacuity witness: a live `rawStackAlloc` 16-byte buffer (lowered to `.stackAddr 1 (-16)`,
    `.mov 2 1`, `.load .b8 3 2 0` and certified by `checkStackAllocNodeCert`) followed by `rawLoadU64` is
    accepted via `allowedStackLoadNodes := [2]`, stays outside compiler scratch `lowerPrivate alCtx x`,
    passes `checkCursorReplayBundle`, and discharges `CursorObligations`, while overlapping scratch fails. -/
theorem witness_fix5_liveStackAlloc_load (mem : UInt64 → UInt8) (host : Host) :
    let x := LowerReachSafety.witnessInput mem host
    let sp1 : UInt64 := (STACK_MEM_LO + 4096) - sourceAlign8 16
    checkCursorReplayBundle alBundle alCtx = true ∧
    checkStackAllocNodeCert (LowerRegFacts.computeRegFacts alProg) alCtx alNodes[0] = true ∧
    checkBoundaryLoads alBundle.frame { allowedLoadNodes := [], allowedShaNodes := [] } alCtx = false ∧
    checkStackAllocScratchDisjoint e2eBundle.alloc e2eBundle.clock e2eCtx = false ∧
    lowerPrivate alCtx x ((STACK_MEM_LO + 4096) + signExt16 (-40)) ∧
    (∀ i < 16, ¬ lowerPrivate alCtx x (sp1 + UInt64.ofNat i)) ∧
    CursorObligations (lowerPrivate alCtx) alCtx x := by
  let x := LowerReachSafety.witnessInput mem host
  let sp1 : UInt64 := (STACK_MEM_LO + 4096) - sourceAlign8 16
  let mc0 : MonoMach := ⟨mem, host, STACK_MEM_LO + 4096⟩
  let mc1 : MonoMach := ⟨mem, { host with stackSp := sp1 }, sp1⟩
  let eh0 := MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)
  let e1 := eh0.bind 1 (okVal (.scalar sp1))
  let e2 := e1.bind 2 (.scalar sp1)
  let e3 := e2.bind 3 (okVal (.scalar (loadBytes mem sp1 .b8)))
  let s0 : MonoState := .running alAllocCode eh0 [] mc0
  let s1 : MonoState := .running alProjCode e1 [] mc1
  let s2 : MonoState := .running alLoadCode e2 [] mc1
  let s3 : MonoState := .running alCallCode e3 [] mc1
  let s4 : MonoState := .running alHelperBody eh0 [.call 4 (.ret 4) e3] mc1
  let s5 : MonoState := .running (.ret 10) (eh0.bind 10 (.scalar 7)) [.call 4 (.ret 4) e3] mc1
  let s6 : MonoState := .running (.ret 4) (e3.bind 4 (.scalar 7)) [] mc1
  let sh : MonoState := .halted ⟨7, mem, { host with stackSp := sp1 }⟩
  have hTr : DetTrace alSource [] s0 [s1, s2, s3, s4, s5, s6, sh] :=
    .cons (.letVal rfl) (.cons (.letVal rfl) (.cons (.letVal rfl) (.cons (.letCall rfl)
      (.cons (.letVal rfl) (.cons (.retFrame rfl) (.cons (.retTop rfl)
        (.nil _ (fun _ h => by dsimp only [sh] at h
                               cases h))))))))
  have hReach : ∀ s, MonoStepStar alSource [] (MonoState.init alSource x) s →
      s = s0 ∨ s = s1 ∨ s = s2 ∨ s = s3 ∨ s = s4 ∨ s = s5 ∨ s = s6 ∨ s = sh := fun s hs => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      star_mem_detTrace hTr (show MonoStepStar alSource [] s0 s from hs)
  have hr0 : ReachableAllocNode alCtx x 0 [] s0 := .init rfl rfl rfl
  have hr1 : ReachableAllocNode alCtx x 1 [] s1 := .stepLocal hr0 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr2 : ReachableAllocNode alCtx x 2 [] s2 := .stepLocal hr1 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr3 : ReachableAllocNode alCtx x 3 [] s3 := .stepLocal hr2 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr4 : ReachableAllocNode alCtx x 4 [6] s4 :=
    .stepCall hr3 rfl rfl List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl rfl rfl
  have hr5 : ReachableAllocNode alCtx x 5 [6] s5 := .stepLocal hr4 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr6 : ReachableAllocNode alCtx x 6 [] s6 := .stepRet hr5 rfl rfl rfl
  have hBundle : checkCursorReplayBundle alBundle alCtx = true := by decide +kernel
  have hTrack : MonoTrackable alCtx x := fun _ _ _ _ hs => match hReach _ hs with
    | .inl h => ⟨0, [], h ▸ hr0⟩ | .inr (.inl h) => ⟨1, [], h ▸ hr1⟩ | .inr (.inr (.inl h)) => ⟨2, [], h ▸ hr2⟩
    | .inr (.inr (.inr (.inl h))) => ⟨3, [], h ▸ hr3⟩ | .inr (.inr (.inr (.inr (.inl h)))) => ⟨4, [6], h ▸ hr4⟩
    | .inr (.inr (.inr (.inr (.inr (.inl h))))) => ⟨5, [6], h ▸ hr5⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))) => ⟨6, [], h ▸ hr6⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))) => absurd h (by simp [sh])
  have hSp0 : (STACK_MEM_LO + 4096).toNat - 40 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat ≤ (STACK_MEM_LO + 4096).toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  have hSp1 : (STACK_MEM_LO + 4096).toNat - 40 ≤ sp1.toNat ∧ sp1.toNat ≤ (STACK_MEM_LO + 4096).toNat ∧
      sp1.toNat % 8 = 0 := by decide
  have hBump : ∀ s, MonoStepStar alSource [] (MonoState.init alSource x) s →
      SrcBumpReady alBundle.clock x s := fun s hs _ _ _ _ hms => by
    rcases hReach s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hms
      exact hSp0
    all_goals try (obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hms
                   exact hSp1)
    · exact absurd hms (by simp [sh])
  have hLive16 : BytesInLiveStackAlloc alCtx x s2 sp1 16 :=
    ⟨0, alNodes[0], 1, .lit (.uint64 16), 16, [.erased], alProjCode, eh0, [], mc0, s1, rfl, rfl, rfl, by decide,
      .refl _, .letVal rfl, .step (.letVal rfl) (.refl _),
      show (sourceAlign8 16).toNat ≤ (STACK_MEM_LO + 4096).toNat from by decide,
      Nat.le_refl _,
      show ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat + 16 ≤ (STACK_MEM_LO + 4096).toNat from by decide⟩
  have hLive8 : BytesInLiveStackAlloc alCtx x s2 sp1 8 :=
    ⟨0, alNodes[0], 1, .lit (.uint64 16), 16, [.erased], alProjCode, eh0, [], mc0, s1, rfl, rfl, rfl, by decide,
      .refl _, .letVal rfl, .step (.letVal rfl) (.refl _),
      show (sourceAlign8 16).toNat ≤ (STACK_MEM_LO + 4096).toNat from by decide,
      Nat.le_refl _,
      show ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat + 8 ≤ (STACK_MEM_LO + 4096).toNat from by decide⟩
  have hAcc : ∀ s, MonoStepStar alSource [] (MonoState.init alSource x) s →
      BoundaryAddrsInAccountMem alBundle.loads alCtx x s := fun s hs => by
    rcases hReach s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact noLoad_noSha (fun _ _ _ _ _ h hLk => by
        cases h
        rw [show loadOps.lookup `LeanSVM.rawStackAlloc = none from by decide] at hLk
        cases hLk) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · refine ⟨fun n hn _ _ _ _ _ _ _ _ _ h hC hLk hHd => ?_,
              fun _ _ _ _ _ _ _ _ _ _ _ h hC _ => nomatch ((MonoState.running.inj h).1.trans hC)⟩
      obtain ⟨hEqC, rfl, rfl, rfl⟩ := MonoState.running.inj h
      have hSrc : n.srcCode = alLoadCode := hEqC.symm
      simp only [alCtx, alNodes, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hSrc
      · cases hSrc
      · cases (hC.symm.trans hSrc)
        simp only [loadOps, List.lookup] at hLk
        cases hLk
        simp only [List.head?_cons, Option.bind_some, evalAtom, e2, MonoEnv.bind] at hHd
        cases hHd
        exact Or.inr ⟨by decide, hLive8⟩
      · cases hSrc
      · cases hSrc
      · cases hSrc
      · cases hSrc
    · exact noLoad_noSha (fun _ _ _ _ _ h hLk => by
        cases h
        rw [show loadOps.lookup `alHelper = none from by decide] at hLk
        cases hLk) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => absurd h (by simp [sh]),
             fun _ _ _ _ _ _ _ _ _ _ _ h _ _ => absurd h (by simp [sh])⟩
  obtain ⟨hLo, hHi, hAl⟩ : STACK_MEM_LO.toNat + 128 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat + 4096 * 1 ≤ STACK_MEM_HI.toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  have hLay : checkFrameLayout alBundle.frame alCtx.target = true := by decide +kernel
  have hDep : checkCertCallDepths alBundle.frame alCtx = true := by decide +kernel
  have hAlc : checkAllocFrontier alBundle.frame alBundle.alloc alCtx = true := by decide +kernel
  have hClk : checkClockLayout alBundle.frame alBundle.clock alCtx = true := by decide +kernel
  have hDisj : checkStackAllocScratchDisjoint alBundle.alloc alBundle.clock alCtx = true := by decide +kernel
  let call3 : CallSyntax := ⟨some 5, "alHelper", #[4], some ⟨4, -40, [(-40, 0)]⟩, [4088]⟩
  have hAbi24 : lowerPrivate alCtx x ((STACK_MEM_LO + 4096) + signExt16 (-40)) :=
    Or.inl ⟨alNodes[3],
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      0, call3, none, -40, rfl, rfl, rfl, rfl, List.mem_cons_self, 0, by decide,
      by simp [x, LowerReachSafety.witnessInput]⟩
  have hOutside16 := (liveStackAlloc_outside_lowerPrivate (x := x) hLay hDep hAlc hClk hDisj hLo hHi
    hTrack hBump hLive16).2
  exact ⟨hBundle, by decide +kernel, by decide +kernel, by decide +kernel, hAbi24, hOutside16,
    cursorConditions_of_replay hBundle hLo hHi hAl hTrack hBump hAcc (fun _ _ => extraSyscallSafe_nil rfl _ _)⟩
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReachEndToEnd."
end LeanSVM.Compiler.LowerReachEndToEnd
