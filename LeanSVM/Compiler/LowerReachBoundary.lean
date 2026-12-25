/- LeanSVM.Compiler.LowerReachBoundary — M13d (`#169` / `lean-svm#76`): boundary load & SHA-slice
   certificate (`BoundaryLoadCert`), stack/scratch disjointness checker, and visibility lemmas. -/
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
              decide (w = 40)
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
    (sourceAlign8 w).toNat ≤ mc0.host.stackSp.toNat ∧
    (mc0.host.stackSp - sourceAlign8 w).toNat ≤ p.toNat ∧ p.toNat + n ≤ mc0.host.stackSp.toNat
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
  (∀ dst sym args body env k mc xs callArgs rv mem host mem2,
    ms = .running (.letBind dst (.externCall sym args) body) env k mc → sym ∈ bcert.extraSyscallSyms →
    evalAtoms env args = some xs → sysArgs xs = some callArgs → MemAgreeOutside region mc.mem mem2 →
    solanaSyscallSem.call sym callArgs mc.mem mc.host = some (rv, mem, host) →
    ∃ mem', solanaSyscallSem.call sym callArgs mem2 mc.host = some (rv, mem', host) ∧
      MemAgreeOutside region mem mem') ∧
  -- and a refused call stays refused
  (∀ dst sym args body env k mc xs callArgs mem2,
    ms = .running (.letBind dst (.externCall sym args) body) env k mc → sym ∈ bcert.extraSyscallSyms →
    evalAtoms env args = some xs → sysArgs xs = some callArgs → MemAgreeOutside region mc.mem mem2 →
    solanaSyscallSem.call sym callArgs mc.mem mc.host = none →
    solanaSyscallSem.call sym callArgs mem2 mc.host = none)
theorem extraSyscallSafe_nil {bcert : BoundaryLoadCert} (hNil : bcert.extraSyscallSyms = [])
    (region : Ptr → Prop) (ms : MonoState) : ExtraSyscallSafe bcert region ms :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hMem => (nomatch (hNil ▸ hMem)),
    fun _ _ _ _ _ _ _ _ _ _ _ hMem => (nomatch (hNil ▸ hMem))⟩
theorem addr_add_toNat_bound {p : Ptr} {i n : Nat} (hNW : p.toNat + n ≤ 2 ^ 64) (hi : i < n) :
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
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReachEndToEnd."
end LeanSVM.Compiler.LowerReachEndToEnd
