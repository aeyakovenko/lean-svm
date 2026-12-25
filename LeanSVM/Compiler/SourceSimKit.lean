/-
  LeanSVM.Compiler.SourceSimKit (`lean-svm#127` DSL-vs-Proof-Code):
  Reusable source-simulation & allocation-free `NamedFrontendTcb` discharge toolkit for
  `FullCursorReplayCertificate → LeanSVM.Svm.ChainRefines` proofs.

  Provides:
  - `SafeMonoState` / `SafePath`: deterministic small-step trace carrying account-memory load
    safety with transitivity (`SafePath.trans`) for recursive/looping `MonoProgram`s.
  - Generic `evalRhs` simulation lemmas for `rawLoadU64`, `rawStoreU64`, and `UInt64`
    arithmetic/comparison primitives (`add`, `sub`, `decEq`, `decLe`, `decLt`).
  - `NamedFrontendTcb.ofAllocFreeNoSha`: one-shot allocation-free, zero-SHA frontend TCB
    constructor discharging `monoTrackable`, `srcBumpReady`, `extraSyscalls`, `boundaryAddrs`,
    and `sourceCorrespondence` from a single `SafePath` + `SolanaM.runEntry` equivalence.
-/
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.SourceSimKit

open LeanSVM SBPF Verify Compiler Proofs LowerObservation LowerSource LowerSemantics
open EntrypointSemantics LowerCertificate LowerReachEndToEnd ExecutionContract ProgramRefinement
open StrictElfDischargeCursor

/-! ## 1. Account-Memory Load Safety & Composable Deterministic Paths -/

/-- The `n` slice descriptors at `p`, and the bytes each one names, lie in account memory. -/
def SlicesAccount (s : SvmState) (p : UInt64) : Nat → Prop
  | 0 => True
  | n + 1 => BytesInAccountMem p 8 ∧ BytesInAccountMem (p + 8) 8 ∧
    BytesInAccountMem (s.readU64 p) (s.readU64 (p + 8)).toNat ∧ SlicesAccount s (p + 16) n

/-- State-level account-memory confinement for any `loadOps` primitive step, and for the bytes
    a `sol_set_return_data` or `sol_sha256` call reads. -/
def SafeMonoStateW (W : MonoState → Ptr → Nat → Prop) (s : MonoState) : Prop :=
  (∀ dst fn args body env k mc w addr,
    s = .running (.letBind dst (.app fn args) body) env k mc →
    loadOps.lookup fn = some w → args.head?.bind (evalAtom env) = some (.scalar addr) →
    BytesInAccountMem addr (memSizeNat w) ∨ W s addr (memSizeNat w)) ∧
  (∀ dst args body env k mc xs a,
    s = .running (.letBind dst (.externCall "sol_set_return_data" args) body) env k mc →
    evalAtoms env args = some xs → sysArgs xs = some a → a.2.1 ≤ MAX_RETURN_DATA → a.2.1 ≠ 0 →
    BytesInAccountMem a.1 a.2.1.toNat) ∧
  (∀ dst args body env k mc p n out,
    s = .running (.letBind dst (.externCall "sol_sha256" args) body) env k mc →
    evalAtoms env args = some [.scalar p, .scalar n, .scalar out] →
    SlicesAccount { mem := mc.mem } p n.toNat)

/-- The stack window of programs without stack loads: empty. -/
abbrev noWindow : MonoState → Ptr → Nat → Prop := fun _ _ _ => False

/-- Loads read account memory only. -/
abbrev SafeMonoState (s : MonoState) : Prop := SafeMonoStateW noWindow s

/-- Computable syntactic check: does the head of `c` carry a `SafeMonoState` obligation? -/
def codeIsLoad : MonoCode → Bool
  | .letBind _ (.app fn _) _ => (loadOps.lookup fn).isSome
  | .letBind _ (.externCall sym _) _ => sym == "sol_set_return_data" || sym == "sol_sha256"
  | _ => false

theorem safe_not_load {W : MonoState → Ptr → Nat → Prop} {c : MonoCode} {e : MonoEnv}
    {k : List MonoFrame} {mc : MonoMach}
    (h : codeIsLoad c = false) : SafeMonoStateW W (.running c e k mc) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ hm hLk _ => ?_, fun _ _ _ _ _ _ _ _ hm _ _ _ _ => ?_,
    fun _ _ _ _ _ _ _ _ _ hm _ => ?_⟩
  · cases (MonoState.running.inj hm).1
    simp only [codeIsLoad, hLk, Option.isSome_some, Bool.true_eq_false] at h
  · cases (MonoState.running.inj hm).1
    simp only [codeIsLoad, beq_self_eq_true, Bool.true_or, Bool.true_eq_false] at h
  · cases (MonoState.running.inj hm).1
    simp only [codeIsLoad, beq_self_eq_true, Bool.or_true, Bool.true_eq_false] at h

theorem safe_load8 {W : MonoState → Ptr → Nat → Prop} {dst vp vs : MonoVar} {body : MonoCode}
    {e : MonoEnv} {k : List MonoFrame} {mc : MonoMach} {addr : UInt64}
    (hP : e.vars vp = some (.scalar addr)) (hAcc : BytesInAccountMem addr 8) :
    SafeMonoStateW W (.running (.letBind dst (.app `LeanSVM.rawLoadU64 [.var vp, .var vs]) body) e k mc) := by
  refine ⟨?_, (fun _ _ _ _ _ _ _ _ hm _ _ _ _ => by cases (MonoState.running.inj hm).1),
    (fun _ _ _ _ _ _ _ _ _ hm _ => by cases (MonoState.running.inj hm).1)⟩
  intro _ _ _ _ _ _ _ w addr' hm hLk hArg
  obtain ⟨hC, rfl, _, _⟩ := MonoState.running.inj hm
  cases hC
  rw [show loadOps.lookup `LeanSVM.rawLoadU64 = some .b8 from rfl] at hLk
  cases hLk
  simp only [List.head?_cons, Option.bind_some, evalAtom, hP, Option.some.injEq,
    MonoVal.scalar.injEq] at hArg
  exact .inl (hArg ▸ hAcc)

theorem safe_halted {W : MonoState → Ptr → Nat → Prop} (y : Output) : SafeMonoStateW W (.halted y) :=
  ⟨fun _ _ _ _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ _ _ _ h => (nomatch h),
    fun _ _ _ _ _ _ _ _ _ h => nomatch h⟩

/-- Composable deterministic `MonoStep` path where every visited running state satisfies
    `SafeMonoStateW W`. Supports `trans` for recursive/looping helper calls. -/
inductive SafePathW (W : MonoState → Ptr → Nat → Prop) (m : MonoProgram) (ro : MonoRodata) :
    MonoState → MonoState → Prop where
  | refl (s) : SafePathW W m ro s s
  | cons {a b c} : SafeMonoStateW W a → MonoStep m ro a b → SafePathW W m ro b c → SafePathW W m ro a c

/-- The path of programs whose loads all read account memory. -/
abbrev SafePath (m : MonoProgram) (ro : MonoRodata) : MonoState → MonoState → Prop :=
  SafePathW noWindow m ro

theorem SafePathW.trans {W : MonoState → Ptr → Nat → Prop} {m : MonoProgram} {ro : MonoRodata}
    {a b c : MonoState} (p : SafePathW W m ro a b) (q : SafePathW W m ro b c) : SafePathW W m ro a c := by
  induction p with
  | refl => exact q
  | cons ha hab _ ih => exact .cons ha hab (ih q)

theorem SafePathW.toStar {W : MonoState → Ptr → Nat → Prop} {m : MonoProgram} {ro : MonoRodata}
    {a b : MonoState} (p : SafePathW W m ro a b) : MonoStepStar m ro a b := by
  induction p with
  | refl s => exact .refl s
  | cons _ hab _ ih => exact .step hab ih

theorem SafePathW.all_safe {W : MonoState → Ptr → Nat → Prop} {m : MonoProgram} {ro : MonoRodata}
    {a b : MonoState} (p : SafePathW W m ro a b) (hHalt : ∀ s', ¬ MonoStep m ro b s')
    (hb : SafeMonoStateW W b) : ∀ st, MonoStepStar m ro a st → SafeMonoStateW W st := by
  induction p with
  | refl s =>
    intro st hst
    cases hst with
    | refl => exact hb
    | step h _ => exact (hHalt _ h).elim
  | cons ha hab _ ih =>
    intro st hst
    cases hst with
    | refl => exact ha
    | step h1 h2 =>
      rw [← monoStep_deterministic hab h1] at h2
      exact ih hHalt hb st h2

/-! ## 2. Generic `evalRhs` Simulation Lemmas -/

theorem u64_and_mask (a : UInt64) : a &&& 0xFFFFFFFFFFFFFFFF = a :=
  UInt64.eq_of_toBitVec_eq BitVec.and_allOnes

theorem evalRhs_rawLoadU64 {m : MonoProgram} {ro : MonoRodata} (e : MonoEnv) (mc : MonoMach)
    (vp vs : MonoVar) (ptr : UInt64)
    (hP : e.vars vp = some (.scalar ptr)) (hS : e.vars vs = some .erased)
    (hDecl : findDecl m `LeanSVM.rawLoadU64 = none) :
    evalRhs m ro e mc (.app `LeanSVM.rawLoadU64 [.var vp, .var vs]) =
      .val (okVal (.scalar (loadBytes mc.mem ptr .b8))) mc := by
  simp only [evalRhs, evalAtoms, evalAtom, hP, hS, Bind.bind, Option.bind, Pure.pure,
    hDecl, evalPrim, evalMemPrim, loadOps, List.lookup, rtArgs]
  rfl

theorem evalRhs_rawStoreU64 {m : MonoProgram} {ro : MonoRodata} (e : MonoEnv) (mc : MonoMach)
    (vp vv vs : MonoVar) (ptr val : UInt64)
    (hP : e.vars vp = some (.scalar ptr)) (hV : e.vars vv = some (.scalar val))
    (hS : e.vars vs = some .erased)
    (hDecl : findDecl m `LeanSVM.rawStoreU64 = none) :
    evalRhs m ro e mc (.app `LeanSVM.rawStoreU64 [.var vp, .var vv, .var vs]) =
      .val (okVal .erased) { mc with mem := storeBytes mc.mem ptr .b8 val } := by
  simp only [evalRhs, evalAtoms, evalAtom, hP, hV, hS, Bind.bind, Option.bind, Pure.pure,
    hDecl, evalPrim, evalMemPrim, loadOps, storeOps, List.lookup, rtArgs]
  rfl

theorem evalRhs_scalarBin {m : MonoProgram} {ro : MonoRodata} (e : MonoEnv) (mc : MonoMach)
    (fn : Lean.Name) (va vb : MonoVar) (a b : UInt64) (f : UInt64 → UInt64 → UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b))
    (hDecl : findDecl m fn = none) (hLk : scalarBinOps.lookup fn = some f) :
    evalRhs m ro e mc (.app fn [.var va, .var vb]) = .val (.scalar (f a b)) mc := by
  simp only [evalRhs, evalAtoms, evalAtom, hA, hB, Bind.bind, Option.bind, Pure.pure,
    hDecl, evalPrim, hLk]

theorem evalRhs_u64_decEq {m : MonoProgram} {ro : MonoRodata} (e : MonoEnv) (mc : MonoMach)
    (va vb : MonoVar) (a b : UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b))
    (hDecl : findDecl m `UInt64.decEq = none) :
    evalRhs m ro e mc (.app `UInt64.decEq [.var va, .var vb]) =
      .val (.scalar (boolW (a == b))) mc := by
  simpa only [u64_and_mask] using evalRhs_scalarBin e mc `UInt64.decEq va vb a b
    (fun x y => boolW ((x &&& 0xFFFFFFFFFFFFFFFF) == (y &&& 0xFFFFFFFFFFFFFFFF))) hA hB hDecl rfl

theorem evalRhs_u64_decLe {m : MonoProgram} {ro : MonoRodata} (e : MonoEnv) (mc : MonoMach)
    (va vb : MonoVar) (a b : UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b))
    (hDecl : findDecl m `UInt64.decLe = none) :
    evalRhs m ro e mc (.app `UInt64.decLe [.var va, .var vb]) =
      .val (.scalar (boolW (decide (a ≤ b)))) mc := by
  simpa only [u64_and_mask] using evalRhs_scalarBin e mc `UInt64.decLe va vb a b
    (fun x y => boolW (decide ((x &&& 0xFFFFFFFFFFFFFFFF) ≤ (y &&& 0xFFFFFFFFFFFFFFFF))))
    hA hB hDecl rfl

theorem evalRhs_u64_decLt {m : MonoProgram} {ro : MonoRodata} (e : MonoEnv) (mc : MonoMach)
    (va vb : MonoVar) (a b : UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b))
    (hDecl : findDecl m `UInt64.decLt = none) :
    evalRhs m ro e mc (.app `UInt64.decLt [.var va, .var vb]) =
      .val (.scalar (boolW (decide (a < b)))) mc := by
  simpa only [u64_and_mask] using evalRhs_scalarBin e mc `UInt64.decLt va vb a b
    (fun x y => boolW (decide ((x &&& 0xFFFFFFFFFFFFFFFF) < (y &&& 0xFFFFFFFFFFFFFFFF))))
    hA hB hDecl rfl

theorem evalRhs_u64_add {m : MonoProgram} {ro : MonoRodata} (e : MonoEnv) (mc : MonoMach)
    (va vb : MonoVar) (a b : UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b))
    (hDecl : findDecl m `UInt64.add = none) :
    evalRhs m ro e mc (.app `UInt64.add [.var va, .var vb]) = .val (.scalar (a + b)) mc := by
  simpa only [u64_and_mask] using evalRhs_scalarBin e mc `UInt64.add va vb a b
    (fun x y => (x + y) &&& 0xFFFFFFFFFFFFFFFF) hA hB hDecl rfl

theorem evalRhs_u64_sub {m : MonoProgram} {ro : MonoRodata} (e : MonoEnv) (mc : MonoMach)
    (va vb : MonoVar) (a b : UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b))
    (hDecl : findDecl m `UInt64.sub = none) :
    evalRhs m ro e mc (.app `UInt64.sub [.var va, .var vb]) = .val (.scalar (a - b)) mc := by
  simpa only [u64_and_mask] using evalRhs_scalarBin e mc `UInt64.sub va vb a b
    (fun x y => (x - y) &&& 0xFFFFFFFFFFFFFFFF) hA hB hDecl rfl

theorem writeU64_eq_with_mem (s : SvmState) (a v : UInt64) :
    s.writeU64 a v = { s with mem := storeBytes s.mem a .b8 v } := by
  have hW := CompileProofs.svmState_writeU64_eq_storeBytes s a v
  cases s
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8] at hW ⊢
  rw [← hW]

/-- Evaluate `s.readU64 base` from byte-level agreement with `data` at offset `off`. -/
theorem readU64_of_mem_eq (s : SvmState) (base : UInt64) (data : ByteArray) (off : Nat)
    (hByte : ∀ i : Nat, i < 8 → s.mem (base + UInt64.ofNat i) = byteArrayRead data (off + i)) :
    s.readU64 base =
      ((byteArrayRead data off).toUInt32 ||| (byteArrayRead data (off + 1)).toUInt32 <<< 8 |||
        (byteArrayRead data (off + 2)).toUInt32 <<< 16 |||
        (byteArrayRead data (off + 3)).toUInt32 <<< 24).toUInt64 |||
      (((byteArrayRead data (off + 4)).toUInt32 ||| (byteArrayRead data (off + 5)).toUInt32 <<< 8 |||
        (byteArrayRead data (off + 6)).toUInt32 <<< 16 |||
        (byteArrayRead data (off + 7)).toUInt32 <<< 24).toUInt64 <<< 32) := by
  have h0 : s.mem base = byteArrayRead data off := by
    have h := hByte 0 (by decide)
    rw [show base + UInt64.ofNat 0 = base from UInt64.add_zero base, Nat.add_zero] at h
    exact h
  have h1 : s.mem (base + 1) = byteArrayRead data (off + 1) := hByte 1 (by decide)
  have h2 : s.mem (base + 2) = byteArrayRead data (off + 2) := hByte 2 (by decide)
  have h3 : s.mem (base + 3) = byteArrayRead data (off + 3) := hByte 3 (by decide)
  have h4 : s.mem (base + 4) = byteArrayRead data (off + 4) := hByte 4 (by decide)
  have h5 : s.mem (base + 4 + 1) = byteArrayRead data (off + 5) := by
    rw [UInt64.add_assoc]
    exact hByte 5 (by decide)
  have h6 : s.mem (base + 4 + 2) = byteArrayRead data (off + 6) := by
    rw [UInt64.add_assoc]
    exact hByte 6 (by decide)
  have h7 : s.mem (base + 4 + 3) = byteArrayRead data (off + 7) := by
    rw [UInt64.add_assoc]
    exact hByte 7 (by decide)
  simp only [SvmState.readU64, SvmState.readU32, h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## 3. Standard Allocation-Free, Zero-SHA `NamedFrontendTcb` Constructor -/

/-- Computable check that no lowering node in `ctx` invokes a `MonoRhs.externCall` syscall. -/
def checkNoExternNodes (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n =>
    match n.srcCode with | .letBind _ (.externCall _ _) _ => false | _ => true

theorem no_sha_node_of_check {ctx : LowerCtx} (hNo : checkNoExternNodes ctx = true) :
    ∀ n ∈ ctx.cert.nodes.toList, ∀ dst args body,
      n.srcCode ≠ .letBind dst (.externCall "sol_sha256" args) body := by
  intro n hn dst args body hEq
  have h := List.all_eq_true.mp hNo n hn
  rw [hEq] at h
  exact Bool.false_ne_true h

/-- The source correspondence of a program given by one `SafePath` and its `SolanaM` result. -/
theorem sourceCorrespondence_of_path (c : FullCursorReplayCertificate) (dispatch : Entrypoint)
    (expected : (UInt64 → UInt8) → CompileProofs.SvmMeta → Output)
    (hHost : ∀ mem host, (expected mem host).finalHost = host)
    (hPath : ∀ x : Input, x.ptr = ACC_MEM_LO →
      SafePath c.lowerReplay.monoProg c.lowerReplay.rodata
        (MonoState.init c.lowerReplay.monoProg x) (.halted (expected x.initMem x.hostState)))
    (hRun : ∀ s : SvmState,
      let out := expected s.mem s.toMeta
      SolanaM.runEntry (dispatch ACC_MEM_LO) s = (out.retCode, { s with mem := out.finalMem })) :
    SourceCorrespondenceOn (fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
      dispatch c.lowerReplay.monoProg c.lowerReplay.rodata := by
  intro x s hi hP rc post hEntry
  have hEq := hRun s
  rw [hP.1.ptrEq] at hEntry
  rw [hEq] at hEntry
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEntry
  refine ⟨expected x.initMem x.hostState, (hPath x hP.1.ptrEq).toStar, ?_⟩
  have hOutEq : expected x.initMem x.hostState = expected s.mem s.toMeta := by
    rw [hi.1, hi.2.2]
  rw [hOutEq]
  exact OutputRep.of_exact rfl (hHost s.mem s.toMeta) rfl

/-- One-shot `NamedFrontendTcb` constructor for allocation-free, zero-syscall programs (such as
    `miniMatcherEntry` and `Percolator.Matcher`). Automatically discharges `monoTrackable`,
    `srcBumpReady`, `extraSyscalls`, `boundaryAddrs`, and `sourceCorrespondence` from a single
    `SafePath` and `SolanaM.runEntry` equivalence. -/
theorem namedFrontendTcb_of_allocFree_noExtern (c : FullCursorReplayCertificate)
    (dispatch : Entrypoint)
    (hFast : (checkNoAllocOrClockWith c.lowerReplay.regFacts.cert c.lowerReplay.ctx &&
      c.cursorBundle.loads.allowedStackLoadNodes.isEmpty &&
      c.cursorBundle.loads.allowedStackShaNodes.isEmpty) = true)
    (hNoAlloc : monoProgHasNoStackAlloc c.lowerReplay.monoProg = true)
    (hNoExtra : c.cursorBundle.loads.extraSyscallSyms = [])
    (hNoExt : checkNoExternNodes c.lowerReplay.ctx = true)
    (expected : (UInt64 → UInt8) → CompileProofs.SvmMeta → Output)
    (hHost : ∀ mem host, (expected mem host).finalHost = host)
    (hPath : ∀ x : Input, x.ptr = ACC_MEM_LO →
      SafePath c.lowerReplay.monoProg c.lowerReplay.rodata
        (MonoState.init c.lowerReplay.monoProg x) (.halted (expected x.initMem x.hostState)))
    (hRun : ∀ s : SvmState,
      let out := expected s.mem s.toMeta
      SolanaM.runEntry (dispatch ACC_MEM_LO) s = (out.retCode, { s with mem := out.finalMem }))
    (hErrNz : ∀ (x : Input) (s : SvmState) (errCode : UInt64) (post : SvmState),
      RuntimeInputContract x s → dispatch ACC_MEM_LO s = .err errCode post → errCode ≠ 0) :
    NamedFrontendTcb c dispatch :=
  { sourceCorrespondence := (sourceCorrespondence_of_path c dispatch expected hHost hPath hRun).orRefuses
    monoTrackable := fun h => Bool.noConfusion (h.symm.trans hFast)
    srcBumpReady := fun h => Bool.noConfusion (h.symm.trans hNoAlloc)
    boundaryAddrs := fun _ x _ hRic _ st hst => by
      have hSafe := (hPath x hRic.ptrEq).all_safe
        (fun _ h => nomatch h) (safe_halted _) st hst
      refine ⟨fun _ _ dst fn args body env k mc w addr hm hC hLk hArg =>
          Or.inl ((hSafe.1 dst fn args body env k mc w addr (hC ▸ hm) hLk hArg).resolve_right id),
        fun n hn dst args body _ _ _ _ _ _ _ hC _ =>
          (no_sha_node_of_check hNoExt n hn dst args body hC).elim⟩
    extraSyscalls := fun _ h => absurd hNoExtra h
    errNonZero := fun x s errCode post hRic _ hErr => hErrNz x s errCode post hRic hErr }

end LeanSVM.Compiler.SourceSimKit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SourceSimKit."
