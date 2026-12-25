/-
  LeanSVM.Svm.CertDumpClockProofTest (`lean-svm#127` P1.2):
  Proves that the auto-dumped Tier 2 `sol_get_clock_sysvar` certificate in
  `LeanSVM.Svm.CertDumpClockTest` (with `allowedStackLoadNodes := [19]`, 40-byte stack frame,
  explicit `(fcert := cursorBundle.frame)` `HostSafeCert`) has a genuinely inhabited
  `NamedFrontendTcb` and closes a **ZERO-PREMISE** `LeanSVM.Svm.ChainRefines` theorem strictly
  under `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Svm.CertDumpClockTest
import LeanSVM.Compiler.SourceSimKit
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Svm.CertDumpClockProofTest

open LeanSVM SBPF Verify Compiler Proofs LowerObservation LowerSource LowerSemantics
open EntrypointSemantics LowerCertificate LowerStackAlloc LowerReachAlloc LowerReachClock
open LowerReachEndToEnd ExecutionContract ProgramRefinement ProgramCallRefinement
open StrictElfDischargeCursor SourceSimKit LeanSVM.Svm.RealBytesChainProg
open LeanSVM.Svm.CertDumpClockTest

private abbrev sp1 : UInt64 := sbpfInitStackSp - sourceAlign8 40

private def clockPostState (s : SvmState) : SvmState :=
  ((((s.writeU64 sp1 s.slot).writeU64 (sp1 + 8) s.epochStartTimestamp).writeU64
    (sp1 + 16) s.epoch).writeU64 (sp1 + 24) s.leaderScheduleEpoch).writeU64
    (sp1 + 32) s.unixTimestamp

private theorem sysGetClock_sp1 (s : SvmState) :
    sysGetClock sp1 s = .ok 0 (clockPostState s) := by
  unfold sysGetClock clockPostState
  simp only [show (sp1 == 0) = false from by decide,
    show (decide (sp1.toNat ≥ ACC_MEM_LO.toNat) || (sp1.toNat % 8 != 0)) = false from by decide,
    Bool.false_eq_true, ↓reduceIte]

private theorem clockPostState_toMeta (s : SvmState) : (clockPostState s).toMeta = s.toMeta := rfl

private theorem evalRhs_clock_sp1 (e : MonoEnv) (mc : MonoMach) (v : MonoVar)
    (hV : e.vars v = some (.scalar sp1)) :
    evalRhs monoProg monoRodata e mc (.externCall "sol_get_clock_sysvar" [.var v]) =
      .val (.scalar 0)
        { mc with mem := (clockPostState (SvmState.ofMemMeta mc.mem mc.host)).mem } := by
  simp only [evalRhs, evalAtoms, evalAtom, hV, Bind.bind, Option.bind, Pure.pure,
    sysArgs, CompileProofs.solanaSyscallSem, sysGetClock_sp1, clockPostState_toMeta]
  cases mc
  rename_i m h
  cases h
  rfl

private theorem evalRhs_alloc40 (e : MonoEnv) (mc : MonoMach) (vn vs : MonoVar)
    (hN : e.vars vn = some (.scalar 40)) (hS : e.vars vs = some .erased) :
    evalRhs monoProg monoRodata e mc (.app `LeanSVM.rawStackAlloc [.var vn, .var vs]) =
      .val (okVal (.scalar (mc.host.stackSp - sourceAlign8 40)))
        { mc with
          host := { mc.host with stackSp := mc.host.stackSp - sourceAlign8 40 } } := by
  simp only [evalRhs, evalAtoms, evalAtom, hN, hS, Bind.bind, Option.bind, Pure.pure,
    findDecl, monoProg, List.find?, evalPrim, evalMemPrim, loadOps, storeOps, rodataOps,
    List.lookup, rtArgs, sourceAlign8]
  rfl

private def StateOk (x : Input) (st : MonoState) : Prop :=
  (∀ c e k mc, st = .running c e k mc →
    (∃ nid, ReachableAllocNode fullCert.lowerReplay.ctx x nid [] st) ∧
    SrcBumpReady fullCert.cursorBundle.clock x st) ∧
  BoundaryAddrsInAccountMem fullCert.cursorBundle.loads fullCert.lowerReplay.ctx x st

private inductive TrackedPath (x : Input) : MonoState → MonoState → Prop where
  | refl (s) : TrackedPath x s s
  | cons {a b c} : StateOk x a → MonoStep monoProg monoRodata a b →
      TrackedPath x b c → TrackedPath x a c

private theorem TrackedPath.toStar {x : Input} {a b : MonoState} (p : TrackedPath x a b) :
    MonoStepStar monoProg monoRodata a b := by
  induction p with
  | refl s => exact .refl s
  | cons _ hab _ ih => exact .step hab ih

private theorem TrackedPath.all_ok {x : Input} {a b : MonoState} (p : TrackedPath x a b)
    (hHalt : ∀ s', ¬ MonoStep monoProg monoRodata b s') (hb : StateOk x b) :
    ∀ st, MonoStepStar monoProg monoRodata a st → StateOk x st := by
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

private theorem no_sha_clock :
    ∀ n ∈ fullCert.lowerReplay.ctx.cert.nodes.toList, ∀ dst args body,
      n.srcCode ≠ .letBind dst (.externCall "sol_sha256" args) body := by
  have hAll : (fullCert.lowerReplay.ctx.cert.nodes.toList.all fun n =>
      match n.srcCode with | .letBind _ (.externCall "sol_sha256" _) _ => false | _ => true) = true := by
    decide +kernel
  intro n hn dst args body hEq
  have h := List.all_eq_true.mp hAll n hn
  rw [hEq] at h
  exact Bool.false_ne_true h

private theorem stateOk_halted (x : Input) (y : Output) : StateOk x (.halted y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ h
    cases h

private theorem bump_ok_sp0 {x : Input} {c : MonoCode} {e : MonoEnv} {k : List MonoFrame}
    {mem : UInt64 → UInt8} {host : CompileProofs.SvmMeta} (hSp : x.initStackSp = sbpfInitStackSp)
    (hH : host.stackSp = sbpfInitStackSp) :
    SrcBumpReady fullCert.cursorBundle.clock x (.running c e k ⟨mem, host⟩) := by
  intro _ _ _ _ h
  obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj h
  rw [hSp, show ({ mem := mem, host := host } : MonoMach).host.stackSp = sbpfInitStackSp from hH]
  change sbpfInitStackSp.toNat - 40 ≤ sbpfInitStackSp.toNat ∧
    sbpfInitStackSp.toNat ≤ sbpfInitStackSp.toNat ∧ sbpfInitStackSp.toNat % 8 = 0
  decide

private theorem bump_ok_sp1 {x : Input} {c : MonoCode} {e : MonoEnv} {k : List MonoFrame}
    {mem : UInt64 → UInt8} {host : CompileProofs.SvmMeta} (hSp : x.initStackSp = sbpfInitStackSp) :
    SrcBumpReady fullCert.cursorBundle.clock x (.running c e k ⟨mem, { host with stackSp := sp1 }⟩) := by
  intro _ _ _ _ h
  obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj h
  rw [hSp]
  change sbpfInitStackSp.toNat - 40 ≤ sp1.toNat ∧
    sp1.toNat ≤ sbpfInitStackSp.toNat ∧ sp1.toNat % 8 = 0
  decide

private theorem stateOk_nonload {x : Input} {nid : Nat} {c : MonoCode} {e : MonoEnv}
    {mc : MonoMach} (hr : ReachableAllocNode fullCert.lowerReplay.ctx x nid [] (.running c e [] mc))
    (hB : SrcBumpReady fullCert.cursorBundle.clock x (.running c e [] mc))
    (hNL : codeIsLoad c = false) : StateOk x (.running c e [] mc) :=
  ⟨fun _ _ _ _ _ => ⟨⟨nid, hr⟩, hB⟩,
   ⟨fun _ _ dst fn args body env k mc' w addr hm hC hLk hArg =>
      Or.inl (((safe_not_load (W := noWindow) hNL).1 dst fn args body env k mc' w addr
        (hC ▸ hm) hLk hArg).resolve_right id),
    fun n hn dst args body _ _ _ _ _ _ _ hC _ => (no_sha_clock n hn dst args body hC).elim⟩⟩

private theorem stateOk_accLoad {x : Input} {nid : Nat} {dst vp vs : MonoVar} {body : MonoCode}
    {e : MonoEnv} {mc : MonoMach} {addr : UInt64}
    (hr : ReachableAllocNode fullCert.lowerReplay.ctx x nid []
      (.running (.letBind dst (.app `LeanSVM.rawLoadU64 [.var vp, .var vs]) body) e [] mc))
    (hB : SrcBumpReady fullCert.cursorBundle.clock x
      (.running (.letBind dst (.app `LeanSVM.rawLoadU64 [.var vp, .var vs]) body) e [] mc))
    (hP : e.vars vp = some (.scalar addr)) (hAcc : BytesInAccountMem addr 8) :
    StateOk x (.running (.letBind dst (.app `LeanSVM.rawLoadU64 [.var vp, .var vs]) body) e [] mc) :=
  ⟨fun _ _ _ _ _ => ⟨⟨nid, hr⟩, hB⟩,
   ⟨fun _ _ dst' fn args body' env k mc' w addr' hm hC hLk hArg =>
      Or.inl (((safe_load8 (W := noWindow) hP hAcc).1 dst' fn args body' env k mc' w addr'
        (hC ▸ hm) hLk hArg).resolve_right id),
    fun n hn dst' args body' _ _ _ _ _ _ _ hC _ => (no_sha_clock n hn dst' args body' hC).elim⟩⟩

private theorem node19_id_of_code {nd : LowerNode}
    (hMem : nd ∈ lowerCert.nodes.toList)
    (hCode : nd.srcCode = (lowerCert.nodes[19]'(by decide)).srcCode) : nd.id = 19 := by
  have hAll : (lowerCert.nodes.toList.all fun n =>
      !(n.srcCode == (lowerCert.nodes[19]'(by decide)).srcCode) || n.id == 19) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hAll nd hMem
  simp only [hCode, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h

private def clockExpected (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta) : Output :=
  let n := loadBytes mem ACC_MEM_LO .b8
  if n = 0 then ⟨1, mem, host⟩
  else
    let dlen := loadBytes mem (ACC_MEM_LO + 88) .b8
    if dlen < 8 then ⟨2, mem, host⟩
    else
      let host1 := { host with stackSp := sp1 }
      let mem1 := (clockPostState (SvmState.ofMemMeta mem host1)).mem
      let slot := loadBytes mem1 sp1 .b8
      ⟨0, storeBytes mem1 (ACC_MEM_LO + 96) .b8 slot, host1⟩

private theorem clock_trackedPath (x : Input) (hPtr : x.ptr = ACC_MEM_LO)
    (hHost : x.hostState.stackSp = x.initStackSp) (hSp : x.initStackSp = sbpfInitStackSp) :
    TrackedPath x (MonoState.init monoProg x) (.halted (clockExpected x.initMem x.hostState)) := by
  have hH : x.hostState.stackSp = sbpfInitStackSp := hHost.trans hSp
  let mc0 : MonoMach := ⟨x.initMem, x.hostState⟩
  have hInit : MonoState.init monoProg x =
      .running (lowerCert.nodes[0]'(by decide)).srcCode
        (MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)) [] mc0 := by
    unfold MonoState.init monoProg lowerCert
    rw [hPtr]
    rfl
  rw [hInit]
  let n := loadBytes x.initMem ACC_MEM_LO .b8
  let dlen := loadBytes x.initMem (ACC_MEM_LO + 88) .b8
  let e0 := MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)
  let e1 := e0.bind 1 .erased
  let e2 := e1.bind 2 (okVal (.scalar n))
  let e3 := (e2.bind 3 (.scalar n)).bind 4 .erased
  let e4 := e3.bind 5 (.scalar 0)
  have hr0 : ReachableAllocNode fullCert.lowerReplay.ctx x 0 []
      (.running (lowerCert.nodes[0]'(by decide)).srcCode e0 [] mc0) := .init hInit rfl rfl hHost
  have hs01 : MonoStep monoProg monoRodata
      (.running (lowerCert.nodes[0]'(by decide)).srcCode e0 [] mc0)
      (.running (lowerCert.nodes[1]'(by decide)).srcCode e1 [] mc0) := .letVal rfl
  have hr1 : ReachableAllocNode fullCert.lowerReplay.ctx x 1 [] _ :=
    .stepLocal hr0 hs01 rfl (by decide) rfl rfl
  have hs12 : MonoStep monoProg monoRodata
      (.running (lowerCert.nodes[1]'(by decide)).srcCode e1 [] mc0)
      (.running (lowerCert.nodes[2]'(by decide)).srcCode e2 [] mc0) :=
    .letVal (evalRhs_rawLoadU64 e1 mc0 0 1 ACC_MEM_LO rfl rfl rfl)
  have hr2 : ReachableAllocNode fullCert.lowerReplay.ctx x 2 [] _ :=
    .stepLocal hr1 hs12 rfl (by decide) rfl rfl
  have hs23 : MonoStep monoProg monoRodata
      (.running (lowerCert.nodes[2]'(by decide)).srcCode e2 [] mc0)
      (.running (lowerCert.nodes[3]'(by decide)).srcCode e3 [] mc0) := .casesTake rfl
  have hr3 : ReachableAllocNode fullCert.lowerReplay.ctx x 3 [] _ :=
    .stepLocal hr2 hs23 rfl (by decide) rfl rfl
  have hs34 : MonoStep monoProg monoRodata
      (.running (lowerCert.nodes[3]'(by decide)).srcCode e3 [] mc0)
      (.running (lowerCert.nodes[4]'(by decide)).srcCode e4 [] mc0) := .letVal rfl
  have hr4 : ReachableAllocNode fullCert.lowerReplay.ctx x 4 [] _ :=
    .stepLocal hr3 hs34 rfl (by decide) rfl rfl
  have hs45 : MonoStep monoProg monoRodata
      (.running (lowerCert.nodes[4]'(by decide)).srcCode e4 [] mc0)
      (.running (lowerCert.nodes[5]'(by decide)).srcCode (e4.bind 6 (.scalar (boolW (n == 0)))) [] mc0) :=
    .letVal (evalRhs_u64_decEq e4 mc0 3 5 n 0 rfl rfl rfl)
  have hr5 : ReachableAllocNode fullCert.lowerReplay.ctx x 5 [] _ :=
    .stepLocal hr4 hs45 rfl (by decide) rfl rfl
  refine .cons (stateOk_nonload hr0 (bump_ok_sp0 hSp hH) rfl) hs01
    (.cons (stateOk_accLoad hr1 (bump_ok_sp0 hSp hH) rfl ⟨by decide, by decide⟩) hs12
    (.cons (stateOk_nonload hr2 (bump_ok_sp0 hSp hH) rfl) hs23
    (.cons (stateOk_nonload hr3 (bump_ok_sp0 hSp hH) rfl) hs34
    (.cons (stateOk_nonload hr4 (bump_ok_sp0 hSp hH) rfl) hs45 ?_))))
  by_cases hn : n = 0
  · simp only [clockExpected, n, hn, ↓reduceIte, beq_self_eq_true] at hr5 ⊢
    let e31 := e4.bind 6 (.scalar (boolW true))
    let e32 := e31.bind 7 (.scalar 1)
    let e33 := e32.bind 8 (.ctor 1 [.scalar 1, .erased])
    have hs5_31 : MonoStep monoProg monoRodata
        (.running (lowerCert.nodes[5]'(by decide)).srcCode e31 [] mc0)
        (.running (lowerCert.nodes[31]'(by decide)).srcCode e31 [] mc0) := .casesTake rfl
    have hr31 : ReachableAllocNode fullCert.lowerReplay.ctx x 31 [] _ :=
      .stepLocal hr5 hs5_31 rfl (by decide) rfl rfl
    have hs31_32 : MonoStep monoProg monoRodata
        (.running (lowerCert.nodes[31]'(by decide)).srcCode e31 [] mc0)
        (.running (lowerCert.nodes[32]'(by decide)).srcCode e32 [] mc0) := .letVal rfl
    have hr32 : ReachableAllocNode fullCert.lowerReplay.ctx x 32 [] _ :=
      .stepLocal hr31 hs31_32 rfl (by decide) rfl rfl
    have hs32_33 : MonoStep monoProg monoRodata
        (.running (lowerCert.nodes[32]'(by decide)).srcCode e32 [] mc0)
        (.running (lowerCert.nodes[33]'(by decide)).srcCode e33 [] mc0) := .letVal rfl
    have hr33 : ReachableAllocNode fullCert.lowerReplay.ctx x 33 [] _ :=
      .stepLocal hr32 hs32_33 rfl (by decide) rfl rfl
    exact .cons (stateOk_nonload hr5 (bump_ok_sp0 hSp hH) rfl) hs5_31
      (.cons (stateOk_nonload hr31 (bump_ok_sp0 hSp hH) rfl) hs31_32
      (.cons (stateOk_nonload hr32 (bump_ok_sp0 hSp hH) rfl) hs32_33
      (.cons (stateOk_nonload hr33 (bump_ok_sp0 hSp hH) rfl) (.retTop rfl) (.refl _))))
  · rw [beq_false_of_ne hn] at hr5 ⊢
    let e6 := e4.bind 6 (.scalar (boolW false))
    let e7 := e6.bind 7 (.scalar 88)
    let e8 := e7.bind 8 (.scalar (ACC_MEM_LO + 88))
    let e9 := e8.bind 9 (okVal (.scalar dlen))
    let e10 := (e9.bind 10 (.scalar dlen)).bind 11 .erased
    let e11 := e10.bind 12 (.scalar 8)
    have hs5_6 : MonoStep monoProg monoRodata
        (.running (lowerCert.nodes[5]'(by decide)).srcCode e6 [] mc0)
        (.running (lowerCert.nodes[6]'(by decide)).srcCode e6 [] mc0) := .casesTake rfl
    have hr6 : ReachableAllocNode fullCert.lowerReplay.ctx x 6 [] _ :=
      .stepLocal hr5 hs5_6 rfl (by decide) rfl rfl
    have hs6_7 : MonoStep monoProg monoRodata
        (.running (lowerCert.nodes[6]'(by decide)).srcCode e6 [] mc0)
        (.running (lowerCert.nodes[7]'(by decide)).srcCode e7 [] mc0) := .letVal rfl
    have hr7 : ReachableAllocNode fullCert.lowerReplay.ctx x 7 [] _ :=
      .stepLocal hr6 hs6_7 rfl (by decide) rfl rfl
    have hs7_8 : MonoStep monoProg monoRodata
        (.running (lowerCert.nodes[7]'(by decide)).srcCode e7 [] mc0)
        (.running (lowerCert.nodes[8]'(by decide)).srcCode e8 [] mc0) :=
      .letVal (evalRhs_u64_add e7 mc0 0 7 ACC_MEM_LO 88 rfl rfl rfl)
    have hr8 : ReachableAllocNode fullCert.lowerReplay.ctx x 8 [] _ :=
      .stepLocal hr7 hs7_8 rfl (by decide) rfl rfl
    have hs8_9 : MonoStep monoProg monoRodata
        (.running (lowerCert.nodes[8]'(by decide)).srcCode e8 [] mc0)
        (.running (lowerCert.nodes[9]'(by decide)).srcCode e9 [] mc0) :=
      .letVal (evalRhs_rawLoadU64 e8 mc0 8 4 (ACC_MEM_LO + 88) rfl rfl rfl)
    have hr9 : ReachableAllocNode fullCert.lowerReplay.ctx x 9 [] _ :=
      .stepLocal hr8 hs8_9 rfl (by decide) rfl rfl
    have hs9_10 : MonoStep monoProg monoRodata
        (.running (lowerCert.nodes[9]'(by decide)).srcCode e9 [] mc0)
        (.running (lowerCert.nodes[10]'(by decide)).srcCode e10 [] mc0) := .casesTake rfl
    have hr10 : ReachableAllocNode fullCert.lowerReplay.ctx x 10 [] _ :=
      .stepLocal hr9 hs9_10 rfl (by decide) rfl rfl
    have hs10_11 : MonoStep monoProg monoRodata
        (.running (lowerCert.nodes[10]'(by decide)).srcCode e10 [] mc0)
        (.running (lowerCert.nodes[11]'(by decide)).srcCode e11 [] mc0) := .letVal rfl
    have hr11 : ReachableAllocNode fullCert.lowerReplay.ctx x 11 [] _ :=
      .stepLocal hr10 hs10_11 rfl (by decide) rfl rfl
    have hs11_12 : MonoStep monoProg monoRodata
        (.running (lowerCert.nodes[11]'(by decide)).srcCode e11 [] mc0)
        (.running (lowerCert.nodes[12]'(by decide)).srcCode
          (e11.bind 13 (.scalar (boolW (decide (dlen < 8))))) [] mc0) :=
      .letVal (evalRhs_u64_decLt e11 mc0 10 12 dlen 8 rfl rfl rfl)
    have hr12 : ReachableAllocNode fullCert.lowerReplay.ctx x 12 [] _ :=
      .stepLocal hr11 hs11_12 rfl (by decide) rfl rfl
    refine .cons (stateOk_nonload hr5 (bump_ok_sp0 hSp hH) rfl) hs5_6
      (.cons (stateOk_nonload hr6 (bump_ok_sp0 hSp hH) rfl) hs6_7
      (.cons (stateOk_nonload hr7 (bump_ok_sp0 hSp hH) rfl) hs7_8
      (.cons (stateOk_accLoad hr8 (bump_ok_sp0 hSp hH) rfl ⟨by decide, by decide⟩) hs8_9
      (.cons (stateOk_nonload hr9 (bump_ok_sp0 hSp hH) rfl) hs9_10
      (.cons (stateOk_nonload hr10 (bump_ok_sp0 hSp hH) rfl) hs10_11
      (.cons (stateOk_nonload hr11 (bump_ok_sp0 hSp hH) rfl) hs11_12 ?_))))))
    by_cases hd : dlen < 8
    · simp only [clockExpected, n, dlen, hn, hd, decide_true, ↓reduceIte] at hr12 ⊢
      let e28 := e11.bind 13 (.scalar (boolW true))
      let e29 := e28.bind 14 (.scalar 2)
      let e30 := e29.bind 15 (.ctor 1 [.scalar 2, .erased])
      have hs12_28 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[12]'(by decide)).srcCode e28 [] mc0)
          (.running (lowerCert.nodes[28]'(by decide)).srcCode e28 [] mc0) := .casesTake rfl
      have hr28 : ReachableAllocNode fullCert.lowerReplay.ctx x 28 [] _ :=
        .stepLocal hr12 hs12_28 rfl (by decide) rfl rfl
      have hs28_29 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[28]'(by decide)).srcCode e28 [] mc0)
          (.running (lowerCert.nodes[29]'(by decide)).srcCode e29 [] mc0) := .letVal rfl
      have hr29 : ReachableAllocNode fullCert.lowerReplay.ctx x 29 [] _ :=
        .stepLocal hr28 hs28_29 rfl (by decide) rfl rfl
      have hs29_30 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[29]'(by decide)).srcCode e29 [] mc0)
          (.running (lowerCert.nodes[30]'(by decide)).srcCode e30 [] mc0) := .letVal rfl
      have hr30 : ReachableAllocNode fullCert.lowerReplay.ctx x 30 [] _ :=
        .stepLocal hr29 hs29_30 rfl (by decide) rfl rfl
      exact .cons (stateOk_nonload hr12 (bump_ok_sp0 hSp hH) rfl) hs12_28
        (.cons (stateOk_nonload hr28 (bump_ok_sp0 hSp hH) rfl) hs28_29
        (.cons (stateOk_nonload hr29 (bump_ok_sp0 hSp hH) rfl) hs29_30
        (.cons (stateOk_nonload hr30 (bump_ok_sp0 hSp hH) rfl) (.retTop rfl) (.refl _))))
    · simp only [clockExpected, n, dlen, hn, hd, decide_false, ↓reduceIte] at hr12 ⊢
      let host1 := { x.hostState with stackSp := sp1 }
      let mc1 : MonoMach := ⟨x.initMem, host1⟩
      let mem1 := (clockPostState (SvmState.ofMemMeta x.initMem host1)).mem
      let mc2 : MonoMach := ⟨mem1, host1⟩
      let slot := loadBytes mem1 sp1 .b8
      let mc3 : MonoMach := ⟨storeBytes mem1 (ACC_MEM_LO + 96) .b8 slot, host1⟩
      let e13 := e11.bind 13 (.scalar (boolW false))
      let e14 := e13.bind 14 (.scalar 40)
      let e15 := e14.bind 15 (okVal (.scalar sp1))
      let e16 := (e15.bind 16 (.scalar sp1)).bind 17 .erased
      let e17 := e16.bind 18 (.scalar 0)
      let e18 := e17.bind 18 (.ctor 0 [.scalar 0, .erased])
      let e19 := (e18.bind 19 (.scalar 0)).bind 20 .erased
      let e20 := e19.bind 21 (okVal (.scalar slot))
      let e21 := (e20.bind 22 (.scalar slot)).bind 23 .erased
      let e22 := e21.bind 24 (.scalar 96)
      let e23 := e22.bind 25 (.scalar (ACC_MEM_LO + 96))
      let e24 := e23.bind 26 (okVal .erased)
      let e25 := (e24.bind 27 .erased).bind 28 .erased
      let e26 := e25.bind 29 (.ctor 0 [])
      let e27 := e26.bind 30 (.ctor 0 [.ctor 0 [], .erased])
      have hs12_13 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[12]'(by decide)).srcCode e13 [] mc0)
          (.running (lowerCert.nodes[13]'(by decide)).srcCode e13 [] mc0) := .casesTake rfl
      have hr13 : ReachableAllocNode fullCert.lowerReplay.ctx x 13 [] _ :=
        .stepLocal hr12 hs12_13 rfl (by decide) rfl rfl
      have hs13_14 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[13]'(by decide)).srcCode e13 [] mc0)
          (.running (lowerCert.nodes[14]'(by decide)).srcCode e14 [] mc0) := .letVal rfl
      have hr14 : ReachableAllocNode fullCert.lowerReplay.ctx x 14 [] _ :=
        .stepLocal hr13 hs13_14 rfl (by decide) rfl rfl
      have hs14_15 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[14]'(by decide)).srcCode e14 [] mc0)
          (.running (lowerCert.nodes[15]'(by decide)).srcCode e15 [] mc1) :=
        .letVal (by
          rw [evalRhs_alloc40 e14 mc0 14 11 rfl rfl, show mc0.host.stackSp = sbpfInitStackSp from hH])
      have hr15 : ReachableAllocNode fullCert.lowerReplay.ctx x 15 [] _ :=
        .stepLocal hr14 hs14_15 rfl (by decide) rfl rfl
      have hs15_16 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[15]'(by decide)).srcCode e15 [] mc1)
          (.running (lowerCert.nodes[16]'(by decide)).srcCode e16 [] mc1) := .casesTake rfl
      have hr16 : ReachableAllocNode fullCert.lowerReplay.ctx x 16 [] _ :=
        .stepLocal hr15 hs15_16 rfl (by decide) rfl rfl
      have hs16_17 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[16]'(by decide)).srcCode e16 [] mc1)
          (.running (lowerCert.nodes[17]'(by decide)).srcCode e17 [] mc2) :=
        .letVal (evalRhs_clock_sp1 e16 mc1 16 rfl)
      have hr17 : ReachableAllocNode fullCert.lowerReplay.ctx x 17 [] _ :=
        .stepLocal hr16 hs16_17 rfl (by decide) rfl rfl
      have hs17_18 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[17]'(by decide)).srcCode e17 [] mc2)
          (.running (lowerCert.nodes[18]'(by decide)).srcCode e18 [] mc2) := .letVal rfl
      have hr18 : ReachableAllocNode fullCert.lowerReplay.ctx x 18 [] _ :=
        .stepLocal hr17 hs17_18 rfl (by decide) rfl rfl
      have hs18_19 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[18]'(by decide)).srcCode e18 [] mc2)
          (.running (lowerCert.nodes[19]'(by decide)).srcCode e19 [] mc2) := .casesTake rfl
      have hr19 : ReachableAllocNode fullCert.lowerReplay.ctx x 19 [] _ :=
        .stepLocal hr18 hs18_19 rfl (by decide) rfl rfl
      have hs19_20 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[19]'(by decide)).srcCode e19 [] mc2)
          (.running (lowerCert.nodes[20]'(by decide)).srcCode e20 [] mc2) :=
        .letVal (evalRhs_rawLoadU64 e19 mc2 16 20 sp1 rfl rfl rfl)
      have hr20 : ReachableAllocNode fullCert.lowerReplay.ctx x 20 [] _ :=
        .stepLocal hr19 hs19_20 rfl (by decide) rfl rfl
      have hs20_21 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[20]'(by decide)).srcCode e20 [] mc2)
          (.running (lowerCert.nodes[21]'(by decide)).srcCode e21 [] mc2) := .casesTake rfl
      have hr21 : ReachableAllocNode fullCert.lowerReplay.ctx x 21 [] _ :=
        .stepLocal hr20 hs20_21 rfl (by decide) rfl rfl
      have hs21_22 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[21]'(by decide)).srcCode e21 [] mc2)
          (.running (lowerCert.nodes[22]'(by decide)).srcCode e22 [] mc2) := .letVal rfl
      have hr22 : ReachableAllocNode fullCert.lowerReplay.ctx x 22 [] _ :=
        .stepLocal hr21 hs21_22 rfl (by decide) rfl rfl
      have hs22_23 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[22]'(by decide)).srcCode e22 [] mc2)
          (.running (lowerCert.nodes[23]'(by decide)).srcCode e23 [] mc2) :=
        .letVal (evalRhs_u64_add e22 mc2 0 24 ACC_MEM_LO 96 rfl rfl rfl)
      have hr23 : ReachableAllocNode fullCert.lowerReplay.ctx x 23 [] _ :=
        .stepLocal hr22 hs22_23 rfl (by decide) rfl rfl
      have hs23_24 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[23]'(by decide)).srcCode e23 [] mc2)
          (.running (lowerCert.nodes[24]'(by decide)).srcCode e24 [] mc3) :=
        .letVal (evalRhs_rawStoreU64 e23 mc2 25 22 23 (ACC_MEM_LO + 96) slot rfl rfl rfl rfl)
      have hr24 : ReachableAllocNode fullCert.lowerReplay.ctx x 24 [] _ :=
        .stepLocal hr23 hs23_24 rfl (by decide) rfl rfl
      have hs24_25 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[24]'(by decide)).srcCode e24 [] mc3)
          (.running (lowerCert.nodes[25]'(by decide)).srcCode e25 [] mc3) := .casesTake rfl
      have hr25 : ReachableAllocNode fullCert.lowerReplay.ctx x 25 [] _ :=
        .stepLocal hr24 hs24_25 rfl (by decide) rfl rfl
      have hs25_26 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[25]'(by decide)).srcCode e25 [] mc3)
          (.running (lowerCert.nodes[26]'(by decide)).srcCode e26 [] mc3) := .letVal rfl
      have hr26 : ReachableAllocNode fullCert.lowerReplay.ctx x 26 [] _ :=
        .stepLocal hr25 hs25_26 rfl (by decide) rfl rfl
      have hs26_27 : MonoStep monoProg monoRodata
          (.running (lowerCert.nodes[26]'(by decide)).srcCode e26 [] mc3)
          (.running (lowerCert.nodes[27]'(by decide)).srcCode e27 [] mc3) := .letVal rfl
      have hr27 : ReachableAllocNode fullCert.lowerReplay.ctx x 27 [] _ :=
        .stepLocal hr26 hs26_27 rfl (by decide) rfl rfl
      have hSt19Ok : StateOk x (.running (lowerCert.nodes[19]'(by decide)).srcCode e19 [] mc2) := by
        refine ⟨fun _ _ _ _ _ => ⟨⟨19, hr19⟩, bump_ok_sp1 hSp⟩, ⟨?_, ?_⟩⟩
        · intro nd hNd dst fn args body env k mc' w addr hm hC hLk hArg
          obtain ⟨hCode, rfl, _, _⟩ := MonoState.running.inj hm
          have hId19 : nd.id = 19 := node19_id_of_code hNd hCode.symm
          cases hCode.trans hC
          rw [show loadOps.lookup `LeanSVM.rawLoadU64 = some .b8 from rfl] at hLk
          cases hLk
          have hAddrEq : addr = sp1 := (MonoVal.scalar.inj (Option.some.inj hArg)).symm
          subst hAddrEq
          refine Or.inr ⟨by rw [hId19]
                            decide, ?_⟩
          have hTo14 : MonoStepStar monoProg monoRodata (MonoState.init monoProg x)
              (.running (lowerCert.nodes[14]'(by decide)).srcCode e14 [] mc0) := by
            rw [beq_false_of_ne hn] at hs45
            simp only [hd, decide_false] at hs11_12
            rw [hInit]
            exact .step hs01 (.step hs12 (.step hs23 (.step hs34 (.step hs45 (.step hs5_6
              (.step hs6_7 (.step hs7_8 (.step hs8_9 (.step hs9_10 (.step hs10_11
              (.step hs11_12 (.step hs12_13 (.step hs13_14 (.refl _))))))))))))))
          exact ⟨14, lowerCert.nodes[14]'(by decide), 15, .var 14, 40, [.var 11],
            (lowerCert.nodes[15]'(by decide)).srcCode, e14, [], mc0,
            .running (lowerCert.nodes[15]'(by decide)).srcCode e15 [] mc1,
            rfl, rfl, rfl, by decide, hTo14, hs14_15,
            .step hs15_16 (.step hs16_17 (.step hs17_18 (.step hs18_19 (.refl _)))),
            show (sourceAlign8 40).toNat ≤ x.hostState.stackSp.toNat from hH ▸ by decide,
            show (x.hostState.stackSp - sourceAlign8 40).toNat ≤ sp1.toNat from hH ▸ Nat.le_refl _,
            show sp1.toNat + 8 ≤ x.hostState.stackSp.toNat from hH ▸ by decide⟩
        · intro nd hNd dst args body _ _ _ _ _ _ _ hC _
          exact (no_sha_clock nd hNd dst args body hC).elim
      exact .cons (stateOk_nonload hr12 (bump_ok_sp0 hSp hH) rfl) hs12_13
        (.cons (stateOk_nonload hr13 (bump_ok_sp0 hSp hH) rfl) hs13_14
        (.cons (stateOk_nonload hr14 (bump_ok_sp0 hSp hH) rfl) hs14_15
        (.cons (stateOk_nonload hr15 (bump_ok_sp1 hSp) rfl) hs15_16
        (.cons (stateOk_nonload hr16 (bump_ok_sp1 hSp) rfl) hs16_17
        (.cons (stateOk_nonload hr17 (bump_ok_sp1 hSp) rfl) hs17_18
        (.cons (stateOk_nonload hr18 (bump_ok_sp1 hSp) rfl) hs18_19
        (.cons hSt19Ok hs19_20
        (.cons (stateOk_nonload hr20 (bump_ok_sp1 hSp) rfl) hs20_21
        (.cons (stateOk_nonload hr21 (bump_ok_sp1 hSp) rfl) hs21_22
        (.cons (stateOk_nonload hr22 (bump_ok_sp1 hSp) rfl) hs22_23
        (.cons (stateOk_nonload hr23 (bump_ok_sp1 hSp) rfl) hs23_24
        (.cons (stateOk_nonload hr24 (bump_ok_sp1 hSp) rfl) hs24_25
        (.cons (stateOk_nonload hr25 (bump_ok_sp1 hSp) rfl) hs25_26
        (.cons (stateOk_nonload hr26 (bump_ok_sp1 hSp) rfl) hs26_27
        (.cons (stateOk_nonload hr27 (bump_ok_sp1 hSp) rfl) (.retTop rfl) (.refl _))))))))))))))))

private theorem clock_run_eq (s : SvmState) (hSp : s.stackSp = sbpfInitStackSp) :
    let out := clockExpected s.mem s.toMeta
    SolanaM.runEntry (clockCertFixtureEntry ACC_MEM_LO) s =
      (out.retCode, { s with mem := out.finalMem, stackSp := out.finalHost.stackSp }) := by
  have hR0 := CompileProofs.svmState_readU64_eq_loadBytes s ACC_MEM_LO
  have hR88 := CompileProofs.svmState_readU64_eq_loadBytes s (ACC_MEM_LO + 88)
  dsimp only [SolanaM.runEntry, clockCertFixtureEntry, rawLoadU64, Bind.bind, SolanaM.bind, clockExpected]
  rw [hR0]
  by_cases hn : loadBytes s.mem ACC_MEM_LO .b8 = 0
  · simp only [hn, beq_self_eq_true, ↓reduceIte, SolanaM.fail]
    rfl
  · simp only [hn, beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte, rawLoadU64, SolanaM.bind]
    rw [hR88]
    by_cases hd : loadBytes s.mem (ACC_MEM_LO + 88) .b8 < 8
    · simp only [hd, ↓reduceIte, SolanaM.fail]
      rfl
    · simp only [hd, ↓reduceIte, rawStackAlloc, SolanaM.bind, getClock, hSp]
      have hAlign : sbpfInitStackSp - ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8) = sp1 := rfl
      rw [hAlign, sysGetClock_sp1]
      dsimp only [rawLoadU64, rawStoreU64, SolanaM.bind, SolanaM.pure, Pure.pure]
      have hOf : SvmState.ofMemMeta s.mem { s.toMeta with stackSp := sp1 } = { s with stackSp := sp1 } := by
        cases s
        rfl
      rw [hOf, CompileProofs.svmState_readU64_eq_loadBytes, writeU64_eq_with_mem]
      rfl

private theorem clockExpected_toMeta (s : SvmState) :
    (clockExpected s.mem s.toMeta).finalHost =
      { s with
        mem := (clockExpected s.mem s.toMeta).finalMem,
        stackSp := (clockExpected s.mem s.toMeta).finalHost.stackSp }.toMeta := by
  unfold clockExpected
  by_cases hn : loadBytes s.mem ACC_MEM_LO .b8 = 0
  · simp only [hn, ↓reduceIte]
    rfl
  · by_cases hd : loadBytes s.mem (ACC_MEM_LO + 88) .b8 < 8
    · simp only [hn, hd, ↓reduceIte]
      rfl
    · simp only [hn, hd, ↓reduceIte]
      rfl

/-- Every source run of the clock fixture is a halting `MonoProgram` run. -/
theorem clockCertFixture_sourceCorr :
    ExecutionContract.SourceCorrespondenceOn (fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
      clockCertFixtureEntry fullCert.lowerReplay.monoProg fullCert.lowerReplay.rodata := by
  intro x s hi hP rc post hEntry
  have hSpS : s.stackSp = sbpfInitStackSp := hi.2.1.symm.trans hP.2
  have hEq := clock_run_eq s hSpS
  rw [hP.1.ptrEq] at hEntry
  rw [hEq] at hEntry
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEntry
  refine ⟨clockExpected x.initMem x.hostState,
    (clock_trackedPath x hP.1.ptrEq hP.1.inputRep.host_stackSp hP.2).toStar, ?_⟩
  have hOutEq : clockExpected x.initMem x.hostState = clockExpected s.mem s.toMeta := by
    rw [hi.1, hi.2.2]
  rw [hOutEq]
  exact OutputRep.of_exact rfl (clockExpected_toMeta s) rfl

/-- Fully closed `NamedFrontendTcb` for the auto-dumped Tier 2 clock certificate
    (`allowedStackLoadNodes := [19]` genuinely exercised via `BytesInLiveStackAlloc`). -/
theorem clockCertFixture_frontendTcb : NamedFrontendTcb fullCert clockCertFixtureEntry :=
  { sourceCorrespondence := clockCertFixture_sourceCorr.orRefuses
    monoTrackable := fun _ x _ hRic hSp _ _ _ _ hst =>
      let ⟨nid, hr⟩ := ((clock_trackedPath x hRic.ptrEq hRic.inputRep.host_stackSp hSp).all_ok
        (fun _ h => nomatch h) (stateOk_halted x _) _ hst).1 _ _ _ _ rfl |>.1
      ⟨nid, [], hr⟩
    srcBumpReady := fun _ x _ hRic hSp st hst =>
      match st with
      | .running c e k mc =>
        (((clock_trackedPath x hRic.ptrEq hRic.inputRep.host_stackSp hSp).all_ok
          (fun _ h => nomatch h) (stateOk_halted x _) _ hst).1 c e k mc rfl).2
      | .halted _ => fun _ _ _ _ h => nomatch h
      | .trapped => fun _ _ _ _ h => nomatch h
    boundaryAddrs := fun _ x _ hRic hSp st hst =>
      ((clock_trackedPath x hRic.ptrEq hRic.inputRep.host_stackSp hSp).all_ok
        (fun _ h => nomatch h) (stateOk_halted x _) st hst).2
    extraSyscalls := fun _ h => absurd rfl h
    errNonZero := fun _ s errCode post hRic hSp hErr => by
      have hSpS : s.stackSp = sbpfInitStackSp := hRic.inputRep.2.1.symm.trans hSp
      dsimp only [clockCertFixtureEntry, rawLoadU64, Bind.bind, SolanaM.bind] at hErr
      cases hn : (s.readU64 ACC_MEM_LO == 0)
      · simp only [hn, Bool.false_eq_true, ↓reduceIte, rawLoadU64, SolanaM.bind] at hErr
        by_cases hd : s.readU64 (ACC_MEM_LO + 88) < 8
        · simp only [hd, ↓reduceIte, SolanaM.fail] at hErr
          cases hErr
          decide
        · simp only [hd, ↓reduceIte, rawStackAlloc, SolanaM.bind, getClock, hSpS] at hErr
          have hAlign : sbpfInitStackSp - ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8) = sp1 := rfl
          rw [hAlign, sysGetClock_sp1] at hErr
          simp only [rawLoadU64, rawStoreU64, SolanaM.pure, Pure.pure] at hErr
          cases hErr
      · simp only [hn, ↓reduceIte, SolanaM.fail] at hErr
        cases hErr
        decide }

/-- **ZERO-PREMISE** `ChainRefines` theorem for the auto-dumped Tier 2 `sol_get_clock_sysvar`
    certificate (`CertDumpClockTest`), proving `NamedFrontendTcb` is genuinely inhabited. -/
theorem clockCertFixture_chainRefines :
    LeanSVM.Svm.ChainRefines fullCert.elfBytes fullCert.elfReplay.textChunk.bytes
      fullCert.optReplay.optProg.rodata 0 (fun cpi => cpi = defaultCpiHandler) clockCertFixtureEntry :=
  chainRefines_of_tcb clockCertFixture_frontendTcb fun x s h hs =>
    clockCertFixture_sourceCorr.never_refuses x s h.inputRep ⟨h, hs⟩

end LeanSVM.Svm.CertDumpClockProofTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.CertDumpClockProofTest."
