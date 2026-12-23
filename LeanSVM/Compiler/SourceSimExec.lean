/-
  LeanSVM.Compiler.SourceSimExec (`lean-svm#127`):
  Symbolic execution of compiled `MonoProgram`s along `SourceSimKit.SafePath`.

  `svm_source_sim` (`SourceSimulationGen`) matches the source `SolanaM` term against the lowered
  code shape by shape. The executor here runs the lowered code alone, splitting on the branch
  conditions the code computes, and only evaluates the source program at the leaves, so helper
  calls, join points, state-token arguments and `SvmStep` re-wrapping need no matching rules.

  One `SafeEntry` proof yields BOTH frontend obligations of `NamedFrontendTcb`:
  `sourceCorrespondence` (`SafeEntry.sourceCorrespondence`) and `boundaryAddrs`
  (`SafeEntry.boundaryAddrs`). Tactic: `svm_safe_exec` (`SourceSimExecTac`).
-/
import LeanSVM.Compiler.SourceSimKit
import LeanSVM.Compiler.SourceSimulation
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.SourceSimExec

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerSource LowerSemantics
open EntrypointSemantics LowerCertificate LowerReachEndToEnd ExecutionContract ProgramRefinement
open StrictElfDischargeCursor SourceSimKit

/-! ## 1. Source-Indexed Machine States and Outcomes -/

/-- The lowered machine registers that represent the source state `s`. -/
def machOf (s : SvmState) : MonoMach := ⟨s.mem, s.toMeta, s.stackSp⟩

/-- Observable outcome of a source result under `SolanaM.runEntry`'s return-code encoding. -/
def outOf {α : Type} : SvmStep α → Output
  | .ok _ s => ⟨0, s.mem, s.toMeta⟩
  | .err e s => ⟨if e == 0 then Err.customBase else e, s.mem, s.toMeta⟩

theorem require_apply (cond : Bool) (code : UInt64) (s : SvmState) :
    SolanaM.require cond code s = if cond = true then .ok () s else .err code s := by
  cases cond
  all_goals rfl

/-! ## 2. One-Step Execution Rules -/

variable {W : MonoState → Ptr → Nat → Prop} {m : MonoProgram} {ro : MonoRodata} {e : MonoEnv}
  {k : MonoKont} {mc : MonoMach}
  {t : MonoState} {y : Output}

theorem exec_let {v : MonoVar} {rhs : MonoRhs} {body : MonoCode} {x : MonoVal}
    (hPure : codeIsLoad (.letBind v rhs body) = false) (h : evalRhs m ro e mc rhs = .val x mc)
    (next : SafePathW W m ro (.running body (e.bind v x) k mc) t) :
    SafePathW W m ro (.running (.letBind v rhs body) e k mc) t :=
  .cons (safe_not_load hPure) (.letVal h) next

theorem exec_call {v : MonoVar} {rhs : MonoRhs} {body cb : MonoCode} {e' : MonoEnv}
    (hPure : codeIsLoad (.letBind v rhs body) = false) (h : evalRhs m ro e mc rhs = .call cb e')
    (next : SafePathW W m ro (.running cb e' (.call v body e :: k) mc) t) :
    SafePathW W m ro (.running (.letBind v rhs body) e k mc) t :=
  .cons (safe_not_load hPure) (.letCall h) next

theorem exec_jp {j : MonoVar} {ps : List MonoVar} {jb body : MonoCode}
    (next : SafePathW W m ro (.running body (e.bindJp j ps jb) k mc) t) :
    SafePathW W m ro (.running (.jp j ps jb body) e k mc) t :=
  .cons (safe_not_load rfl) .jpDef next

theorem exec_jmp {j : MonoVar} {args : List MonoAtom} {e' : MonoEnv} {b : MonoCode}
    (h : jmpTarget e j args = some (e', b))
    (next : SafePathW W m ro (.running b e' k mc) t) :
    SafePathW W m ro (.running (.jmp j args) e k mc) t :=
  .cons (safe_not_load rfl) (.jmp h) next

theorem exec_cases {v : MonoVar} {alts : List (Nat × List MonoVar × MonoCode)}
    {dflt : Option MonoCode} {e' : MonoEnv} {b : MonoCode}
    (h : casesTarget e v alts dflt = some (e', b))
    (next : SafePathW W m ro (.running b e' k mc) t) :
    SafePathW W m ro (.running (.cases v alts dflt) e k mc) t :=
  .cons (safe_not_load rfl) (.casesTake h) next

theorem exec_cases_bool {v : MonoVar} {c : Bool} {kF kT : MonoCode} {dflt : Option MonoCode}
    (hV : e.vars v = some (.scalar (boolW c)))
    (onTrue : c = true → SafePathW W m ro (.running kT e k mc) t)
    (onFalse : c = false → SafePathW W m ro (.running kF e k mc) t) :
    SafePathW W m ro (.running (.cases v [(0, [], kF), (1, [], kT)] dflt) e k mc) t := by
  cases c with
  | true => exact exec_cases (by simp [casesTarget, hV, boolW, selectAlt, bindAll]) (onTrue rfl)
  | false => exact exec_cases (by simp [casesTarget, hV, boolW, selectAlt, bindAll]) (onFalse rfl)

theorem exec_retFrame {v dst : MonoVar} {body : MonoCode} {e0 : MonoEnv} {x : MonoVal}
    (h : e.vars v = some x)
    (next : SafePathW W m ro (.running body (e0.bind dst x) k mc) t) :
    SafePathW W m ro (.running (.ret v) e (.call dst body e0 :: k) mc) t :=
  .cons (safe_not_load rfl) (.retFrame h) next

theorem exec_retTop {v : MonoVar} {x : MonoVal} {r : UInt64}
    (hV : e.vars v = some x) (hR : entryCode x = some r) (hOut : y = ⟨r, mc.mem, mc.host⟩) :
    SafePathW W m ro (.running (.ret v) e [] mc) (.halted y) := by
  subst hOut
  exact .cons (safe_not_load rfl) (.retTop (by rw [hV]
                                               exact hR)) (.refl _)

/-! ## 3. Account-Memory Loads and Stores

The runtime state token is whatever atom the compiler passed (`.var s` or `.erased`): the rules
only constrain the evaluated argument list. -/

/-- Scalar widths of `rawLoadU*` / `rawStoreU*`. -/
inductive Width where | b1 | b2 | b4 | b8

def Width.size : Width → MemSize
  | .b1 => .b1 | .b2 => .b2 | .b4 => .b4 | .b8 => .b8

def Width.loadFn : Width → Lean.Name
  | .b1 => `LeanSVM.rawLoadU8 | .b2 => `LeanSVM.rawLoadU16
  | .b4 => `LeanSVM.rawLoadU32 | .b8 => `LeanSVM.rawLoadU64

def Width.storeFn : Width → Lean.Name
  | .b1 => `LeanSVM.rawStoreU8 | .b2 => `LeanSVM.rawStoreU16
  | .b4 => `LeanSVM.rawStoreU32 | .b8 => `LeanSVM.rawStoreU64

/-- The loaded word, phrased with the reads the source program performs. -/
def Width.read : Width → SvmState → UInt64 → UInt64
  | .b1, s, p => (s.readU8 p).toUInt64
  | .b2, s, p => (s.readU16 p).toUInt64
  | .b4, s, p => (s.readU32 p).toUInt64
  | .b8, s, p => s.readU64 p

/-- The source state after storing the low bytes of `v`. -/
def Width.write : Width → SvmState → UInt64 → UInt64 → SvmState
  | .b1, s, p, v => s.writeU8 p v.toUInt8
  | .b2, s, p, v => s.writeU16 p v.toUInt16
  | .b4, s, p, v => s.writeU32 p v.toUInt32
  | .b8, s, p, v => s.writeU64 p v

theorem loadBytes_eq_read (w : Width) (s : SvmState) (p : UInt64) :
    loadBytes s.mem p w.size = w.read s p := by
  cases w
  · exact (svmState_readU8_eq_loadBytes s p).symm
  · exact (svmState_readU16_eq_loadBytes s p).symm
  · exact (svmState_readU32_eq_loadBytes s p).symm
  · exact (svmState_readU64_eq_loadBytes s p).symm

private theorem write_eq_ofStore (w : Width) (s : SvmState) (p v : UInt64) :
    machOf (w.write s p v) = { machOf s with mem := storeBytes s.mem p w.size v } := by
  have h1 : storeBytes s.mem p .b1 v.toUInt8.toUInt64 = storeBytes s.mem p .b1 v := by
    have hA : v.toUInt8.toUInt64.toUInt8 = v.toUInt8 := by
      apply UInt8.toNat_inj.mp
      simp only [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_mod]
    funext a
    simp only [storeBytes, hA]
  have h2 : storeBytes s.mem p .b2 v.toUInt16.toUInt64 = storeBytes s.mem p .b2 v := by
    have hA : v.toUInt16.toUInt64.toUInt8 = v.toUInt8 := by
      apply UInt8.toNat_inj.mp
      simp only [UInt64.toNat_toUInt8, UInt16.toNat_toUInt64, UInt64.toNat_toUInt16]
      omega
    have hB : (v.toUInt16.toUInt64 >>> 8).toUInt8 = (v >>> 8).toUInt8 := by
      apply UInt8.toNat_inj.mp
      simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt16.toNat_toUInt64,
        UInt64.toNat_toUInt16, Nat.shiftRight_eq_div_pow, show (8 : UInt64).toNat % 64 = 8 from rfl]
      omega
    funext a
    simp only [storeBytes, hA, hB]
  have h4 : storeBytes s.mem p .b4 v.toUInt32.toUInt64 = storeBytes s.mem p .b4 v := by
    have hA : v.toUInt32.toUInt64.toUInt8 = v.toUInt8 := by
      apply UInt8.toNat_inj.mp
      simp only [UInt64.toNat_toUInt8, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
      omega
    have hSh : ∀ n : UInt64, n = 8 ∨ n = 16 ∨ n = 24 →
        (v.toUInt32.toUInt64 >>> n).toUInt8 = (v >>> n).toUInt8 := by
      intro n hn
      apply UInt8.toNat_inj.mp
      rcases hn with rfl | rfl | rfl
      all_goals
        simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64,
          UInt64.toNat_toUInt32, Nat.shiftRight_eq_div_pow,
          show (8 : UInt64).toNat % 64 = 8 from rfl, show (16 : UInt64).toNat % 64 = 16 from rfl,
          show (24 : UInt64).toNat % 64 = 24 from rfl]
        omega
    funext a
    simp only [storeBytes, hA, hSh 8 (.inl rfl), hSh 16 (.inr (.inl rfl)), hSh 24 (.inr (.inr rfl))]
  cases w
  · have hM := (svmState_writeU8_eq_storeBytes s p v.toUInt8).trans h1
    simp only [Width.write, Width.size, machOf, MonoMach.mk.injEq]
    exact ⟨hM, rfl, rfl⟩
  · have hM := (svmState_writeU16_eq_storeBytes s p v.toUInt16).trans h2
    simp only [Width.write, Width.size, machOf, MonoMach.mk.injEq]
    exact ⟨hM, rfl, rfl⟩
  · have hM := (svmState_writeU32_eq_storeBytes s p v.toUInt32).trans h4
    simp only [Width.write, Width.size, machOf, MonoMach.mk.injEq]
    exact ⟨hM, rfl, rfl⟩
  · have hM := svmState_writeU64_eq_storeBytes s p v
    simp only [Width.write, Width.size, machOf, MonoMach.mk.injEq]
    exact ⟨hM, rfl, rfl⟩

private theorem loadOps_width (w : Width) : loadOps.lookup w.loadFn = some w.size := by
  cases w
  all_goals rfl

/-- A load is safe when its bytes are account memory or lie in the stack window. -/
theorem safe_appLoad (w : Width) {v : MonoVar} {args : List MonoAtom} {body : MonoCode} {p : UInt64}
    (hArgs : evalAtoms e args = some [.scalar p, .erased])
    (hAcc : BytesInAccountMem p (memSizeNat w.size) ∨
      W (.running (.letBind v (.app w.loadFn args) body) e k mc) p (memSizeNat w.size)) :
    SafeMonoStateW W (.running (.letBind v (.app w.loadFn args) body) e k mc) := by
  refine ⟨?_, (fun _ _ _ _ _ _ _ _ hm _ _ _ _ => by cases (MonoState.running.inj hm).1),
    (fun _ _ _ _ _ _ _ _ _ hm _ => by cases (MonoState.running.inj hm).1)⟩
  intro _ _ _ _ _ _ _ w' addr hm hLk hArg
  obtain ⟨hC, rfl, rfl, rfl⟩ := MonoState.running.inj hm
  cases hC
  rw [loadOps_width] at hLk
  cases hLk
  cases args with
  | nil => simp [evalAtoms] at hArgs
  | cons a as =>
    have hA : evalAtom e a = some (.scalar p) := by
      simp only [evalAtoms, Bind.bind, Option.bind] at hArgs
      cases hx : evalAtom e a with
      | none => simp [hx] at hArgs
      | some x =>
        cases hxs : evalAtoms e as with
        | none => simp [hx, hxs] at hArgs
        | some xs =>
          simp only [hx, hxs, Pure.pure, Option.some.injEq, List.cons.injEq] at hArgs
          rw [hArgs.1]
    simp only [List.head?_cons, Option.bind_some, hA, Option.some.injEq,
      MonoVal.scalar.injEq] at hArg
    exact hArg ▸ hAcc

theorem evalRhs_appLoad (w : Width) {args : List MonoAtom} {p : UInt64} {s : SvmState}
    (hNo : findDecl m w.loadFn = none) (hArgs : evalAtoms e args = some [.scalar p, .erased]) :
    evalRhs m ro e (machOf s) (.app w.loadFn args) =
      .val (okVal (.scalar (w.read s p))) (machOf s) := by
  rw [← loadBytes_eq_read]
  cases w
  all_goals
    simp only [Width.loadFn] at hNo ⊢
    simp only [evalRhs, hArgs, hNo]
    rfl

/-- A load of account memory: the only account rule with a safety premise. -/
theorem exec_load (w : Width) {v : MonoVar} {args : List MonoAtom} {body : MonoCode}
    {p : UInt64} {s : SvmState} (hNo : findDecl m w.loadFn = none)
    (hArgs : evalAtoms e args = some [.scalar p, .erased])
    (hAcc : BytesInAccountMem p (memSizeNat w.size))
    (next : SafePathW W m ro
      (.running body (e.bind v (okVal (.scalar (w.read s p)))) k (machOf s)) t) :
    SafePathW W m ro (.running (.letBind v (.app w.loadFn args) body) e k (machOf s))
      t :=
  .cons (safe_appLoad w hArgs (.inl hAcc)) (.letVal (evalRhs_appLoad w hNo hArgs)) next

theorem exec_store (w : Width) {v : MonoVar} {args : List MonoAtom} {body : MonoCode}
    {p val : UInt64} {s : SvmState} (hNo : findDecl m w.storeFn = none)
    (hArgs : evalAtoms e args = some [.scalar p, .scalar val, .erased])
    (next : SafePathW W m ro
      (.running body (e.bind v (okVal .erased)) k (machOf (w.write s p val))) t) :
    SafePathW W m ro (.running (.letBind v (.app w.storeFn args) body) e k (machOf s))
      t := by
  have hRhs : evalRhs m ro e (machOf s) (.app w.storeFn args) =
      .val (okVal .erased) (machOf (w.write s p val)) := by
    rw [write_eq_ofStore]
    cases w
    all_goals
      simp only [Width.storeFn] at hNo ⊢
      simp only [evalRhs, hArgs, hNo]
      rfl
  refine .cons (safe_not_load ?_) (.letVal hRhs) next
  cases w
  all_goals rfl

/-! ## 4. Mask Normal Forms

Lowered narrow-width operations work on zero-extended words and mask the result, and shifts mask
their count. These rewrite such words back to the source operations. -/

theorem u8_mask (x : UInt8) : x.toUInt64 &&& 0xFF = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
  exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 8).trans (Nat.mod_eq_of_lt x.toNat_lt)

theorem u16_mask (x : UInt16) : x.toUInt64 &&& 0xFFFF = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt16.toNat_toUInt64]
  exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 16).trans (Nat.mod_eq_of_lt x.toNat_lt)

theorem u32_mask (x : UInt32) : x.toUInt64 &&& 0xFFFFFFFF = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64]
  exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 32).trans (Nat.mod_eq_of_lt x.toNat_lt)

theorem u8_beq (a b : UInt8) : (a.toUInt64 == b.toUInt64) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp [UInt8.toUInt64_inj]

theorem u16_beq (a b : UInt16) : (a.toUInt64 == b.toUInt64) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp [UInt16.toUInt64_inj]

theorem u32_beq (a b : UInt32) : (a.toUInt64 == b.toUInt64) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp [UInt32.toUInt64_inj]

private theorem shift_count (n : Nat) : (n &&& 63) % 64 = n % 64 := by
  rw [show n &&& 63 = n % 64 from Nat.and_two_pow_sub_one_eq_mod n 6, Nat.mod_mod]

theorem u64_shl_mask (a b : UInt64) : a <<< (b &&& 63) = a <<< b := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_and,
    show (63 : UInt64).toNat = 63 from rfl, shift_count]

theorem u64_shr_mask (a b : UInt64) : a >>> (b &&& 63) = a >>> b := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_and,
    show (63 : UInt64).toNat = 63 from rfl, shift_count]

theorem ite_app (c : Prop) [Decidable c] {α : Type} (f g : SolanaM α) (s : SvmState) :
    (if c then f else g) s = if c then f s else g s := by
  split
  all_goals rfl

/-! ## 5. Both Frontend Obligations from One Execution -/

/-- Every admitted source state has a load-safe lowered execution of the entry body whose
    observable outcome is that of the source dispatcher. -/
def SafeEntry (m : MonoProgram) (ro : MonoRodata) (param : MonoVar) (body : MonoCode)
    (Adm : SvmState → Prop) (f : Entrypoint) : Prop :=
  ∀ s : SvmState, Adm s →
    SafePath m ro (.running body (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) [] (machOf s))
      (.halted (outOf (f ACC_MEM_LO s)))

private theorem init_eq {m : MonoProgram} {param : MonoVar} {body : MonoCode}
    (hEntry : findDecl m m.entry = some ⟨m.entry, [param], body⟩) {x : Input} {s : SvmState}
    (hIn : InputRep x s) (hPtr : x.ptr = ACC_MEM_LO) :
    MonoState.init m x =
      .running body (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) [] (machOf s) := by
  have hM : (⟨x.initMem, x.hostState, x.initStackSp⟩ : MonoMach) = machOf s := by
    simp only [machOf, MonoMach.mk.injEq]
    exact ⟨hIn.1, hIn.2.2, hIn.2.1⟩
  rw [← hM, ← hPtr]
  unfold MonoState.init
  rw [hEntry]
  rfl

theorem SafeEntry.sourceCorrespondence {m : MonoProgram} {ro : MonoRodata} {param : MonoVar}
    {body : MonoCode} {Adm : SvmState → Prop} {f : Entrypoint} {P : Input → SvmState → Prop}
    (h : SafeEntry m ro param body Adm f)
    (hEntry : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (hPtr : ∀ x s, P x s → x.ptr = ACC_MEM_LO) (hAdm : ∀ x s, InputRep x s → P x s → Adm s) :
    SourceCorrespondenceOn P f m ro := by
  intro x s hIn hP code s' hRun
  refine ⟨outOf (f ACC_MEM_LO s), ?_, ?_⟩
  · unfold MonoHalts
    rw [init_eq hEntry hIn (hPtr x s hP)]
    exact (h s (hAdm x s hIn hP)).toStar
  · rw [hPtr x s hP] at hRun
    unfold SolanaM.runEntry at hRun
    cases hC : f ACC_MEM_LO s with
    | ok u s1 =>
      rw [hC] at hRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRun
      exact OutputRep.of_exact rfl rfl rfl
    | err e s1 =>
      rw [hC] at hRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRun
      exact OutputRep.of_exact rfl rfl rfl

/-- Holds for any boundary certificate `bcert` and any lowering context without syscall nodes. -/
theorem SafeEntry.boundaryAddrs {m : MonoProgram} {ro : MonoRodata} {param : MonoVar}
    {body : MonoCode} {Adm : SvmState → Prop} {f : Entrypoint} {P : Input → SvmState → Prop}
    (h : SafeEntry m ro param body Adm f)
    (hEntry : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (hPtr : ∀ x s, P x s → x.ptr = ACC_MEM_LO) (hAdm : ∀ x s, InputRep x s → P x s → Adm s)
    (bcert : BoundaryLoadCert) (ctx : LowerCtx) (hNoExt : checkNoExternNodes ctx = true)
    (x : Input) (s : SvmState) (hIn : InputRep x s) (hP : P x s) :
    ∀ st, MonoStepStar m ro (MonoState.init m x) st → BoundaryAddrsInAccountMem bcert ctx x st := by
  intro st hst
  rw [init_eq hEntry hIn (hPtr x s hP)] at hst
  have hSafe := (h s (hAdm x s hIn hP)).all_safe (fun _ h => nomatch h) (safe_halted _) st hst
  exact ⟨fun _ _ dst fn args body env k mc w addr hm hC hLk hArg =>
      Or.inl ((hSafe.1 dst fn args body env k mc w addr (hC ▸ hm) hLk hArg).resolve_right id),
    fun n hn dst args body _ _ _ _ _ _ _ hC _ =>
      (no_sha_node_of_check hNoExt n hn dst args body hC).elim⟩

/-- `sourceCorrespondence` and `boundaryAddrs` exactly as `NamedFrontendTcb` states them. -/
theorem SafeEntry.frontendObligations {c : FullCursorReplayCertificate} {f : Entrypoint}
    {param : MonoVar} {body : MonoCode} {Adm : SvmState → Prop}
    (h : SafeEntry c.lowerReplay.monoProg c.lowerReplay.rodata param body Adm f)
    (hEntry : findDecl c.lowerReplay.monoProg c.lowerReplay.monoProg.entry =
      some ⟨c.lowerReplay.monoProg.entry, [param], body⟩)
    (hNoExt : checkNoExternNodes c.lowerReplay.ctx = true)
    (hAdm : ∀ x s, RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp → Adm s) :
    SourceCorrespondenceOn (fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
        f c.lowerReplay.monoProg c.lowerReplay.rodata ∧
      ∀ (x : Input) (s : SvmState), RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
        ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
          (MonoState.init c.lowerReplay.monoProg x) st →
          BoundaryAddrsInAccountMem c.cursorBundle.loads c.lowerReplay.ctx x st :=
  ⟨h.sourceCorrespondence hEntry (fun _ _ hP => hP.1.ptrEq) (fun x s _ hP => hAdm x s hP.1 hP.2),
    fun x s hR hSp =>
      h.boundaryAddrs (P := fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
        hEntry (fun _ _ hP => hP.1.ptrEq) (fun x s _ hP => hAdm x s hP.1 hP.2)
        c.cursorBundle.loads c.lowerReplay.ctx hNoExt x s hR.inputRep ⟨hR, hSp⟩⟩

end LeanSVM.Compiler.SourceSimExec

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SourceSimExec."
