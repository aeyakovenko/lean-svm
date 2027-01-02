/-
  The check that keeps a program with stack buffers away from the stack cell (lean-svm#173).

  The spill check and the host check run on the rewrite of the raw program (`CellNormal`), with frame certificates that
  have no spills. Its admissibility says that no load or store
  touches the cell; `CellClean` for the raw program follows.
-/
import LeanSVM.Compiler.CellCalls
import LeanSVM.Compiler.CellNormalSound
import LeanSVM.Compiler.LowerStackCell
import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Compiler.RuntimeFrameSafety
import LeanSVM.Compiler.AllocHostSafe
import LeanSVM.Svm.Chain
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.CellCheck

open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics EntrypointSemantics LowerProofs
open LowerCertificate LowerIRBridge ProgramRefinement ProgramMachine ProgramEndToEnd ProgramCallRefinement
open CertifiedAdmissibility ExecutionContract RuntimeFrameSafety SpillReachability RuntimeHostSafety
open StrictElfDischarge HostSafePrimitives HostSafeCert CompileProofs LowerStackCell
open LeanSVM.Compiler.Proofs ProgramBlockRefinement CellInvoke

/-- The frame certificate of `f` with no spill slots: the check runs on the IR, before registers are allocated. -/
def noSpill (f : Func) : FuncCert :=
  let c := buildFuncCert f
  { c with alloc := { c.alloc with totalStackBytes := ProgramBlockRefinement.fcBase c }, inCert := [], outCert := [] }

/-- Every call passes as many arguments as its helper takes. -/
def checkArity (p : Program) : Bool :=
  (p.entry :: p.helpers.toList).all fun f => f.blocks.toList.all fun b => b.stmts.toList.all fun s =>
    match s with
    | .call _ name args | .callTagWord _ _ name args => match findHelper? p.helpers.toList name with
      | some hf => args.size == hf.params.size
      | none => true
    | _ => true

/-- The certificate. Everything in it is computed and checked by evaluation. -/
structure RawCellCheck (target : Program) where
  norm : Program
  facts : List CellNormal.FuncFacts
  frame : FrameLayoutCert
  spill : SpillProgCert
  entryParam : VReg
  hNorm : CellNormal.checkNormal facts target norm = true
  hAllocates : norm.allocates = true
  hLayout : checkFrameLayout frame norm = true
  hFrames : checkCertFrames frame (noSpill norm.entry) (norm.helpers.toList.map noSpill) = true
  hSpill : checkSpillProgFrame frame (noSpill norm.entry) (norm.helpers.toList.map noSpill)
    (sbpfInitStackSp.toNat : Int) spill norm = true
  hParams : norm.entry.params = #[entryParam]
  hEnv : spill.entry.summary.calleeEntry = { entries := [(entryParam, .inputPtr 0 0)] }
  /-- Only host calls that read no memory: the logs of numbers, the clock and the rent. Where the last two write,
  `hSpill` has checked. -/
  hHost : checkHostSafeAlloc frame (noSpill norm.entry) (norm.helpers.toList.map noSpill)
    (sbpfInitStackSp.toNat : Int) spill norm = true
  hArity : checkArity norm = true
  hCerts : checkCertAllocMatch norm (noSpill norm.entry) (norm.helpers.toList.map noSpill) = true

/-! ## The host calls read no memory -/

/-- `t` is `s` with another memory: at each byte, the same value, or each one's old value. -/
private def Twin (m1 m2 : UInt64 → UInt8) (s t : SvmState) : Prop :=
  t = { s with mem := t.mem } ∧ ∀ a, s.mem a = t.mem a ∨ (s.mem a = m1 a ∧ t.mem a = m2 a)

private theorem Twin.writeU8 {m1 m2 : UInt64 → UInt8} {s t : SvmState} (h : Twin m1 m2 s t) (p : UInt64) (v : UInt8) :
    Twin m1 m2 (s.writeU8 p v) (t.writeU8 p v) := by
  refine ⟨?_, fun a => ?_⟩
  · have := h.1
    unfold SvmState.writeU8
    rw [this]
  · simp only [SvmState.writeU8]
    split
    · exact .inl rfl
    · exact h.2 a

private theorem Twin.writeU16 {m1 m2 : UInt64 → UInt8} {s t : SvmState} (h : Twin m1 m2 s t) (p : UInt64)
    (v : UInt16) : Twin m1 m2 (s.writeU16 p v) (t.writeU16 p v) :=
  (h.writeU8 _ _).writeU8 _ _

private theorem Twin.writeU32 {m1 m2 : UInt64 → UInt8} {s t : SvmState} (h : Twin m1 m2 s t) (p : UInt64)
    (v : UInt32) : Twin m1 m2 (s.writeU32 p v) (t.writeU32 p v) :=
  (h.writeU16 _ _).writeU16 _ _

private theorem Twin.writeU64 {m1 m2 : UInt64 → UInt8} {s t : SvmState} (h : Twin m1 m2 s t) (p v : UInt64) :
    Twin m1 m2 (s.writeU64 p v) (t.writeU64 p v) :=
  (h.writeU32 _ _).writeU32 _ _

private theorem Twin.writeBytes {m1 m2 : UInt64 → UInt8} : ∀ (bs : List UInt8) {s t : SvmState}, Twin m1 m2 s t →
    ∀ p : UInt64, Twin m1 m2 (s.writeBytes p bs) (t.writeBytes p bs)
  | [], _, _, h, _ => h
  | b :: bs, _, _, h, p => Twin.writeBytes bs (h.writeU8 p b) (p + 1)

/-- A program-address call reads the same seeds and program id from both memories, once its pointers pass the
runtime's test. -/
private def SameReads (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (env : SvmMeta)
    (m1 m2 : UInt64 → UInt8) : Prop :=
  (args.2.2.1 == 0 || args.2.1 > MAX_PDA_SEEDS || (args.2.1 != 0 && (args.1 == 0 || args.1.toNat % 8 != 0))) = false →
    decodeSignerSeedGroup m1 args.1 args.2.1.toNat = decodeSignerSeedGroup m2 args.1 args.2.1.toNat ∧
    (SvmState.ofMemMeta m1 env).readBytes args.2.2.1 32 = (SvmState.ofMemMeta m2 env).readBytes args.2.2.1 32

private theorem pda_guard {a b c : UInt64} (g1 : ¬ (c == 0 || b > MAX_PDA_SEEDS || (b != 0 && a == 0)) = true)
    (g2 : ¬ (b != 0 && a.toNat % 8 != 0) = true) :
    (c == 0 || b > MAX_PDA_SEEDS || (b != 0 && (a == 0 || a.toNat % 8 != 0))) = false := by
  revert g1 g2
  cases (c == 0) <;> cases (decide (b > MAX_PDA_SEEDS)) <;> cases (b != 0) <;> cases (a == 0) <;>
    cases (a.toNat % 8 != 0) <;> simp

/-- What the step relation sees of a syscall's result. -/
private def observed : SvmStep UInt64 → Option (UInt64 × (UInt64 → UInt8) × SvmMeta)
  | .ok rc s => some (rc, s.mem, s.toMeta)
  | .err _ _ => none

private theorem create_twin {m1 m2 : UInt64 → UInt8} {a b c d rc : UInt64} {s s' t : SvmState} (twin : Twin m1 m2 s t)
    (seeds : (c == 0 || b > MAX_PDA_SEEDS || (b != 0 && (a == 0 || a.toNat % 8 != 0))) = false →
      decodeSignerSeedGroup t.mem a b.toNat = decodeSignerSeedGroup s.mem a b.toNat ∧
        t.readBytes c 32 = s.readBytes c 32)
    (run : sysCreateProgramAddress a b c d s = .ok rc s') :
    ∃ t', sysCreateProgramAddress a b c d t = .ok rc t' ∧ Twin m1 m2 s' t' := by
  unfold sysCreateProgramAddress at run ⊢
  split at run
  · cases run
  rename_i g1
  split at run
  · cases run
  rename_i g2
  obtain ⟨hd, hp⟩ := seeds (pda_guard g1 g2)
  rw [ite_eq_right g1, ite_eq_right g2, hd, hp]
  split at run
  next => cases run
  next bytes _ =>
    dsimp only at run ⊢
    split at run
    next off =>
      rw [ite_eq_left off]
      split at run
      next => cases run
      next addr =>
        cases run
        exact ⟨_, ite_eq_right addr, twin.writeBytes _ _⟩
    next off =>
      cases run
      exact ⟨_, ite_eq_right off, twin⟩

private theorem find_twin {m1 m2 : UInt64 → UInt8} {a b c d e rc : UInt64} {s s' t : SvmState} (twin : Twin m1 m2 s t)
    (seeds : (c == 0 || b > MAX_PDA_SEEDS || (b != 0 && (a == 0 || a.toNat % 8 != 0))) = false →
      decodeSignerSeedGroup t.mem a b.toNat = decodeSignerSeedGroup s.mem a b.toNat ∧
        t.readBytes c 32 = s.readBytes c 32)
    (run : sysTryFindProgramAddress a b c d e s = .ok rc s') :
    ∃ t', sysTryFindProgramAddress a b c d e t = .ok rc t' ∧ Twin m1 m2 s' t' := by
  unfold sysTryFindProgramAddress at run ⊢
  split at run
  · cases run
  rename_i g
  obtain ⟨hd, hp⟩ := seeds (by simpa using g)
  rw [ite_eq_right g, hd]
  split at run
  next => cases run
  next bytes _ =>
    split at run
    next all =>
      cases run
      exact ⟨_, ite_eq_left all, twin⟩
    next all =>
      rw [ite_eq_right all]
      unfold tryFindPdaDecoded at run ⊢
      dsimp only at run ⊢
      rw [hp]
      generalize tryFindPda bytes (s.readBytes c 32) = found at run ⊢
      cases found with
      | none =>
        cases run
        exact ⟨_, rfl, twin⟩
      | some r =>
        obtain ⟨digest, bump⟩ := r
        unfold applyPdaResult at run ⊢
        dsimp only at run ⊢
        split at run
        next => cases run
        next out =>
          cases run
          exact ⟨_, ite_eq_right out, (twin.writeU8 _ _).writeBytes _ _⟩

/-- A program-address call run on two memories that agree where it reads: the same result, and at each byte the same
value or each memory's old one. -/
private theorem pda_twin {sym : String} (pda : PdaWitness.isPdaSym sym = true)
    {args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {m1 m2 : UInt64 → UInt8} {env env' : SvmMeta} {rv : UInt64}
    {mem1 : UInt64 → UInt8} (reads : SameReads args env m1 m2)
    (run : solanaSyscallSem.call sym args m1 env = some (rv, mem1, env')) :
    ∃ mem2, solanaSyscallSem.call sym args m2 env = some (rv, mem2, env') ∧
      ∀ a, mem1 a = mem2 a ∨ (mem1 a = m1 a ∧ mem2 a = m2 a) := by
  have start : Twin m1 m2 (SvmState.ofMemMeta m1 env) (SvmState.ofMemMeta m2 env) :=
    ⟨rfl, fun _ => .inr ⟨rfl, rfl⟩⟩
  have seeds : (args.2.2.1 == 0 || args.2.1 > MAX_PDA_SEEDS ||
        (args.2.1 != 0 && (args.1 == 0 || args.1.toNat % 8 != 0))) = false →
      decodeSignerSeedGroup (SvmState.ofMemMeta m2 env).mem args.1 args.2.1.toNat =
        decodeSignerSeedGroup (SvmState.ofMemMeta m1 env).mem args.1 args.2.1.toNat ∧
      (SvmState.ofMemMeta m2 env).readBytes args.2.2.1 32 = (SvmState.ofMemMeta m1 env).readBytes args.2.2.1 32 :=
    fun g => ⟨(reads g).1.symm, (reads g).2.symm⟩
  have done : ∀ (op : SvmState → SvmStep UInt64),
      (∀ rc s', op (SvmState.ofMemMeta m1 env) = .ok rc s' → ∃ t', op (SvmState.ofMemMeta m2 env) = .ok rc t' ∧
        Twin m1 m2 s' t') →
      observed (op (SvmState.ofMemMeta m1 env)) = some (rv, mem1, env') →
      ∃ mem2, observed (op (SvmState.ofMemMeta m2 env)) = some (rv, mem2, env') ∧
        ∀ a, mem1 a = mem2 a ∨ (mem1 a = m1 a ∧ mem2 a = m2 a) := by
    intro op twin run
    cases h : op (SvmState.ofMemMeta m1 env) with
    | err _ _ =>
      rw [h] at run
      cases run
    | ok rc s' =>
      rw [h] at run
      obtain ⟨t', h', tw⟩ := twin rc s' h
      cases run
      refine ⟨t'.mem, ?_, tw.2⟩
      rw [h']
      simp only [observed]
      rw [show t'.toMeta = s'.toMeta from by rw [tw.1]; rfl]
  simp only [PdaWitness.isPdaSym, Bool.or_eq_true, beq_iff_eq] at pda
  rcases pda with rfl | rfl
  · exact done (sysCreateProgramAddress args.1 args.2.1 args.2.2.1 args.2.2.2.1)
      (fun _ _ h => create_twin start seeds h) run
  · exact done (sysTryFindProgramAddress args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2)
      (fun _ _ h => find_twin start seeds h) run

/-- A host call of the static list run on two memories: the same result, and at each byte the same value or each
memory's old one. -/
private theorem call_twin {sym : String} (allowed : sym ∈ staticHostSyscalls)
    {args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {m1 m2 : UInt64 → UInt8} {env env' : SvmMeta} {rv : UInt64}
    {mem1 : UInt64 → UInt8} (run : solanaSyscallSem.call sym args m1 env = some (rv, mem1, env')) :
    ∃ mem2, solanaSyscallSem.call sym args m2 env = some (rv, mem2, env') ∧
      ∀ a, mem1 a = mem2 a ∨ (mem1 a = m1 a ∧ mem2 a = m2 a) := by
  have start : Twin m1 m2 (SvmState.ofMemMeta m1 env) (SvmState.ofMemMeta m2 env) :=
    ⟨rfl, fun _ => .inr ⟨rfl, rfl⟩⟩
  have meta_ : ∀ {s t : SvmState}, Twin m1 m2 s t → t.toMeta = s.toMeta := fun h => by
    rw [h.1]
    rfl
  simp only [staticHostSyscalls, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl
  · simp only [solanaSyscallSem, sysLog64, Option.some.injEq, Prod.mk.injEq] at run ⊢
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨_, ⟨rfl, rfl, rfl⟩, fun _ => .inr ⟨rfl, rfl⟩⟩
  · simp only [solanaSyscallSem, sysLogComputeUnits, Option.some.injEq, Prod.mk.injEq] at run ⊢
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨_, ⟨rfl, rfl, rfl⟩, fun _ => .inr ⟨rfl, rfl⟩⟩
  · simp only [solanaSyscallSem, sysGetClock] at run ⊢
    split at run
    case h_2 => cases run
    case h_1 rc s' eq =>
      split at eq
      case isTrue c =>
        cases eq
        cases run
        exact ⟨m2, by rw [ite_eq_left c]; rfl, fun _ => .inr ⟨rfl, rfl⟩⟩
      case isFalse c =>
        split at eq
        case isTrue => cases eq
        case isFalse d =>
          cases eq
          cases run
          have h := ((((start.writeU64 args.1 env.slot).writeU64 (args.1 + 8) env.epochStartTimestamp).writeU64
            (args.1 + 16) env.epoch).writeU64 (args.1 + 24) env.leaderScheduleEpoch).writeU64 (args.1 + 32)
            env.unixTimestamp
          refine ⟨_, ?_, h.2⟩
          rw [ite_eq_right c, ite_eq_right d]
          exact congrArg (fun md => some ((0 : UInt64), _, md)) (meta_ h)
  · simp only [solanaSyscallSem, sysGetRent] at run ⊢
    split at run
    case h_2 => cases run
    case h_1 rc s' eq =>
      split at eq
      case isTrue c =>
        cases eq
        cases run
        exact ⟨m2, by rw [ite_eq_left c]; rfl, fun _ => .inr ⟨rfl, rfl⟩⟩
      case isFalse c =>
        split at eq
        case isTrue => cases eq
        case isFalse d =>
          cases eq
          cases run
          have h := Twin.writeBytes env.rent.toBytes start args.1
          refine ⟨_, ?_, h.2⟩
          rw [ite_eq_right c, ite_eq_right d]
          exact congrArg (fun md => some ((0 : UInt64), _, md)) (meta_ h)

/-- A memory syscall reads the same source bytes from both memories, once its runtime guards pass. -/
private def SameMemReads (sym : String) (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (m1 m2 : UInt64 → UInt8) : Prop :=
  if sym = "sol_memcpy_" then
    args.2.2.1 ≠ 0 →
    (args.1.toNat + args.2.2.1.toNat ≤ args.2.1.toNat ∨ args.2.1.toNat + args.2.2.1.toNat ≤ args.1.toNat) →
    ∀ i < args.2.2.1.toNat, m1 (args.2.1 + UInt64.ofNat i) = m2 (args.2.1 + UInt64.ofNat i)
  else if sym = "sol_memcmp_" then
    args.2.2.2.1.toNat % 4 = 0 →
    (∀ i < args.2.2.1.toNat, m1 (args.1 + UInt64.ofNat i) = m2 (args.1 + UInt64.ofNat i)) ∧
    (∀ i < args.2.2.1.toNat, m1 (args.2.1 + UInt64.ofNat i) = m2 (args.2.1 + UInt64.ofNat i))
  else True

private theorem SameMemReads.symm {sym : String} {args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {m1 m2 : UInt64 → UInt8} (h : SameMemReads sym args m1 m2) : SameMemReads sym args m2 m1 := by
  unfold SameMemReads at h ⊢
  by_cases h1 : sym = "sol_memcpy_"
  · simp only [h1, ↓reduceIte] at h ⊢
    intro hNe hNo i hi; exact (h hNe hNo i hi).symm
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : sym = "sol_memcmp_"
    · simp only [h2, ↓reduceIte] at h ⊢
      intro hAl; exact ⟨fun i hi => ((h hAl).1 i hi).symm, fun i hi => ((h hAl).2 i hi).symm⟩
    · simp only [h2, ↓reduceIte]

private theorem bytesVisible_ofNat {R : UInt64 → Prop} : ∀ {n : Nat} {p : UInt64},
    LowerSyscallFraming.BytesVisible R p n → ∀ i < n, ¬ R (p + UInt64.ofNat i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, p, h, 0, _ => by simpa [UInt64.add_zero] using h.1
  | k + 1, p, h, i + 1, hi => by
    have ih := bytesVisible_ofNat h.2 i (Nat.lt_of_succ_lt_succ hi)
    rwa [show p + 1 + UInt64.ofNat i = p + UInt64.ofNat (i + 1) by
      rw [UInt64.add_assoc, show (1 : UInt64) + UInt64.ofNat i = UInt64.ofNat (i + 1) by
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega]] at ih

private theorem memcmpLoop_agree {s1 s2 : SvmState} {a b : UInt64} :
    ∀ (n : Nat) (off : UInt64),
      (∀ i < n, s1.mem (a + off + UInt64.ofNat i) = s2.mem (a + off + UInt64.ofNat i)) →
      (∀ i < n, s1.mem (b + off + UInt64.ofNat i) = s2.mem (b + off + UInt64.ofNat i)) →
      s1.memcmpLoop a b n off = s2.memcmpLoop a b n off
  | 0, _, _, _ => rfl
  | k + 1, off, ha, hb => by
    unfold SvmState.memcmpLoop
    have h1 : s1.readU8 (a + off) = s2.readU8 (a + off) := by
      have := ha 0 (Nat.zero_lt_succ k)
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
      exact this
    have h2 : s1.readU8 (b + off) = s2.readU8 (b + off) := by
      have := hb 0 (Nat.zero_lt_succ k)
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
      exact this
    dsimp only
    rw [h1, h2]
    split
    · exact memcmpLoop_agree k (off + 1)
        (fun i hi => by
          have := ha (i + 1) (Nat.succ_lt_succ hi)
          rw [show a + off + UInt64.ofNat (i + 1) = a + (off + 1) + UInt64.ofNat i by
            rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]
            congr 1; congr 1
            apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega] at this
          exact this)
        (fun i hi => by
          have := hb (i + 1) (Nat.succ_lt_succ hi)
          rw [show b + off + UInt64.ofNat (i + 1) = b + (off + 1) + UInt64.ofNat i by
            rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]
            congr 1; congr 1
            apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega] at this
          exact this)
    · rfl

private theorem mem_twin {sym : String} (memSym : MemAllocWitness.isMemSym sym = true)
    {args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {m1 m2 : UInt64 → UInt8} {env env' : SvmMeta} {rv : UInt64}
    {mem1 : UInt64 → UInt8} (reads : SameMemReads sym args m1 m2)
    (run : solanaSyscallSem.call sym args m1 env = some (rv, mem1, env')) :
    ∃ mem2, solanaSyscallSem.call sym args m2 env = some (rv, mem2, env') ∧
      ∀ a, mem1 a = mem2 a ∨ (mem1 a = m1 a ∧ mem2 a = m2 a) := by
  have start : Twin m1 m2 (SvmState.ofMemMeta m1 env) (SvmState.ofMemMeta m2 env) :=
    ⟨rfl, fun _ => .inr ⟨rfl, rfl⟩⟩
  simp only [MemAllocWitness.isMemSym, Bool.or_eq_true, beq_iff_eq] at memSym
  rcases memSym with (rfl | rfl) | rfl
  · -- sol_memcpy_
    simp only [solanaSyscallSem, sysMemcpy] at run ⊢
    simp only [SameMemReads, ↓reduceIte] at reads
    by_cases hOv : (args.2.2.1 != 0 && !(decide (args.1.toNat + args.2.2.1.toNat ≤ args.2.1.toNat) ||
        decide (args.2.1.toNat + args.2.2.1.toNat ≤ args.1.toNat))) = true
    · rw [ite_eq_left hOv] at run; cases run
    · rw [ite_eq_right hOv] at run ⊢
      have hSrc : ∀ i < args.2.2.1.toNat, m1 (args.2.1 + UInt64.ofNat i) = m2 (args.2.1 + UInt64.ofNat i) := by
        intro i hi
        have hNe : args.2.2.1 ≠ 0 := fun h0 => by rw [h0] at hi; simp at hi
        have hNo : args.1.toNat + args.2.2.1.toNat ≤ args.2.1.toNat ∨
            args.2.1.toNat + args.2.2.1.toNat ≤ args.1.toNat := by
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_false_iff,
            decide_eq_false_iff_not, not_and] at hOv
          by_cases h1 : args.1.toNat + args.2.2.1.toNat ≤ args.2.1.toNat
          · exact .inl h1
          · exact .inr (Classical.byContradiction fun h2 => hOv hNe h1 h2)
        exact reads hNe hNo i hi
      by_cases hNoWrap : (decide (args.1.toNat + args.2.2.1.toNat ≤ 2 ^ 64) &&
          decide (args.2.1.toNat + args.2.2.1.toNat ≤ 2 ^ 64)) = true
      · rw [ite_eq_left hNoWrap] at run ⊢
        cases run
        refine ⟨memCopyBytes m2 args.1 args.2.1 args.2.2.1.toNat, rfl, fun a => ?_⟩
        simp only [memCopyBytes, SvmState.ofMemMeta]
        split
        · rename_i hIn
          exact .inl (hSrc (a - args.1).toNat hIn)
        · exact .inr ⟨rfl, rfl⟩
      · rw [ite_eq_right hNoWrap] at run ⊢
        cases run
        have hLoop : ∀ (k : Nat) (s1 s2 : SvmState), k ≤ args.2.2.1.toNat →
            Twin m1 m2 s1 s2 →
            (∀ j < args.2.2.1.toNat, s1.mem (args.2.1 + UInt64.ofNat j) = s2.mem (args.2.1 + UInt64.ofNat j)) →
            Twin m1 m2 (sysMemcpy.loop args.1 args.2.1 args.2.2.1 k s1)
              (sysMemcpy.loop args.1 args.2.1 args.2.2.1 k s2) := by
          intro k
          induction k with
          | zero => intro _ _ _ tw _; exact tw
          | succ n ih =>
            intro s1 s2 hLe tw hEq
            simp only [sysMemcpy.loop]
            have hIdx : args.2.2.1.toNat - (n + 1) < args.2.2.1.toNat := by omega
            have hOff : (args.2.2.1.toNat - (n + 1)).toUInt64 = UInt64.ofNat (args.2.2.1.toNat - (n + 1)) := rfl
            have hRead : s1.readU8 (args.2.1 + (args.2.2.1.toNat - (n + 1)).toUInt64) =
                s2.readU8 (args.2.1 + (args.2.2.1.toNat - (n + 1)).toUInt64) := by
              simp only [SvmState.readU8, hOff]; exact hEq _ hIdx
            rw [hRead]
            apply ih _ _ (by omega) (tw.writeU8 _ _)
            intro j hj
            simp only [SvmState.writeU8]
            split
            · rfl
            · exact hEq j hj
        have tw := hLoop args.2.2.1.toNat _ _ (Nat.le_refl _) start (fun j hj => hSrc j hj)
        refine ⟨(sysMemcpy.loop args.1 args.2.1 args.2.2.1 args.2.2.1.toNat (SvmState.ofMemMeta m2 env)).mem, ?_, tw.2⟩
        exact congrArg (fun md => some ((0 : UInt64), _, md)) (by rw [tw.1]; rfl)
  · -- sol_memset_
    simp only [solanaSyscallSem, sysMemset] at run ⊢
    by_cases hBad : (args.1 == 0 && args.2.2.1 != 0) = true
    · simp [hBad] at run
    · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at run ⊢
      cases run
      refine ⟨memFillBytes m2 args.1 args.2.1.toUInt8 args.2.2.1.toNat, rfl, fun a => ?_⟩
      simp only [memFillBytes, SvmState.ofMemMeta]
      split
      · exact .inl rfl
      · exact .inr ⟨rfl, rfl⟩
  · -- sol_memcmp_
    simp only [solanaSyscallSem, sysMemcmp] at run ⊢
    by_cases hBad : (args.2.2.2.1.toNat % 4 != 0) = true
    · simp [hBad] at run
    · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at run ⊢
      have hAl : args.2.2.2.1.toNat % 4 = 0 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hBad; exact hBad
      simp only [SameMemReads, show ("sol_memcmp_" = "sol_memcpy_") ↔ False by decide, ↓reduceIte] at reads
      have hR := reads hAl
      have hCmp : (SvmState.ofMemMeta m1 env).memcmpLoop args.1 args.2.1 args.2.2.1.toNat 0 =
          (SvmState.ofMemMeta m2 env).memcmpLoop args.1 args.2.1 args.2.2.1.toNat 0 :=
        memcmpLoop_agree args.2.2.1.toNat 0
          (fun i hi => by simpa [SvmState.ofMemMeta, UInt64.add_zero] using hR.1 i hi)
          (fun i hi => by simpa [SvmState.ofMemMeta, UInt64.add_zero] using hR.2 i hi)
      cases run
      have tw := start.writeU32 args.2.2.2.1 ((SvmState.ofMemMeta m1 env).memcmpLoop args.1 args.2.1 args.2.2.1.toNat 0)
      refine ⟨((SvmState.ofMemMeta m2 env).writeU32 args.2.2.2.1
        ((SvmState.ofMemMeta m1 env).memcmpLoop args.1 args.2.1 args.2.2.1.toNat 0)).mem, ?_, tw.2⟩
      rw [← hCmp]
      exact congrArg (fun md => some ((0 : UInt64), _, md)) (by rw [tw.1]; rfl)

private theorem host_twin {sym : String}
    (allowed : sym ∈ staticHostSyscalls ++ pdaSyscalls ++ MemAllocWitness.memSyscalls)
    {args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {m1 m2 : UInt64 → UInt8} {env env' : SvmMeta} {rv : UInt64}
    {mem1 : UInt64 → UInt8}
    (reads : PdaWitness.isPdaSym sym = true → SameReads args env m1 m2)
    (memReads : MemAllocWitness.isMemSym sym = true → SameMemReads sym args m1 m2)
    (run : solanaSyscallSem.call sym args m1 env = some (rv, mem1, env')) :
    ∃ mem2, solanaSyscallSem.call sym args m2 env = some (rv, mem2, env') ∧
      ∀ a, mem1 a = mem2 a ∨ (mem1 a = m1 a ∧ mem2 a = m2 a) := by
  rcases List.mem_append.1 allowed with sp | memS
  · rcases List.mem_append.1 sp with static | pda
    · exact call_twin static run
    have pda : PdaWitness.isPdaSym sym = true := by
      simp only [pdaSyscalls, List.mem_cons, List.not_mem_nil, or_false] at pda
      rcases pda with rfl | rfl
      all_goals rfl
    exact pda_twin pda (reads pda) run
  · have memSym : MemAllocWitness.isMemSym sym = true := by
      simp only [MemAllocWitness.memSyscalls, List.mem_cons, List.not_mem_nil, or_false] at memS
      rcases memS with rfl | rfl | rfl
      all_goals rfl
    exact mem_twin memSym (memReads memSym) run

/-! ## From the rewrite to the raw program -/

theorem cellClean_of_normal {facts : List CellNormal.FuncFacts} {raw norm : Program} {x : Input}
    (ok : CellNormal.checkNormal facts raw norm = true) (clean : CellClean norm x)
    (hRaw : raw.allocates = true) (hNorm : norm.allocates = true) : CellClean raw x := by
  have follow : ∀ blk blk', findBlock? norm.entry.blocks.toList 0 = some blk' →
      CellNormal.Rel (initCursor raw x blk) (initCursor norm x blk') →
      ∀ c, CursorReach raw (initCursor raw x blk) c →
        ∃ c', CursorReach norm (initCursor norm x blk') c' ∧ CellNormal.Rel c c' := by
    intro blk blk' _ rel c h
    induction h with
    | first => exact ⟨_, .first, rel⟩
    | step _ one ih =>
      obtain ⟨a', reach, rel⟩ := ih
      obtain ⟨b', step, rel'⟩ := CellNormal.sim_step ok rel one
      exact ⟨b', .step reach step, rel'⟩
    | @enter c dst name args rest hf blk _ head helper entry ih =>
      obtain ⟨a', reach, rel⟩ := ih
      obtain ⟨t, ts, f, head', one, holds, _⟩ := rel.next head
      obtain rfl : t = _ := (CellNormal.checkStmt_sound holds one).resolve_right fun w => by cases w.1
      obtain ⟨hg, blk2, helper', entry', _, inner⟩ := CellNormal.Rel.call ok (vals := args.toList.map c.st.vregs)
        (mem := c.st.mem) (sp := c.st.stackPtr + 4096) (ro := c.st.rodataBase) (bytes := c.st.rodataBytes)
        (env := c.env) helper entry
      refine ⟨calleeInit a' hg blk2 args, .enter reach head' helper' entry', ?_⟩
      unfold calleeInit
      rw [rel.st, rel.env]
      exact inner
    | @enterTagWord c tag word name args rest hf blk _ head helper entry ih =>
      obtain ⟨a', reach, rel⟩ := ih
      obtain ⟨t, ts, f, head', one, holds, _⟩ := rel.next head
      obtain rfl : t = _ := (CellNormal.checkStmt_sound holds one).resolve_right fun w => by cases w.1
      obtain ⟨hg, blk2, helper', entry', _, inner⟩ := CellNormal.Rel.call ok (vals := args.toList.map c.st.vregs)
        (mem := c.st.mem) (sp := c.st.stackPtr + 4096) (ro := c.st.rodataBase) (bytes := c.st.rodataBytes)
        (env := c.env) helper entry
      refine ⟨calleeInit a' hg blk2 args, .enterTagWord reach head' helper' entry', ?_⟩
      unfold calleeInit
      rw [rel.st, rel.env]
      exact inner
  have same : norm.allocates = raw.allocates := hNorm.trans hRaw.symm
  refine ⟨fun _ blk c s rest found h head noAlloc => ?_,
    fun blk c dst sym args rest mem found h head agree rv mem' env' run => ?_,
    fun blk c dst sym args rest mem found h head agree none_ => ?_, fun blk c dst args rest found h head => ?_⟩
  · obtain ⟨blk', found', rel⟩ := CellNormal.Rel.init ok (x := x) found
    obtain ⟨c', reach, rel'⟩ := follow blk blk' found' rel c h
    obtain ⟨t, ts, head', keeps, back⟩ := rel'.disjoint head
    exact back _ (same ▸ clean.statements hNorm blk' c' t ts found' reach head' (keeps noAlloc))
  · obtain ⟨blk', found', rel⟩ := CellNormal.Rel.init ok (x := x) found
    obtain ⟨c', reach, rel'⟩ := follow blk blk' found' rel c h
    obtain ⟨t, ts, f, head', one, holds, _⟩ := rel'.next head
    obtain rfl : t = _ := (CellNormal.checkStmt_sound holds one).resolve_right fun w => by cases w.1
    have := clean.syscalls blk' c' dst sym args ts mem found' reach head'
    rw [rel'.st, rel'.env] at this
    rw [same] at this
    exact this agree rv mem' env' run
  · obtain ⟨blk', found', rel⟩ := CellNormal.Rel.init ok (x := x) found
    obtain ⟨c', reach, rel'⟩ := follow blk blk' found' rel c h
    obtain ⟨t, ts, f, head', one, holds, _⟩ := rel'.next head
    obtain rfl : t = _ := (CellNormal.checkStmt_sound holds one).resolve_right fun w => by cases w.1
    have := clean.refusals blk' c' dst sym args ts mem found' reach head'
    rw [rel'.st, rel'.env, same] at this
    exact this agree none_
  · obtain ⟨blk', found', rel⟩ := CellNormal.Rel.init ok (x := x) found
    obtain ⟨c', reach, rel'⟩ := follow blk blk' found' rel c h
    obtain ⟨t, ts, f, head', one, holds, _⟩ := rel'.next head
    obtain rfl : t = _ := (CellNormal.checkStmt_sound holds one).resolve_right fun w => by cases w.1
    have := clean.headers blk' c' dst args ts found' reach head'
    rw [rel'.st, same] at this
    exact this

/-! ## Every cursor of the run has an admissibility state -/

/-! ## A call to another program -/

private theorem cell_below_acc (a : UInt64) (h : CellByte true a) : a.toNat < ACC_MEM_LO.toNat := by
  have cell : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  have := h.2.2
  omega

/-- A call, answered on one memory, is answered the same on any memory that differs in the cell
only, and keeps the cell. -/
private theorem invoke_twin {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {env env' : Host}
    {m₁ m₂ mem' : UInt64 → UInt8} {rv : UInt64}
    (agree : MemAgreeOutside (CellByte true) m₂ m₁)
    (handler : RuntimeHostSafety.HostRespectsPrivate (CellByte true) env.cpiHandler env.cpiReturnDataHandler)
    (baseline : env.cpiBaselineMem = none) (header : RuntimeCpiPrivacy.SpanVis (CellByte true) a.1 40)
    (array : RuntimeCpiPrivacy.SpanVis (CellByte true) a.2.1 (56 * a.2.2.1.toNat))
    (below : a.2.2.1.toNat = 0 ∨ a.2.1.toNat + 56 * a.2.2.1.toNat ≤ ACC_MEM_LO.toNat) {m : UInt64 → UInt8} (near : MemAgreeOutside (CellByte true) m m₂)
    (shown : CpiSafe.Seen (CellByte true) m (LowerSyscallFraming.invocation m env a))
    (run : solanaSyscallSem.call "sol_invoke_signed_c" a m₂ env = some (rv, mem', env')) :
    ∃ mem'', solanaSyscallSem.call "sol_invoke_signed_c" a m₁ env = some (rv, mem'', env') ∧
      MemAgreeOutside (CellByte true) mem'' mem' ∧ ∀ q, CellByte true q → mem'' q = m₁ q := by
  have same : LowerSyscallFraming.invocation m env a = LowerSyscallFraming.invocation m₂ env a :=
    CpiContract.invocation_agree header array near
  have seen : CpiSafe.Seen (CellByte true) m₂ (LowerSyscallFraming.invocation m₂ env a) :=
    same ▸ { shown with
      metaKeys := fun k hk => shown.metaKeys k (RuntimeCpiPrivacy.eqDecodeCpiMetas near shown.metas ▸ hk)
      seeds := shown.seeds.transfer near }
  have whole : CpiContract.CallSeen (CellByte true) env a m₂ :=
    { seen with header := header, infoArray := array }
  have lens : cpiInfoLensValid env.callerSlots (decodeCpiInfos m₂ a.2.1 a.2.2.1.toNat) = true := by
    cases said : cpiInfoLensValid env.callerSlots (decodeCpiInfos m₂ a.2.1 a.2.2.1.toNat)
    · have refused : RuntimeHostSafety.Rejected a m₂ env := by
        unfold RuntimeHostSafety.Rejected
        rw [said, Bool.not_false, Bool.or_true]
      change (match sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (SvmState.ofMemMeta m₂ env) with
        | .ok rc s' => some (rc, s'.mem, s'.toMeta)
        | .err _ _ => none) = _ at run
      rw [RuntimeHostSafety.rejected_err (s := SvmState.ofMemMeta m₂ env) refused] at run
      cases run
    · rfl
  have contract : HostMemoryContract (CellByte true) env a m₂ m₁ :=
    CpiContract.contract_of_seen cell_below_acc agree handler baseline whole below lens
  have frame := invokeSigned_spillFrame_sub (CellByte true) (CellByte true) (CellByte true) (fun _ h => h)
    (fun _ h => h) a env m₂ m₁ rv mem' env' agree contract
  obtain ⟨mem'', run'⟩ := frame.1 run
  have kept := frame.2 run mem'' run'
  exact ⟨mem'', run', fun q no => (kept.1 q no).symm, kept.2⟩

section Run

variable {p : Program} {hs : List FuncCert} {ec : FuncCert} {x : Input} (admissible : RuntimeAdmissibility p ec hs x)
  (covers : hs = p.helpers.toList.map noSpill) (arity : checkArity p = true)

/-- `c` is a point `ReachD` covers, with the live spills dirty. -/
def Tracked (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) (c : IRCursor) : Prop :=
  ∃ (fc : FuncCert) (d : Nat) (saved : List (UInt64 × Nat × Nat)) (D D0 : UInt64 → Prop) (blk : Block)
    (ir0 : IRState) (env0 : SvmMeta),
    findBlock? c.func.blocks.toList c.bid = some blk ∧
    ReachD p ec hs x c.func fc d saved D0 (.block c.bid) ir0 env0 ∧
    (∀ D' ir' env', StmtStepsD p hs x fc d saved D c.stmts c.st c.env D' ir' env' →
      StmtStepsD p hs x fc d saved D0 blk.stmts.toList ir0 env0 D' ir' env') ∧
    ReachD p ec hs x c.func fc d saved D (.stmts c.stmts) c.st c.env ∧
    ∀ a, ActiveAndSaved fc c.st.stackPtr saved a → D a

private theorem Tracked.block {f : Func} {fc : FuncCert} {d : Nat} {saved : List (UInt64 × Nat × Nat)}
    {D : UInt64 → Prop} {bid : BlockId} {blk : Block} {st : IRState} {env : SvmMeta}
    (found : findBlock? f.blocks.toList bid = some blk) (reach : ReachD p ec hs x f fc d saved D (.block bid) st env)
    (active : ∀ a, ActiveAndSaved fc st.stackPtr saved a → D a) :
    Tracked p ec hs x { func := f, bid := bid, stmts := blk.stmts.toList, st := st, env := env } :=
  ⟨fc, d, saved, D, D, blk, st, env, found, reach, fun _ _ _ h => h, .body reach found, active⟩

include admissible

private theorem Tracked.step {a b : IRCursor} (h : Tracked p ec hs x a) (s : IRStep p a b) :
    Tracked p ec hs x b := by
  obtain ⟨fc, d, saved, D, D0, blk, ir0, env0, found, reach0, cont, reach, active⟩ := h
  cases s with
  | @plain _ s rest st1 head plain run =>
    rw [head] at reach cont
    have sp : st1.stackPtr = a.st.stackPtr := LowerNarrowMask.evalIRStmt_stackPtr_eq _ _ _ run
    refine ⟨fc, d, saved, stmtNextDirty D a.st s, D0, blk, ir0, env0, found, reach0,
      fun _ _ _ t => cont _ _ _ (.plain run t), .plain reach run, fun q hq => ?_⟩
    have hq : ActiveAndSaved fc a.st.stackPtr saved q := sp ▸ hq
    unfold stmtNextDirty
    split
    case isTrue store =>
      have safe := admissible.access _ _ _ _ _ _ _ _ _ reach
      refine ⟨active q hq, fun cleared => ?_⟩
      cases s <;> simp only [stmtIsStore, Bool.false_eq_true] at store <;>
        (obtain ⟨k, hk, rfl⟩ := cleared
         simp only [stmtAccessSafe, accessAvoid, stmtMemDisjointFromSpills, stmtIsStore, ↓reduceIte] at safe
         exact safe k hk (.inl hq))
    case isFalse =>
      cases s <;> simp only [isPlainStmt, Bool.false_eq_true] at plain <;> exact active q hq
  | @syscall _ dst sym args rest rv mem' env' head run =>
    rw [head] at reach cont
    have priv := ReachD.dirty_subset_private (fun _ _ _ _ _ _ _ r => (admissible.frame _ _ _ _ _ _ _ r).2.2.2.2.2.1)
      reach
    have next := (admissible.host _ _ _ _ _ _ _ _ _ _ _ reach active priv).1
    refine ⟨fc, d, saved, stmtNextDirty D a.st (.syscall dst sym args), D0, blk, ir0, env0, found, reach0,
      fun _ _ _ t => cont _ _ _ (.syscall run t), .syscall reach run, fun q hq => next q ?_⟩
    have sp : (hostResult a.st dst rv mem').stackPtr = a.st.stackPtr := by cases dst <;> rfl
    exact sp ▸ hq
  | @call _ dst lbl args rest hf blk0 ce rv mem' env' head helper size entry body done =>
    rw [head] at reach cont
    obtain ⟨n, halted⟩ := segs_halts body ⟨0, cursor_ret_halts p done⟩
    have size : args.size = hf.params.size := by simpa using size
    have run : evalIRProgBlocks p solanaSyscallSem hf (n + 1) 0
        (initFuncIRState hf (args.toList.map a.st.vregs) a.st.mem (a.st.stackPtr + 4096) a.st.rodataBase
          a.st.rodataBytes) a.env = .halted rv mem' env' := by
      rw [evalBlocks_succ p hf n 0 _ _ blk0 entry]
      exact halted
    refine ⟨fc, d, saved, callNextDirty p hs x fc d saved D a.st a.env hf args (n + 1), D0, blk, ir0, env0, found,
      reach0, fun _ _ _ t => cont _ _ _ (.resume helper size run t), .resume reach helper size run,
      fun q hq => ?_⟩
    have sp : (hostResult a.st dst rv mem').stackPtr = a.st.stackPtr := by cases dst <;> rfl
    have hq : ActiveAndSaved fc a.st.stackPtr saved q := sp ▸ hq
    exact .inr (.inl ⟨active q hq, hq⟩)
  | @callTagWord _ t w lbl args rest hf blk0 ce u v mem' env' head helper size entry body done =>
    rw [head] at reach cont
    obtain ⟨n, halted⟩ := segs_halts_any body (o := .haltedTagWord u v mem' env') (by simp)
      ⟨0, cursor_ends_halts p (o := .haltedTagWord u v mem' env') done⟩
    have size : args.size = hf.params.size := by simpa using size
    have run : evalIRProgBlocks p solanaSyscallSem hf (n + 1) 0
        (initFuncIRState hf (args.toList.map a.st.vregs) a.st.mem (a.st.stackPtr + 4096) a.st.rodataBase
          a.st.rodataBytes) a.env = .haltedTagWord u v mem' env' := by
      rw [evalBlocks_succ p hf n 0 _ _ blk0 entry]
      exact halted
    refine ⟨fc, d, saved, callNextDirty p hs x fc d saved D a.st a.env hf args (n + 1), D0, blk, ir0, env0, found,
      reach0, fun _ _ _ s => cont _ _ _ (.resumeTagWord helper size run s), .resumeTagWord reach helper size run,
      fun q hq => .inr (.inl ⟨active q hq, hq⟩)⟩
  | @jump _ blkA tb tgt args done at_ term target size =>
    rw [done] at cont
    rw [found] at at_
    cases at_
    have size : args.size = tb.params.size := by simpa using size
    have steps := cont D a.st a.env .nil
    have next := ReachD.jump reach0 found steps term target size
    have sp : (LowerProofs.bindBlockParams tb.params args a.st).stackPtr = a.st.stackPtr :=
      LowerProofs.bindParallelVals_stackPtr _ _
    exact Tracked.block target next fun q hq => active q (sp ▸ hq)

include covers arity

private theorem Tracked.of_reach {first c : IRCursor} (start : Tracked p ec hs x first)
    (h : CursorReach p first c) : Tracked p ec hs x c := by
  induction h with
  | first => exact start
  | step _ s ih => exact ih.step admissible s
  | @enter c dst name args rest hf blk _ head helper entry ih =>
    obtain ⟨fc, d, saved, D, _, _, _, _, _, _, _, reach, active⟩ := ih
    have irReach := reach_to_irReach reach.toReach
    rw [head] at reach irReach
    have member : noSpill hf ∈ hs := covers ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some helper)
    have size : args.size = hf.params.size := by
      obtain ⟨inside, b, hb, sub⟩ := irReach.loc_in_prog
      have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 arity _ inside) b hb)
        _ (sub _ List.mem_cons_self)
      simpa only [helper, beq_iff_eq] using this
    have next := ReachD.callee reach helper size member rfl
    have sp : (initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096) c.st.rodataBase
        c.st.rodataBytes).stackPtr = c.st.stackPtr + 4096 := LowerProofs.bindParallelVals_stackPtr _ _
    refine Tracked.block entry next fun q hq => ?_
    rcases hq with inside | ⟨fr, hfr, inside⟩
    · exact .inr (sp ▸ inside)
    · rcases List.mem_cons.1 hfr with rfl | hfr
      · exact .inl (active q (.inl inside))
      · exact .inl (active q (.inr ⟨fr, hfr, inside⟩))
  | @enterTagWord c tag word name args rest hf blk _ head helper entry ih =>
    obtain ⟨fc, d, saved, D, _, _, _, _, _, _, _, reach, active⟩ := ih
    have irReach := reach_to_irReach reach.toReach
    rw [head] at reach irReach
    have member : noSpill hf ∈ hs := covers ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some helper)
    have size : args.size = hf.params.size := by
      obtain ⟨inside, b, hb, sub⟩ := irReach.loc_in_prog
      have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 arity _ inside) b hb)
        _ (sub _ List.mem_cons_self)
      simpa only [helper, beq_iff_eq] using this
    have next := ReachD.calleeTagWord reach helper size member rfl
    have sp : (initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096) c.st.rodataBase
        c.st.rodataBytes).stackPtr = c.st.stackPtr + 4096 := LowerProofs.bindParallelVals_stackPtr _ _
    refine Tracked.block entry next fun q hq => ?_
    rcases hq with inside | ⟨fr, hfr, inside⟩
    · exact .inr (sp ▸ inside)
    · rcases List.mem_cons.1 hfr with rfl | hfr
      · exact .inl (active q (.inl inside))
      · exact .inl (active q (.inr ⟨fr, hfr, inside⟩))

/-- No statement but `alloc`, and no syscall, touches the cell, at any cursor of the run. -/
private theorem cellClean_of_admissible (allocates : p.allocates = true)
    (host : hasOnlySyscallsIn (staticHostSyscalls ++ pdaSyscalls ++ MemAllocWitness.memSyscalls ++ ["sol_invoke_signed_c"]) p = true)
    (cpi : CellCalls p x)
    (kept : ∀ f fc d saved D ss (st : IRState) (env : Host),
      ReachD p ec hs x f fc d saved D (.stmts ss) st env → RuntimeHostHandlers.HostHandlersPreserved x.hostState env)
    (calls : ∀ f fc d saved D sym dst args rest (st : IRState) (env : Host),
      ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: rest)) st env →
      (∀ a, ActiveAndSaved fc st.stackPtr saved a → x.privateRegion a) →
      PdaWitness.isPdaSym sym = true → ∀ m, MemAgreeOutside (CellByte p.allocates) st.mem m →
      SameReads (evalCallArgs st args) env st.mem m)
    (memCalls : ∀ f fc d saved D sym dst args rest (st : IRState) (env : Host),
      ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: rest)) st env →
      (∀ a, ActiveAndSaved fc st.stackPtr saved a → x.privateRegion a) →
      MemAllocWitness.isMemSym sym = true → ∀ m, MemAgreeOutside (CellByte p.allocates) st.mem m →
      SameMemReads sym (evalCallArgs st args) st.mem m)
    (headers : ∀ f fc d saved D dst args rest (st : IRState) (env : Host),
      ReachD p ec hs x f fc d saved D (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) st env →
      CallHeaderOff p.allocates (evalCallArgs st args) ∧
        ((evalCallArgs st args).2.2.1.toNat = 0 ∨
          (evalCallArgs st args).2.1.toNat + 56 * (evalCallArgs st args).2.2.1.toNat ≤ ACC_MEM_LO.toNat)) :
    CellClean p x := by
  have start : ∀ blk, findBlock? p.entry.blocks.toList 0 = some blk → Tracked p ec hs x (initCursor p x blk) := by
    intro blk found
    have sp : (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata).stackPtr =
        x.initStackSp := LowerProofs.bindParallelVals_stackPtr _ _
    exact Tracked.block found .entry fun q hq => sp ▸ hq
  have disjoint : ∀ blk c s rest, findBlock? p.entry.blocks.toList 0 = some blk →
      CursorReach p (initCursor p x blk) c → c.stmts = s :: rest → (∀ d n, s ≠ .alloc d n) →
      stmtMemDisjointFromSpills (CellByte p.allocates) c.st s := by
    intro blk c s rest found h head noAlloc
    obtain ⟨fc, d, saved, D, _, _, _, _, _, _, _, reach, _⟩ :=
      Tracked.of_reach admissible covers arity (start blk found) h
    rw [head] at reach
    have safe := admissible.access _ _ _ _ _ _ _ _ _ reach
    have sub : ∀ q, CellByte p.allocates q → accessAvoid (cellOf p) (ActiveAndSaved fc c.st.stackPtr saved) D s q := by
      intro q hq
      unfold accessAvoid
      split
      case h_1 d n => exact absurd rfl (noAlloc d n)
      case h_2 => exact .inr ⟨allocates, hq.2⟩
    unfold stmtAccessSafe at safe
    cases s <;> simp only [stmtMemDisjointFromSpills] at safe ⊢
    case alloc d n => exact absurd rfl (noAlloc d n)
    case rodataLoad => exact ⟨fun k hk hc => safe.1 k hk (sub _ hc), safe.2⟩
    all_goals exact fun k hk hc => safe k hk (sub _ hc)
  -- what is known of a call at a cursor
  have invoke : ∀ blk c dst args rest, findBlock? p.entry.blocks.toList 0 = some blk →
      CursorReach p (initCursor p x blk) c → c.stmts = .syscall dst "sol_invoke_signed_c" args :: rest →
      ∀ m₁ m₂, MemAgreeOutside (CellByte true) c.st.mem m₁ → MemAgreeOutside (CellByte true) c.st.mem m₂ →
      ∀ rv mem' env', solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs c.st args) m₂ c.env =
          some (rv, mem', env') →
      ∃ mem'', solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs c.st args) m₁ c.env =
          some (rv, mem'', env') ∧ MemAgreeOutside (CellByte true) mem'' mem' ∧
          ∀ q, CellByte true q → mem'' q = m₁ q := by
    intro blk c dst args rest found h head m₁ m₂ agree₁ agree₂ rv mem' env' run
    obtain ⟨fc, d, saved, D, _, _, _, _, _, _, _, reach, _⟩ :=
      Tracked.of_reach admissible covers arity (start blk found) h
    rw [head] at reach
    obtain ⟨off, below⟩ := headers _ _ _ _ _ _ _ _ _ _ reach
    obtain ⟨handler, baseline, seen⟩ := cpi allocates blk c dst args rest found h head
    have same := kept _ _ _ _ _ _ _ _ reach
    rw [same.1, same.2.1] at handler
    replace baseline := same.2.2 baseline
    obtain ⟨m, near, shown⟩ := seen (fun i small => allocates ▸ off.2 i small) m₂ agree₂ (by rw [run]; exact Option.some_ne_none _)
    exact invoke_twin (fun q no => (agree₂ q no).symm.trans (agree₁ q no)) handler baseline
      (fun i small => allocates ▸ off.1 i small)
      (fun i small => allocates ▸ off.2 i small) below (fun q no => (near q no).symm.trans (agree₂ q no))
      shown run
  refine ⟨fun _ => disjoint, fun blk c dst sym args rest mem found h head agree rv mem' env' run => ?_,
    fun blk c dst sym args rest mem found h head agree none_ => ?_, fun blk c dst args rest found h head => ?_⟩
  rotate_left
  rotate_left
  · obtain ⟨fc, d, saved, D, _, _, _, _, _, _, _, reach, _⟩ :=
      Tracked.of_reach admissible covers arity (start blk found) h
    rw [head] at reach
    exact (headers _ _ _ _ _ _ _ _ _ _ reach).1
  rotate_left
  · cases run : solanaSyscallSem.call sym (evalCallArgs c.st args) c.st.mem c.env with
    | none => rfl
    | some res =>
      obtain ⟨rv, mem', env'⟩ := res
      by_cases isCall : sym = "sol_invoke_signed_c"
      · subst isCall
        obtain ⟨_, run', _⟩ := invoke blk c dst args rest found h head mem c.st.mem (allocates ▸ agree) (fun _ _ => rfl) rv mem' env'
          run
        rw [run'] at none_
        cases none_
      obtain ⟨fc, d, saved, D, _, _, _, _, _, _, _, reach, active⟩ :=
        Tracked.of_reach admissible covers arity (start blk found) h
      rw [head] at reach
      have priv := ReachD.dirty_subset_private (fun _ _ _ _ _ _ _ r => (admissible.frame _ _ _ _ _ _ _ r).2.2.2.2.2.1)
        reach
      have frame := (admissible.host _ _ _ _ _ _ _ _ _ _ _ reach active priv).2.1 c.st.mem rv mem' env'
        (fun _ _ => rfl)
      have irReach := reach_to_irReach reach.toReach
      have allowed := (List.mem_append.1 (syscall_sym_mem_of_hasOnlySyscallsIn host irReach)).resolve_right
        fun h => isCall (List.mem_singleton.1 h)
      obtain ⟨_, run', _⟩ := host_twin allowed (m2 := mem)
        (fun pda => calls _ _ _ _ _ _ _ _ _ _ _ reach (fun a h => priv a (active a h)) pda mem
          (fun a ha => agree a ha))
        (fun memSym => memCalls _ _ _ _ _ _ _ _ _ _ _ reach (fun a h => priv a (active a h)) memSym mem
          (fun a ha => agree a ha)) run
      rw [run'] at none_
      cases none_
  by_cases isCall : sym = "sol_invoke_signed_c"
  · subst isCall
    exact invoke blk c dst args rest found h head c.st.mem mem (fun _ _ => rfl) (allocates ▸ agree) rv mem' env' run
      |> fun ⟨m, r, same, kept⟩ => ⟨m, r, allocates ▸ same, allocates ▸ kept⟩
  obtain ⟨fc, d, saved, D, _, _, _, _, _, _, _, reach, active⟩ :=
    Tracked.of_reach admissible covers arity (start blk found) h
  rw [head] at reach
  have irReach := reach_to_irReach reach.toReach
  have allowed := (List.mem_append.1 (syscall_sym_mem_of_hasOnlySyscallsIn host irReach)).resolve_right
    fun h => isCall (List.mem_singleton.1 h)
  have dirty := ReachD.dirty_subset_private (fun _ _ _ _ _ _ _ r => (admissible.frame _ _ _ _ _ _ _ r).2.2.2.2.2.1)
    reach
  obtain ⟨mem'', run', same⟩ := host_twin allowed (m2 := c.st.mem)
    (fun pda passes =>
      have reads := calls _ _ _ _ _ _ _ _ _ _ _ reach (fun a h => dirty a (active a h)) pda mem
        (fun a ha => agree a ha) passes
      ⟨reads.1.symm, reads.2.symm⟩)
    (fun memSym =>
      (memCalls _ _ _ _ _ _ _ _ _ _ _ reach (fun a h => dirty a (active a h)) memSym mem
        (fun a ha => agree a ha)).symm) run
  refine ⟨mem'', run', fun a ha => ?_, fun a ha => ?_⟩
  · rcases same a with e | ⟨old, new⟩
    · exact e.symm
    · rw [new, old, agree a ha]
  · have priv := ReachD.dirty_subset_private (fun _ _ _ _ _ _ _ r => (admissible.frame _ _ _ _ _ _ _ r).2.2.2.2.2.1)
      reach
    have frame := (admissible.host _ _ _ _ _ _ _ _ _ _ _ reach active priv).2.1 c.st.mem rv mem'' env'
      (fun _ _ => rfl)
    exact (frame.2 run' _ run').2 a (.inr ⟨allocates, ha.2⟩)

end Run

/-- A cursor that the rewrite reaches is the image of one that the raw program reaches. -/
private theorem reach_back {facts : List CellNormal.FuncFacts} {raw norm : Program} {x : Input} (ok : CellNormal.checkNormal facts raw norm = true)
    {blk' : Block} (found' : findBlock? norm.entry.blocks.toList 0 = some blk') :
    ∃ blk, findBlock? raw.entry.blocks.toList 0 = some blk ∧ ∀ c', CursorReach norm (initCursor norm x blk') c' →
      ∃ c, CursorReach raw (initCursor raw x blk) c ∧ CellNormal.Rel c c' := by
  obtain ⟨blk, found, rel⟩ := CellNormal.Rel.init_back ok (x := x) found'
  refine ⟨blk, found, fun c' reach' => ?_⟩
  induction reach' with
  | first => exact ⟨_, .first, rel⟩
  | step _ one ih =>
    obtain ⟨a, reach, rel⟩ := ih
    obtain ⟨b, step, rel'⟩ := CellNormal.sim_step_back ok rel one
    exact ⟨b, .step reach step, rel'⟩
  | @enter c' dst name args rest hg blk2 _ head helper entry ih =>
    obtain ⟨a, reach, rel⟩ := ih
    obtain ⟨s, ss, f, head', one, holds, _⟩ := rel.next_back head
    obtain rfl : _ = s := (CellNormal.checkStmt_sound holds one).resolve_right fun w => by cases w.2.1
    obtain ⟨hf, blk1, helper', entry', _, inner⟩ := CellNormal.Rel.call_back ok (vals := args.toList.map c'.st.vregs)
      (mem := c'.st.mem) (sp := c'.st.stackPtr + 4096) (ro := c'.st.rodataBase) (bytes := c'.st.rodataBytes)
      (env := c'.env) helper entry
    refine ⟨calleeInit a hf blk1 args, .enter reach head' helper' entry', ?_⟩
    unfold calleeInit
    rw [show a.st = c'.st from rel.st.symm, show a.env = c'.env from rel.env.symm]
    exact inner
  | @enterTagWord c' tag word name args rest hg blk2 _ head helper entry ih =>
    obtain ⟨a, reach, rel⟩ := ih
    obtain ⟨s, ss, f, head', one, holds, _⟩ := rel.next_back head
    obtain rfl : _ = s := (CellNormal.checkStmt_sound holds one).resolve_right fun w => by cases w.2.1
    obtain ⟨hf, blk1, helper', entry', _, inner⟩ := CellNormal.Rel.call_back ok (vals := args.toList.map c'.st.vregs)
      (mem := c'.st.mem) (sp := c'.st.stackPtr + 4096) (ro := c'.st.rodataBase) (bytes := c'.st.rodataBytes)
      (env := c'.env) helper entry
    refine ⟨calleeInit a hf blk1 args, .enterTagWord reach head' helper' entry', ?_⟩
    unfold calleeInit
    rw [show a.st = c'.st from rel.st.symm, show a.env = c'.env from rel.env.symm]
    exact inner

/-- The rewrite makes the same calls. -/
private theorem cellCalls_normal {facts : List CellNormal.FuncFacts} {raw norm : Program} {x : Input}
    (ok : CellNormal.checkNormal facts raw norm = true) (allocates : raw.allocates = true) (h : CellCalls raw x) :
    CellCalls norm x := by
  intro _ blk' c' dst args rest found' reach' head
  obtain ⟨blk, found, back⟩ := reach_back ok (x := x) found'
  obtain ⟨c, reach, rel⟩ := back c' reach'
  obtain ⟨s, ss, f, head', one, holds, _⟩ := rel.next_back head
  obtain rfl : _ = s := (CellNormal.checkStmt_sound holds one).resolve_right fun w => by cases w.2.1
  rw [rel.st, rel.env]
  exact h allocates blk c dst args ss found reach head'

/-- The raw program keeps away from the stack cell. `optProg` is the program the raw one is optimized to. -/
theorem cellClean_of_check {target optProg : Program} (k : RawCellCheck target) {x : Input} {s : SvmState}
    (valid : ∃ specs ixLen, ValidSerializedInput s x.ptr specs ixLen) (ptr : x.ptr = ACC_MEM_LO)
    (memory : x.initMem = s.mem) (zeroCell : loadBytes x.initMem stackCell .b8 = 0)
    (hRo : target.rodata = optProg.rodata) (spEq0 : x.initStackSp = sbpfInitStackSp)
    (mirror0 : RodataMirror x.initMem x.rodataBase optProg.rodata)
    (roBound : x.rodataBase.toNat + optProg.rodata.size ≤ STACK_MEM_LO.toNat) (cpi : CellCalls target x) :
    CellClean target x := by
  by_cases allocates : target.allocates = true
  case neg => exact CellClean.of_no_alloc (by simpa using allocates)
  have rodata : k.norm.rodata = target.rodata := by
    have h := k.hNorm
    unfold CellNormal.checkNormal at h
    rw [Bool.and_eq_true] at h
    exact (ByteArray.ext (by simpa using h.2)).symm
  -- the same input, with no private region: there are no spills before registers are allocated
  let region := frameSpillPrivate k.norm k.frame (noSpill k.norm.entry) (k.norm.helpers.toList.map noSpill)
    x.initStackSp
  have empty : ∀ a, ¬ region a := by
    rintro a ⟨d, hc, u, reach, off, i, lo, hi, _, _⟩
    have : ∃ f, hc = noSpill f := by
      have member := reach.2.2
      cases u with
      | zero => exact ⟨_, List.mem_singleton.1 member⟩
      | succ i =>
        simp only [nodeCerts] at member
        split at member
        case h_2 => cases member
        case h_1 =>
          obtain ⟨f, _, rfl⟩ := List.mem_map.1 (List.mem_filter.1 member).1
          exact ⟨f, rfl⟩
    obtain ⟨f, rfl⟩ := this
    have : fcTotal (noSpill f) = fcBase (noSpill f) := rfl
    omega
  let xr : Input := { x with privateRegion := region }
  have sameMem : ∀ m1 m2 : UInt64 → UInt8, MemAgreeOutside region m1 m2 → m1 = m2 :=
    fun _ _ h => funext fun a => h a (empty a)
  have cpiPriv : HostRespectsPrivate region x.hostState.cpiHandler x.hostState.cpiReturnDataHandler :=
    ⟨fun m1 m2 _ h _ => by cases sameMem m1 m2 h; exact ⟨rfl, fun _ _ => rfl⟩,
      fun m1 m2 _ h _ => by cases sameMem m1 m2 h; rfl⟩
  have mirror : RodataMirror x.initMem x.rodataBase k.norm.rodata := by
    rw [rodata, hRo]
    exact mirror0
  have bound : x.rodataBase.toNat + k.norm.rodata.size ≤ STACK_MEM_LO.toNat := by
    rw [rodata, hRo]
    exact roBound
  have spEq : xr.initStackSp = sbpfInitStackSp := spEq0
  have lay := k.hLayout
  have frames := k.hLayout
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at lay
  have bounds := sbpfInitStackSp_frame_bounds lay.1.1.2 lay.1.1.1
  have spNat : xr.initStackSp.toNat = sbpfInitStackSp.toNat := congrArg _ spEq
  have lo : STACK_MEM_LO.toNat + k.frame.maxFrameBytes ≤ xr.initStackSp.toNat := spNat ▸ bounds.1
  have hi : xr.initStackSp.toNat + 4096 * k.frame.maxDepth ≤ STACK_MEM_HI.toNat := spNat ▸ bounds.2
  have host := k.hHost
  simp only [checkHostSafeAlloc, checkAllocSyscalls, Bool.and_eq_true] at host
  have zero : loadBytes xr.initMem stackCell .b8 = 0 := zeroCell
  have admissible : RuntimeAdmissibility k.norm (noSpill k.norm.entry) (k.norm.helpers.toList.map noSpill) xr :=
    runtimeAdmissibility_of_layout k.hLayout k.hFrames k.hSpill k.hParams k.hEnv valid ptr memory spEq rfl
      mirror (fun _ => zero) bound cpiPriv (syscallRodataOk_of_checkAllocSyscalls
        (by simp only [checkAllocSyscalls, Bool.and_eq_true]; exact host.1.1) k.hSpill) ?host
  case host =>
    obtain ⟨walk?, hWalk, hInit⟩ := exists_initSpill (p := k.norm) (scert := k.spill) (x := xr) k.hParams k.hEnv
      valid ptr memory
    exact hostSafe_of_checkHostSafeAlloc (spEq ▸ k.hHost) walk? hWalk k.hLayout k.hFrames lo hi (spEq ▸ k.hSpill) rfl
      hInit (fun _ => zero) (invokeSafe_of_private_empty empty)
  have calls : ∀ f fc d saved D sym dst args rest (st : IRState) (env : Host),
      ReachD k.norm (noSpill k.norm.entry) (k.norm.helpers.toList.map noSpill) xr f fc d saved D
        (.stmts (.syscall dst sym args :: rest)) st env →
      (∀ a, ActiveAndSaved fc st.stackPtr saved a → xr.privateRegion a) →
      PdaWitness.isPdaSym sym = true → ∀ m, MemAgreeOutside (CellByte k.norm.allocates) st.mem m →
      SameReads (evalCallArgs st args) env st.mem m := by
    intro f fc d saved D sym dst args rest st env reach inPrivate pda m agree passes
    obtain ⟨walk?, hWalk, hInit⟩ := exists_initSpill (p := k.norm) (scert := k.spill) (x := xr) k.hParams k.hEnv
      valid ptr memory
    have checks : PdaWitness.checkPdaArgs (spillSites k.frame (noSpill k.norm.entry)
        (k.norm.helpers.toList.map noSpill) xr.initStackSp.toNat k.spill k.norm PdaWitness.isPdaSym) k.norm = true := by
      rw [spEq]
      refine (Bool.or_eq_true _ _ |>.mp host.1.2).resolve_left fun static => ?_
      have mem := syscall_sym_mem_of_hasOnlySyscallsIn static (reach_to_irReach reach.toReach)
      simp only [PdaWitness.isPdaSym, Bool.or_eq_true, beq_iff_eq] at pda
      rcases pda with rfl | rfl
      · simp [staticHostSyscalls] at mem
      · simp [staticHostSyscalls] at mem
    have noneActive : ∀ a, ¬ ActiveAndSaved fc st.stackPtr saved a := fun a h => empty a (inPrivate a h)
    have safe := PdaWitness.pdaArgs_safe_of_spill (x := xr) walk? hWalk checks k.hLayout k.hFrames lo hi
      (spEq ▸ k.hSpill) rfl hInit (fun _ => zero) (checkSpillProgFrame_allocLo k.hSpill k.hAllocates)
      (priv := CellByte k.norm.allocates) (D := CellByte k.norm.allocates) (machMem := m) (env := env) reach pda
      (fun a ha => absurd ha (noneActive a)) (fun _ h => h)
      (fun a h => .inr ⟨h.2.1, Nat.lt_trans h.2.2 (by decide)⟩) agree
    simp only [PdaWitness.isPdaSym, Bool.or_eq_true, beq_iff_eq] at pda
    have pair : decodeSignerSeedGroup st.mem (evalCallArgs st args).1 (evalCallArgs st args).2.1.toNat =
          decodeSignerSeedGroup m (evalCallArgs st args).1 (evalCallArgs st args).2.1.toNat ∧
        LowerSyscallFraming.BytesVisible (CellByte k.norm.allocates) (evalCallArgs st args).2.2.1 32 := by
      rcases pda with rfl | rfl
      · exact ⟨(safe passes).1, (safe passes).2.1⟩
      · exact ⟨(safe passes).1, (safe passes).2.1⟩
    exact ⟨pair.1, LowerSyscallFraming.readBytes_agree _ (SvmState.ofMemMeta st.mem env) (SvmState.ofMemMeta m env)
      _ 32 agree pair.2⟩
  have memCalls : ∀ f fc d saved D sym dst args rest (st : IRState) (env : Host),
      ReachD k.norm (noSpill k.norm.entry) (k.norm.helpers.toList.map noSpill) xr f fc d saved D
        (.stmts (.syscall dst sym args :: rest)) st env →
      (∀ a, ActiveAndSaved fc st.stackPtr saved a → xr.privateRegion a) →
      MemAllocWitness.isMemSym sym = true → ∀ m, MemAgreeOutside (CellByte k.norm.allocates) st.mem m →
      SameMemReads sym (evalCallArgs st args) st.mem m := by
    intro f fc d saved D sym dst args rest st env reach inPrivate memSym m agree
    obtain ⟨walk?, hWalk, hInit⟩ := exists_initSpill (p := k.norm) (scert := k.spill) (x := xr) k.hParams k.hEnv
      valid ptr memory
    have checks : MemAllocWitness.checkMemAllocArgs (spillSites k.frame (noSpill k.norm.entry)
        (k.norm.helpers.toList.map noSpill) xr.initStackSp.toNat k.spill k.norm MemAllocWitness.isMemSym) k.norm = true := by
      rw [spEq]
      refine (Bool.or_eq_true _ _ |>.mp host.2).resolve_left fun noMem => ?_
      have mem := syscall_sym_mem_of_hasOnlySyscallsIn noMem (reach_to_irReach reach.toReach)
      simp only [MemAllocWitness.isMemSym, Bool.or_eq_true, beq_iff_eq] at memSym
      rcases memSym with (rfl | rfl) | rfl
      · simp [staticHostSyscalls, pdaSyscalls] at mem
      · simp [staticHostSyscalls, pdaSyscalls] at mem
      · simp [staticHostSyscalls, pdaSyscalls] at mem
    have noneActive : ∀ a, ¬ ActiveAndSaved fc st.stackPtr saved a := fun a h => empty a (inPrivate a h)
    have safe := MemAllocWitness.memAllocArgs_safe_of_spill (x := xr) walk? hWalk checks k.hLayout k.hFrames lo hi
      (spEq ▸ k.hSpill) rfl hInit (fun _ => zero) (checkSpillProgFrame_allocLo k.hSpill k.hAllocates)
      (priv := CellByte k.norm.allocates) (D := CellByte k.norm.allocates) (machMem := m) (env := env) reach memSym
      (fun a ha => absurd ha (noneActive a)) (fun _ h => h)
      (fun a h => .inr ⟨h.2.1, Nat.lt_trans h.2.2 (by decide)⟩)
    simp only [MemAllocWitness.isMemSym, Bool.or_eq_true, beq_iff_eq] at memSym
    rcases memSym with (rfl | rfl) | rfl
    · simp only [SameMemReads, ↓reduceIte]
      intro hNe hNo i hi
      exact agree _ (bytesVisible_ofNat (safe hNe hNo).1 i hi)
    · simp [SameMemReads]
    · simp only [SameMemReads]
      split
      · contradiction
      · split
        · intro hAl
          exact ⟨fun i hi => agree _ (bytesVisible_ofNat (safe hAl).1 i hi), fun i hi => agree _ (bytesVisible_ofNat (safe hAl).2.1 i hi)⟩
        · trivial
  have clean : CellClean k.norm xr :=
    cellClean_of_admissible admissible rfl k.hArity k.hAllocates host.1.1.1.2
      (cellCalls_normal k.hNorm allocates (show CellCalls target xr from cpi))
      (fun _ _ _ _ _ _ _ _ reach => (RuntimeHostHandlers.reach_host_handlers reach.toReach)) calls memCalls
      fun _ _ _ _ _ _ _ _ _ _ reach => by
        obtain ⟨walk?, hWalk, hInit⟩ := exists_initSpill (p := k.norm) (scert := k.spill) (x := xr) k.hParams k.hEnv
          valid ptr memory
        have h := reach_invoke_header walk? hWalk k.hLayout k.hFrames lo hi (spEq ▸ k.hSpill) rfl hInit
          (fun _ => zero) reach k.hAllocates
        exact ⟨⟨fun i small cell => h.2.1 i small _ cell rfl, fun i small cell => h.1 i small _ cell rfl⟩,
          h.2.2.2.2.imp_right fun x => x.2.2⟩
  exact cellClean_of_normal k.hNorm ⟨clean.statements, clean.syscalls, clean.refusals, clean.headers⟩ allocates k.hAllocates

/-- `HostSafePriv` of the emitted program of a program with `alloc`, at a top-level input. -/
theorem hostSafe_of_alloc {p : Program} {ec : FuncCert} {hs : List FuncCert} {fcert : FrameLayoutCert}
    {scert : SpillProgCert} {entryParam : VReg} {x : Input} {s : SvmState}
    (alloc : checkHostSafeAlloc fcert ec hs (sbpfInitStackSp.toNat : Int) scert p = true) (lay : checkFrameLayout fcert p = true)
    (certs : checkCertFrames fcert ec hs = true)
    (spill : checkSpillProgFrame fcert ec hs (sbpfInitStackSp.toNat : Int) scert p = true)
    (params : p.entry.params = #[entryParam])
    (env : scert.entry.summary.calleeEntry = { entries := [(entryParam, .inputPtr 0 0)] })
    (contract : RuntimeInputContract x s) (spEq : x.initStackSp = sbpfInitStackSp)
    (priv : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (invoke : InvokeSafe p ec hs x) :
    HostSafePriv p ec hs (frameSpillPrivate p fcert ec hs x.initStackSp) x := by
  rw [← priv]
  have l := lay
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at l
  have bounds := sbpfInitStackSp_frame_bounds l.1.1.2 l.1.1.1
  obtain ⟨walk?, hWalk, hInit⟩ := exists_initSpill (p := p) (scert := scert) (x := x) params env
    contract.serializedValid contract.ptrEq contract.inputRep.1
  exact hostSafe_of_checkHostSafeAlloc (spEq ▸ alloc) walk? hWalk lay certs (spEq ▸ bounds.1) (spEq ▸ bounds.2)
    (spEq ▸ spill) priv hInit (fun _ => contract.stackZero) invoke

end LeanSVM.Compiler.CellCheck

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CellCheck."
