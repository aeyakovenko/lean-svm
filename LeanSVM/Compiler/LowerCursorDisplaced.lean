import LeanSVM.Compiler.LowerCursorCore
import LeanSVM.Compiler.LowerCursorScratch
import LeanSVM.Compiler.LowerCursorScratchCompose
import LeanSVM.Compiler.LowerClockRegionSim
import LeanSVM.Compiler.LowerABIOrdinary
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Verify.Hygiene

/-!
Scratch-aware cursor simulation with displaced clock-buffer regions and full ABI frames.
Connects `LowerDisplacedLayout`, `LowerClockRelocate`, `LowerClockNoEscape`,
`LowerClockRegionSim`, `LowerCursorScratch`, and `LowerCursorScratchCompose`.
-/

namespace LeanSVM.Compiler.LowerCursorDisplaced

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerScratchObs LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerStackAlloc.Cursor
open LeanSVM.Compiler.LowerDisplacedLayout LeanSVM.Compiler.LowerClockRelocate
open LeanSVM.Compiler.LowerClockNoEscape LeanSVM.Compiler.LowerClockRegionSim
open LeanSVM.Compiler.LowerCursorScratch LeanSVM.Compiler.LowerCursorScratchCompose
open LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Verify

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Step-counted source execution for composing single-step and multi-step region simulations. -/
inductive MonoStepN (m : MonoProgram) (ro : MonoRodata) : Nat → MonoState → MonoState → Prop
  | zero (s : MonoState) : MonoStepN m ro 0 s s
  | succ {k a b c} : MonoStep m ro a b → MonoStepN m ro k b c → MonoStepN m ro (k + 1) a c

theorem monoStepN_of_star {m ro a b} (h : MonoStepStar m ro a b) :
    ∃ k, MonoStepN m ro k a b := by
  induction h with
  | refl s => exact ⟨0, .zero s⟩
  | step hs _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .succ hs hk⟩

theorem monoStepN_to_star {m ro k a b} (h : MonoStepN m ro k a b) :
    MonoStepStar m ro a b := by
  induction h with
  | zero s => exact .refl s
  | succ hs _ ih => exact .step hs ih

theorem monoStepStar_trans {m ro a b c}
    (h1 : MonoStepStar m ro a b) (h2 : MonoStepStar m ro b c) :
    MonoStepStar m ro a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem monoStepN_prefix_halted {m ro a mid y k1 k}
    (h1 : MonoStepN m ro k1 a mid) (h2 : MonoStepN m ro k a (.halted y)) :
    k1 ≤ k ∧ MonoStepN m ro (k - k1) mid (.halted y) := by
  induction h1 generalizing k with
  | zero s =>
    exact ⟨Nat.zero_le k, by simpa using h2⟩
  | @succ n x mid1 mid2 hs hrest ih =>
    cases h2 with
    | zero => cases hs
    | succ hs' h2' =>
      cases monoStep_deterministic hs hs'
      obtain ⟨hle, hrem⟩ := ih h2'
      refine ⟨Nat.succ_le_succ hle, ?_⟩
      simpa [Nat.succ_sub_succ_eq_sub] using hrem

private theorem writeByte_preserves_memAgreeOutside (region : UInt64 → Prop)
    (m₁ m₂ : UInt64 → UInt8) (p : UInt64) (b : UInt8)
    (hm : MemAgreeOutside region m₁ m₂) :
    MemAgreeOutside region (writeByte m₁ p b) (writeByte m₂ p b) := by
  intro addr hnot
  simp only [writeByte]
  split
  · rfl
  · exact hm addr hnot

private theorem storeBytes_preserves_memAgreeOutside (region : UInt64 → Prop)
    (m₁ m₂ : UInt64 → UInt8) (p : UInt64) (sz : MemSize) (v : UInt64)
    (hm : MemAgreeOutside region m₁ m₂) :
    MemAgreeOutside region (storeBytes m₁ p sz v) (storeBytes m₂ p sz v) := by
  cases sz with
  | b1 =>
    exact writeByte_preserves_memAgreeOutside region m₁ m₂ p _ hm
  | b2 =>
    apply writeByte_preserves_memAgreeOutside
    exact writeByte_preserves_memAgreeOutside region m₁ m₂ p _ hm
  | b4 =>
    apply writeByte_preserves_memAgreeOutside
    apply writeByte_preserves_memAgreeOutside
    apply writeByte_preserves_memAgreeOutside
    exact writeByte_preserves_memAgreeOutside region m₁ m₂ p _ hm
  | b8 =>
    apply writeByte_preserves_memAgreeOutside
    apply writeByte_preserves_memAgreeOutside
    apply writeByte_preserves_memAgreeOutside
    apply writeByte_preserves_memAgreeOutside
    apply writeByte_preserves_memAgreeOutside
    apply writeByte_preserves_memAgreeOutside
    apply writeByte_preserves_memAgreeOutside
    exact writeByte_preserves_memAgreeOutside region m₁ m₂ p _ hm

/-- `sol_get_clock_sysvar` only overwrites its 40-byte output buffer with host clock fields,
    so it respects arbitrary compiler-private scratch regions. -/
theorem respects_clock (region : UInt64 → Prop) :
    LowerEffects.Respects region "sol_get_clock_sysvar" := by
  intro args m₁ m₂ h rv m₁' h' hm hc
  rw [clock_call] at hc ⊢
  by_cases hz : (args.1 == 0) = true
  · simp only [hz, ite_true, Option.some.injEq, Prod.mk.injEq] at hc ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact ⟨m₂, ⟨rfl, rfl, rfl⟩, hm⟩
  · simp only [hz, Bool.false_eq_true, ite_false] at hc ⊢
    by_cases hg : (decide (args.1.toNat ≥ ACC_MEM_LO.toNat) || args.1.toNat % 8 != 0) = true
    · simp only [hg, ite_true] at hc
      contradiction
    · simp only [hg, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hc ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hc
      refine ⟨(clockWrite args.1 (SvmState.ofMemMeta m₂ h)).mem, ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [clock_memory, clock_memory]
      have hslot : (SvmState.ofMemMeta m₁ h).slot = (SvmState.ofMemMeta m₂ h).slot := rfl
      have hest : (SvmState.ofMemMeta m₁ h).epochStartTimestamp =
          (SvmState.ofMemMeta m₂ h).epochStartTimestamp := rfl
      have hepoch : (SvmState.ofMemMeta m₁ h).epoch = (SvmState.ofMemMeta m₂ h).epoch := rfl
      have hlead : (SvmState.ofMemMeta m₁ h).leaderScheduleEpoch =
          (SvmState.ofMemMeta m₂ h).leaderScheduleEpoch := rfl
      have hts : (SvmState.ofMemMeta m₁ h).unixTimestamp =
          (SvmState.ofMemMeta m₂ h).unixTimestamp := rfl
      rw [hslot, hest, hepoch, hlead, hts]
      exact storeBytes_preserves_memAgreeOutside region _ _ _ .b8 _
        (storeBytes_preserves_memAgreeOutside region _ _ _ .b8 _
          (storeBytes_preserves_memAgreeOutside region _ _ _ .b8 _
            (storeBytes_preserves_memAgreeOutside region _ _ _ .b8 _
              (storeBytes_preserves_memAgreeOutside region _ _ _ .b8 _ hm))))

/-- `sol_get_rent_sysvar` only overwrites its 24-byte output buffer with host rent fields,
    so it respects arbitrary compiler-private scratch regions. -/
theorem respects_rent (region : UInt64 → Prop) :
    LowerEffects.Respects region "sol_get_rent_sysvar" := by
  intro args m₁ m₂ h rv m₁' h' hm hc
  simp only [solanaSyscallSem, sysGetRent] at hc ⊢
  by_cases hz : (args.1 == 0) = true
  · simp only [hz, ite_true, Option.some.injEq, Prod.mk.injEq] at hc ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact ⟨m₂, ⟨rfl, rfl, rfl⟩, hm⟩
  · simp only [hz, Bool.false_eq_true, ite_false] at hc ⊢
    by_cases hg : (decide (args.1.toNat ≥ ACC_MEM_LO.toNat) || args.1.toNat % 8 != 0) = true
    · simp only [hg, ite_true] at hc
      contradiction
    · simp only [hg, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hc ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hc
      have hrent : (SvmState.ofMemMeta m₁ h).rent = (SvmState.ofMemMeta m₂ h).rent := rfl
      rw [hrent]
      refine ⟨((SvmState.ofMemMeta m₂ h).writeBytes args.1 (SvmState.ofMemMeta m₂ h).rent.toBytes).mem,
        ?_, LowerSyscallFraming.writeBytes_agree region (SvmState.ofMemMeta m₁ h)
          (SvmState.ofMemMeta m₂ h) args.1 _ hm⟩
      rw [LowerSyscallFraming.writeBytes_meta, LowerSyscallFraming.writeBytes_meta,
        SvmState.toMeta_ofMemMeta, SvmState.toMeta_ofMemMeta]
      exact ⟨rfl, rfl, rfl⟩

/-- Check a standalone syscall node under ABI frames. Its soundness takes the syscall's
    `SyscallRespectsPrivate` framing as a premise, whatever the symbol. -/
def checkSafeSyscallABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  OrdinaryLift.Effects.checkSyscall ctx n && match n.srcCode with
  | .letBind _ (.externCall sym _) _ =>
    sym == "sol_get_clock_sysvar" || sym == "sol_get_rent_sysvar" || sym == "sol_log_64_" ||
      sym == "sol_create_program_address" || sym == "sol_try_find_program_address" ||
      sym == "sol_invoke_signed_c" || sym == "sol_set_return_data" || sym == "sol_memset_" ||
      sym == "sol_get_return_data"
  | _ => false

/-- Source-side syscall privacy framing: at a certificate-node `externCall`, the host call
    produces identical return code, host metadata, and outside-private memory for any memory
    agreeing outside `x.privateRegion`. Automatic for `log64`, `memset`, `clock`, and empty
    `privateRegion`, and discharged by `LowerSyscallFraming` for PDA and CPI syscalls. -/
def SyscallRespectsPrivate (x : Input) (ms : MonoState) : Prop :=
  ∀ dst sym args body env k mc xs callArgs rv mem host mem2,
    ms = .running (.letBind dst (.externCall sym args) body) env k mc →
    evalAtoms env args = some xs →
    sysArgs xs = some callArgs →
    MemAgreeOutside x.privateRegion mc.mem mem2 →
    solanaSyscallSem.call sym callArgs mc.mem mc.host = some (rv, mem, host) →
    ∃ mem', solanaSyscallSem.call sym callArgs mem2 mc.host = some (rv, mem', host) ∧
      MemAgreeOutside x.privateRegion mem mem'

/-- Every `sol_sha256` syscall at this source state reads its slice descriptors and slice bytes
    exclusively outside `x.privateRegion`. -/
def Sha256ReadsOutsidePrivate (x : Input) (ms : MonoState) : Prop :=
  ∀ dst args body env k mc p n out,
    ms = .running (.letBind dst (.externCall "sol_sha256" args) body) env k mc →
    evalAtoms env args = some [.scalar p, .scalar n, .scalar out] →
    LowerSyscallFraming.SlicesVisible x.privateRegion (SvmState.ofMemMeta mc.mem mc.host) p n.toNat

/-- Under `SlicesVisible`, `sol_sha256` preserves `MemAgreeOutside` on both memory views. -/
theorem sha256_respects_of_slices {region : UInt64 → Prop} {p n out a4 a5 : UInt64}
    {m₁ m₂ : UInt64 → UInt8} {h : SvmMeta} {rv : UInt64} {m₁' : UInt64 → UInt8} {h' : SvmMeta}
    (hm : MemAgreeOutside region m₁ m₂)
    (hs : LowerSyscallFraming.SlicesVisible region (SvmState.ofMemMeta m₁ h) p n.toNat)
    (hc : solanaSyscallSem.call "sol_sha256" (p, n, out, a4, a5) m₁ h = some (rv, m₁', h')) :
    ∃ m₂', solanaSyscallSem.call "sol_sha256" (p, n, out, a4, a5) m₂ h = some (rv, m₂', h') ∧
      MemAgreeOutside region m₁' m₂' := by
  simp only [solanaSyscallSem, sysSha256] at hc ⊢
  rw [← LowerSyscallFraming.nullSlices_agree region (SvmState.ofMemMeta m₁ h)
    (SvmState.ofMemMeta m₂ h) p n.toNat hm hs]
  by_cases hg : (out == 0 || (n != 0 && (p == 0 || p.toNat % 8 != 0)) || n > 20000 ||
      (SvmState.ofMemMeta m₁ h).hasNullSlice p n.toNat) = true
  · simp [hg] at hc
  · simp only [hg, Bool.false_eq_true, ite_false] at hc ⊢
    cases hc
    rw [← LowerSyscallFraming.readSlices_agree region (SvmState.ofMemMeta m₁ h)
      (SvmState.ofMemMeta m₂ h) p n.toNat hm hs]
    refine ⟨((SvmState.ofMemMeta m₂ h).writeBytes out
        (Sha256.hash ((SvmState.ofMemMeta m₁ h).readSliceVec p n.toNat))).mem, ?_,
      LowerSyscallFraming.writeBytes_agree region (SvmState.ofMemMeta m₁ h)
        (SvmState.ofMemMeta m₂ h) out _ hm⟩
    rw [LowerSyscallFraming.writeBytes_meta, LowerSyscallFraming.writeBytes_meta,
      SvmState.toMeta_ofMemMeta, SvmState.toMeta_ofMemMeta]

/-- Check a standalone 3-argument `sol_sha256` syscall node under cursor-scratch ABI frames. -/
def checkSha256ABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  OrdinaryLift.Effects.checkSyscall ctx n && match n.srcCode with
  | .letBind _ (.externCall sym args) _ => sym == "sol_sha256" && args.length == 3
  | _ => false

theorem checkSha256ABI_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkSha256ABI ctx n = true) :
    NodeSimulationWith (withFacts LowerABIEndToEnd.abiK) Sha256ReadsOutsidePrivate ctx n := by
  obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
  apply lift_simulation (compute_checked ctx.target)
  intro ks x ms ic cs hr hsha
  apply OrdinaryLift.Effects.checkSyscall_sound_at hc x ks ms ic cs hr
  intro dst sym args body env k mc rv mem host hcode hms rs heval hlen _ hcall
  simp only [hcode, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨rfl, hlen3⟩ := hs
  have hrlen : rs.length = 3 := hlen.symm.trans hlen3
  cases rs with
  | nil => simp at hrlen
  | cons r0 rs1 =>
    cases rs1 with
    | nil => simp at hrlen
    | cons r1 rs2 =>
      cases rs2 with
      | nil => simp at hrlen
      | cons r2 rs3 =>
        cases rs3 with
        | cons _ _ => simp at hrlen
        | nil =>
          obtain ⟨_, _, _, _, hms', _, _, _, _, _, _, hm, _⟩ := hr
          rw [hms'] at hms
          cases hms
          have hvis := hsha dst args body env k mc (ic.st.vregs r0) (ic.st.vregs r1) (ic.st.vregs r2)
            (hcode ▸ hms') heval
          have hargs : evalCallArgs ic.st [r0, r1, r2].toArray =
              (ic.st.vregs r0, ic.st.vregs r1, ic.st.vregs r2, 0, 0) := by
            simp [evalCallArgs]
          rw [hargs] at hcall ⊢
          exact sha256_respects_of_slices hm hvis hcall

/-- Matched source shape for a displaced 40-byte clock-slot region, supporting both
    direct `externCall` and `LowerExtract.syscallBinding`'s wrapped `ctor 0` form. -/
structure DisplacedClockShape where
  allocRes : MonoVar
  sizeAtom : MonoAtom
  stateAtom : MonoAtom
  ptrVar : MonoVar
  rcVar : MonoVar
  rcPair? : Option MonoVar
  loadRes : MonoVar
  loadStateAtom : MonoAtom
  slotVar : MonoVar
  body : MonoCode
  deriving DecidableEq

/-- Extract the source shape of a displaced clock-slot region. -/
def matchDisplacedClockCode : MonoCode → Option DisplacedClockShape
  | .letBind allocRes (.app fn [sizeAtom, stateAtom])
      (.letBind ptrVar (.proj 0 allocRes')
        (.letBind rcVar (.externCall sym [.var ptrVar1]) rest)) =>
    if fn == `LeanSVM.rawStackAlloc && allocRes' == allocRes &&
        sym == "sol_get_clock_sysvar" && ptrVar1 == ptrVar then
      match rest with
      | .letBind rcPair (.ctor 0 [.var rcVar', .erased])
          (.letBind loadRes (.app loadFn [.var ptrVar2, loadStateAtom])
            (.letBind slotVar (.proj 0 loadRes') body)) =>
        if rcVar' == rcVar && loadFn == `LeanSVM.rawLoadU64 &&
            ptrVar2 == ptrVar && loadRes' == loadRes then
          some ⟨allocRes, sizeAtom, stateAtom, ptrVar, rcVar, some rcPair,
            loadRes, loadStateAtom, slotVar, body⟩
        else none
      | .letBind loadRes (.app loadFn [.var ptrVar2, loadStateAtom])
          (.letBind slotVar (.proj 0 loadRes') body) =>
        if loadFn == `LeanSVM.rawLoadU64 && ptrVar2 == ptrVar && loadRes' == loadRes then
          some ⟨allocRes, sizeAtom, stateAtom, ptrVar, rcVar, none,
            loadRes, loadStateAtom, slotVar, body⟩
        else none
      | _ => none
    else none
  | _ => none

/-- Extract the IR target site of a displaced clock-slot region. -/
def displacedClockSite? (ctx : LowerCtx) (n : LowerNode) :
    Option (DisplacedClockShape × Func × VReg × Int16 × Option VReg × VReg) := do
  let shape ← matchDisplacedClockCode n.srcCode
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  match b.stmts.toList.drop n.irLoc.stmtIdx with
  | .stackAddr rPtr off :: .syscall dRc sym args :: .load .b8 rSlot rPtr2 0 :: _ =>
    if sym == "sol_get_clock_sysvar" && args == #[rPtr] && rPtr2 == rPtr then
      some (shape, f, rPtr, off, dRc, rSlot)
    else none
  | _ => none

/-- Source variables of a second read, `Clock.unix_timestamp` at byte 32 of the buffer:
    `c32 := 32`, `p32 := buf + c32`, `res2 := rawLoadU64 p32`, then `cases res2` binds `ts st2`. -/
structure ClockTs where
  c32 : MonoVar
  p32 : MonoVar
  res2 : MonoVar
  ts : MonoVar
  st2 : MonoVar
  deriving DecidableEq

/-- IR registers of the second read: the constant 32, the address and the loaded word. -/
structure ClockTsRegs where
  rC : VReg
  rP : VReg
  rTs : VReg

/-- A clock read either returns the raw load result or unpacks it to continue, optionally
    reading `unix_timestamp` as well before the buffer pointer dies. -/
inductive ClockUse where
  | direct
  | bind (slot state : MonoVar) (ts? : Option ClockTs) (body : MonoCode)
  deriving DecidableEq

def ClockUse.ts? : ClockUse → Option ClockTs
  | .direct => none
  | .bind _ _ t? _ => t?

/-- Number of statements of the `ok` block the combined step consumes. -/
def ClockUse.okStmts (use : ClockUse) : Nat := if use.ts?.isSome then 4 else 1

/-- Matched source shape for a real `LeanSVM.getClockSlot` displaced 40-byte clock-slot region:
    `rawStackAlloc 40` -> `cases` -> `sol_get_clock_sysvar` -> `ctor 0` -> `cases` ->
    optional `const 0` -> `UInt64.decEq rc 0` -> `cases` (ok arm = tag 1) ->
    `rawLoadU64` followed by a return or a successful `cases` arm. -/
structure BranchedClockShape where
  allocRes : MonoVar
  sizeAtom : MonoAtom
  stateAtom : MonoAtom
  ptrVar : MonoVar
  s1Var : MonoVar
  rcVar : MonoVar
  rcPair : MonoVar
  rcValVar : MonoVar
  s2Var : MonoVar
  zeroVar? : Option MonoVar
  cmpVar : MonoVar
  zeroAtom : MonoAtom
  cmpSwap : Bool
  loadRes : MonoVar
  loadStateAtom : MonoAtom
  use : ClockUse
  deriving DecidableEq

def BranchedClockShape.body (shape : BranchedClockShape) : MonoCode :=
  match shape.use with
  | .direct => .ret shape.loadRes
  | .bind _ _ _ body => body

/-- Matched IR shape for a branched displaced 40-byte clock-slot region. -/
structure BranchedClockIR where
  func : Func
  rPtr : VReg
  off : Int16
  rRc : VReg
  rZeroImm? : Option VReg
  rZero : VReg
  rCmp : VReg
  errBid : BlockId
  okBid : BlockId
  rSlot : VReg
  ts? : Option ClockTsRegs

def matchClockTs (ptrVar state : MonoVar) : MonoCode → Option (ClockTs × MonoCode)
  | .letBind c32 (.atom (.lit (.uint64 off)))
      (.letBind p32 (.app addFn [.var ptr, .var c32'])
        (.letBind res2 (.app loadFn [.var p32', .var state']) (.cases res2' alts _))) =>
    if off == 32 && addFn == `UInt64.add && ptr == ptrVar && c32' == c32 &&
        loadFn == `LeanSVM.rawLoadU64 && p32' == p32 && state' == state && res2' == res2 then
      match alts.find? (fun a => a.1 == 0) with
      | some (_, [ts, st2], body) => some (⟨c32, p32, res2, ts, st2⟩, body)
      | _ => none
    else none
  | _ => none

def matchClockOkArm (ptrVar : MonoVar) :
    MonoCode → Option (MonoVar × MonoAtom × ClockUse)
  | .letBind loadRes (.app loadFn [.var ptrVar2, loadStateAtom]) (.ret result) =>
    if loadFn == `LeanSVM.rawLoadU64 && ptrVar2 == ptrVar && result == loadRes then
      some (loadRes, loadStateAtom, .direct)
    else none
  | .letBind loadRes (.app loadFn [.var ptrVar2, loadStateAtom])
      (.cases loadRes' altsLoad _) =>
    if loadFn == `LeanSVM.rawLoadU64 && ptrVar2 == ptrVar && loadRes' == loadRes then
      match altsLoad.find? (fun a => a.1 == 0) with
      | some (_, [slotVar, s3Var], body) =>
        match matchClockTs ptrVar s3Var body with
        | some (t, body') => some (loadRes, loadStateAtom, .bind slotVar s3Var (some t) body')
        | none => some (loadRes, loadStateAtom, .bind slotVar s3Var none body)
      | _ => none
    else none
  | _ => none

def matchClockCmp (ptrVar rcValVar : MonoVar) :
    MonoCode → Option (Option MonoVar × MonoVar × MonoAtom × Bool ×
      MonoVar × MonoAtom × ClockUse)
  | .letBind zeroVar (.atom (.lit (.uint64 0)))
      (.letBind cmpVar (.app cmpFn [a1, a2]) (.cases cmpVar' altsCmp _)) =>
    if cmpFn == `UInt64.decEq && cmpVar' == cmpVar then
      match altsCmp.find? (fun a => a.1 == 1) with
      | some (_, [], okArm) =>
        match matchClockOkArm ptrVar okArm with
        | some (loadRes, loadStateAtom, use) =>
          if a1 == .var rcValVar then
            some (some zeroVar, cmpVar, a2, false, loadRes, loadStateAtom, use)
          else if a2 == .var rcValVar then
            some (some zeroVar, cmpVar, a1, true, loadRes, loadStateAtom, use)
          else none
        | none => none
      | _ => none
    else none
  | .letBind cmpVar (.app cmpFn [a1, a2]) (.cases cmpVar' altsCmp _) =>
    if cmpFn == `UInt64.decEq && cmpVar' == cmpVar then
      match altsCmp.find? (fun a => a.1 == 1) with
      | some (_, [], okArm) =>
        match matchClockOkArm ptrVar okArm with
        | some (loadRes, loadStateAtom, use) =>
          if a1 == .var rcValVar then
            some (none, cmpVar, a2, false, loadRes, loadStateAtom, use)
          else if a2 == .var rcValVar then
            some (none, cmpVar, a1, true, loadRes, loadStateAtom, use)
          else none
        | none => none
      | _ => none
    else none
  | _ => none

/-- Extract the source shape of a branched `getClockSlot` displaced clock-slot region. -/
def matchBranchedClockCode : MonoCode → Option BranchedClockShape
  | .letBind allocRes (.app fn [sizeAtom, stateAtom]) (.cases allocRes' altsAlloc _) =>
    if fn == `LeanSVM.rawStackAlloc && allocRes' == allocRes then
      match altsAlloc.find? (fun a => a.1 == 0) with
      | some (_, [ptrVar, s1Var],
          .letBind rcVar (.externCall sym [.var ptrVar1])
            (.letBind rcPair (.ctor 0 [.var rcVar', .erased])
              (.cases rcPair' altsRc _))) =>
        if sym == "sol_get_clock_sysvar" && ptrVar1 == ptrVar &&
            rcVar' == rcVar && rcPair' == rcPair then
          match altsRc.find? (fun a => a.1 == 0) with
          | some (_, [rcValVar, s2Var], rest) =>
            match matchClockCmp ptrVar rcValVar rest with
            | some (zeroVar?, cmpVar, zeroAtom, cmpSwap,
                loadRes, loadStateAtom, use) =>
              some ⟨allocRes, sizeAtom, stateAtom, ptrVar, s1Var, rcVar, rcPair,
                rcValVar, s2Var, zeroVar?, cmpVar, zeroAtom, cmpSwap,
                loadRes, loadStateAtom, use⟩
            | none => none
          | _ => none
        else none
      | _ => none
    else none
  | _ => none

/-- The IR of the second read, directly after the first load. -/
def clockTsRegs? (use : ClockUse) (rPtr : VReg) (rest : List Stmt) : Option (Option ClockTsRegs) :=
  match use.ts? with
  | none => some none
  | some _ =>
    match rest with
    | .constImm rC 32 :: .binOp .add64 rP rB rC' :: .load .b8 rTs rP' 0 :: _ =>
      if rB == rPtr && rC' == rC && rP' == rP then some (some ⟨rC, rP, rTs⟩) else none
    | _ => none

/-- Extract the IR target site of a branched displaced clock-slot region. -/
def branchedClockSite? (ctx : LowerCtx) (n : LowerNode) :
    Option (BranchedClockShape × BranchedClockIR) := do
  let shape ← matchBranchedClockCode n.srcCode
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let (rPtr, off, rRc, rZeroImm?, rZero, rCmp) ←
    match b.stmts.toList.drop n.irLoc.stmtIdx with
    | [.stackAddr rPtr off, .syscall (some rRc) sym args,
       .constImm rZ 0, .cmp .eq rCmp l r] =>
      if sym == "sol_get_clock_sysvar" && args == #[rPtr] then
        if l == rRc && r == rZ then some (rPtr, off, rRc, some rZ, rZ, rCmp)
        else if l == rZ && r == rRc then some (rPtr, off, rRc, some rZ, rZ, rCmp)
        else none
      else none
    | [.stackAddr rPtr off, .syscall (some rRc) sym args,
       .cmp .eq rCmp l r] =>
      if sym == "sol_get_clock_sysvar" && args == #[rPtr] then
        if l == rRc then some (rPtr, off, rRc, none, r, rCmp)
        else if r == rRc then some (rPtr, off, rRc, none, l, rCmp)
        else none
      else none
    | _ => none
  match b.term with
  | .brCmpImm .eq rCmp2 0 errBid errArgs okBid okArgs =>
    if rCmp2 == rCmp && errArgs.isEmpty && okArgs.isEmpty then
      let okBlk ← findBlock? f.blocks.toList okBid
      if okBlk.params.isEmpty then
        match okBlk.stmts.toList with
        | .load .b8 rSlot rPtr2 0 :: rest =>
          if rPtr2 == rPtr then
            (clockTsRegs? shape.use rPtr rest).map fun t? =>
              (shape, ⟨f, rPtr, off, rRc, rZeroImm?, rZero, rCmp, errBid, okBid, rSlot, t?⟩)
          else none
        | _ => none
      else none
    else none
  | _ => none

/-- An outgoing helper result need not occupy the top 16 bytes. When the clock
    occupies the top of a helper frame, require every other reservation to end
    below it. The combined-node checker also verifies the full LayoutProg. -/
def branchedClockFrame (p : Program) (ir : BranchedClockIR) : Bool :=
  decide (ir.off.toInt + (align8 40 : Int) ≤ -16) ||
    (!ir.func.isEntry && ir.off == -40 &&
      (irReservationsProg p ir.func ⟨40, ir.off, ir.rPtr, [], []⟩).all fun off =>
        decide (off.toInt + 8 ≤ ir.off.toInt))

/-- Unified displaced-clock stack offset extractor for both straight-line and branched sites.
    Only fires on genuinely combined displaced-clock certificate nodes whose single successor
    advances past the clock load (disjoint from single-step exact-frontier allocation nodes). -/
def displacedClockOff? (ctx : LowerCtx) (n : LowerNode) : Option Int16 :=
  match n.succs with
  | [j] =>
    match ctx.cert.nodes[j]? with
    | none => none
    | some s =>
      match displacedClockSite? ctx n with
      | some (shape, _, _, off, _, _) =>
        if s.srcCode == shape.body &&
            s.irLoc == { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 3 } &&
            decide (off.toInt + (align8 40 : Int) ≤ -16) then
          some off
        else none
      | none =>
        match branchedClockSite? ctx n with
        | some (shape, ir) =>
          if s.srcCode == shape.body &&
              s.irLoc == ⟨n.irLoc.helperLabel?, ir.okBid, shape.use.okStmts⟩ &&
              branchedClockFrame ctx.target ir then
            some ir.off
          else none
        | none => none
  | _ => none

/-- Check that `atom` does not reference a variable shadowed inside the clock region. -/
def loadStateUnshadowed (shape : DisplacedClockShape) : MonoAtom → Bool
  | .erased => true
  | .var v =>
    v != shape.allocRes && v != shape.ptrVar && v != shape.rcVar &&
      (match shape.rcPair? with | none => true | some p => v != p)
  | .lit _ => false

/-- Check register preservation, displaced layout geometry, ABI separation, and pointer non-escape. -/
def checkDisplacedClockCert (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .mem && n.callDepth?.isSome &&
  match n.succs, displacedClockSite? ctx n with
  | [j], some (shape, f, rPtr, off, dRc, rSlot) =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      let fs := atLoc ctx.target rf n.irLoc
      let site : Site := ⟨40, off, rPtr, [], []⟩
      let optAvoids (r? : Option VReg) (rep : VarRep) : Bool :=
        match r? with
        | none => true
        | some r => avoids r rep
      let optJp (r? : Option VReg) : Bool :=
        match r? with
        | none => true
        | some r => decide (jpProtected ctx r s.jpMap)
      let optOut (r? : Option VReg) (out : VReg) : Bool :=
        match r? with
        | none => true
        | some r => out != r
      checkStackAllocProg ctx.target f site (.stackAddr rPtr off) &&
      decide (off.toInt + (align8 40 : Int) ≤ -16) &&
      (allocSize? fs n.varMap shape.sizeAtom == some 40) &&
      allocErased n.varMap shape.stateAtom &&
      allocErased n.varMap shape.loadStateAtom &&
      loadStateUnshadowed shape shape.loadStateAtom &&
      (dRc != some rPtr) &&
      (shape.rcVar != shape.ptrVar) &&
      (shape.rcPair? != some shape.ptrVar) &&
      (shape.loadRes != shape.ptrVar) &&
      decide (findDecl ctx.source `LeanSVM.rawStackAlloc = none) &&
      decide (findDecl ctx.source `LeanSVM.rawLoadU64 = none) &&
      decide (s.srcCode = shape.body) &&
      decide (s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 3 }) &&
      decide (Flow n s) &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
      pendingNotAt ctx n.kont.site n.irLoc &&
      pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } &&
      pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 2 } &&
      (match modeOf ctx n.irLoc.helperLabel? with
        | none => true
        | some sg => sg.out != rPtr && sg.out != rSlot && optOut dRc sg.out) &&
      decide (jpProtected ctx rPtr s.jpMap) &&
      decide (jpProtected ctx rSlot s.jpMap) &&
      optJp dRc &&
      varMapAvoids shape.allocRes s.varMap &&
      varMapAvoids shape.ptrVar s.varMap &&
      varMapAvoids shape.rcVar s.varMap &&
      (match shape.rcPair? with | none => true | some v => varMapAvoids v s.varMap) &&
      varMapAvoids shape.loadRes s.varMap &&
      s.varMap.all (fun p =>
        if p.1 = shape.slotVar then decide (p.2 = .reg rSlot)
        else decide (p ∈ n.varMap) && avoids rPtr p.2 && avoids rSlot p.2 && optAvoids dRc p.2)
  | _, _ => false

def checkDisplacedClock (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkDisplacedClockCert (computeRegFacts ctx.target) ctx n

/-- Scratch-aware cursor relation under `withFacts LowerABIEndToEnd.abiK` and arbitrary private region `priv`. -/
def ScratchRel (priv : Input → Ptr → Prop) (ctx : LowerCtx) (n : LowerNode)
    (ks : List CallFrameRel) (x : Input) (ms : MonoState)
    (ic : IRCursor) (cs : List IRCursor) : Prop :=
  ∃ code env k mc, ms = .running code env k mc ∧
    (AllocationCursor.mk mc.sp mc.host.stackSp ic.env.stackSp).Rel mc ic ∧
    StateRelWith (withFacts LowerABIEndToEnd.abiK) ctx n ks { x with privateRegion := priv x }
      (.running code env k (rebaseMach ic.env.stackSp mc)) ic cs

theorem scratchRel_of_rebased {priv : Input → Ptr → Prop} {ctx n ks x code env k mc ic cs}
    (hr : StateRelWith (withFacts LowerABIEndToEnd.abiK) ctx n ks { x with privateRegion := priv x }
      (.running code env k (rebaseMach ic.env.stackSp mc)) ic cs) :
    ScratchRel priv ctx n ks x (.running code env k mc) ic cs := by
  refine ⟨code, env, k, mc, rfl, ?_, hr⟩
  obtain ⟨c, e, kont, mach, he, _, _, _, _, _, _, _, hh, _⟩ := hr
  cases he
  exact ⟨rfl, rfl, rfl, hh.symm⟩

theorem scratchRel_of_exact {priv : Input → Ptr → Prop} {ctx n ks x ms ic cs}
    (hr : StateRelWith (withFacts LowerABIEndToEnd.abiK) ctx n ks { x with privateRegion := priv x } ms ic cs) :
    ScratchRel priv ctx n ks x ms ic cs := by
  obtain ⟨code, env, k, mc, hms, hrest⟩ := hr
  have hr' : StateRelWith (withFacts LowerABIEndToEnd.abiK) ctx n ks { x with privateRegion := priv x }
      (.running code env k mc) ic cs := ⟨code, env, k, mc, rfl, hrest⟩
  obtain ⟨hc, hk, hd, hf, hb, hblk, hm, hh, hsp, hro, hv, hj⟩ := hrest
  have he : rebaseMach ic.env.stackSp mc = mc := by
    unfold rebaseMach
    rw [hh]
  subst ms
  apply scratchRel_of_rebased
  rw [he]
  exact hr'

/-- Operational readiness at displaced clock sites: both the source bump buffer `[mc.sp - 40, mc.sp)`
    and the displaced IR buffer `[r10 + off, r10 + off + 40)` are valid aligned clock buffers
    contained inside `priv x`. -/
def DisplacedClockReady (priv : Input → Ptr → Prop) (ctx : LowerCtx) (x : Input)
    (ms : MonoState) : Prop :=
  ∀ code env k mc, ms = .running code env k mc →
    ∀ n ∈ ctx.cert.nodes.toList, n.srcCode = code →
      ∀ off d,
        displacedClockOff? ctx n = some off →
        n.callDepth? = some d →
        let r10 := x.initStackSp + UInt64.ofNat (4096 * d)
        let a := mc.sp - 40
        let b := r10 + signExt16 off
        a ≠ 0 ∧ a.toNat < ACC_MEM_LO.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 40 ≤ 2 ^ 64 ∧
        b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧ b.toNat % 8 = 0 ∧ b.toNat + 40 ≤ 2 ^ 64 ∧
        (∀ p, inSpan a 40 p → priv x p) ∧
        (∀ p, inSpan b 40 p → priv x p)

/-- Geometry helper discharging the IR-side clock buffer admissibility and privacy from
    `Frame f r10` and `LowerDisplacedLayout.displaced_layout_inFrame`. -/
theorem displaced_ir_buffer_ready {f : Func} {site : Site} {r10 : Ptr} {priv : Input → Ptr → Prop}
    {x : Input} (hf : Frame f r10) (hl : Layout f site) (hbytes : site.bytes = 40)
    (hdisp : site.off.toInt + (align8 site.bytes : Int) ≤ -16)
    (halign : r10.toNat % 8 = 0) (hpos : f.stackAllocBytes < r10.toNat)
    (hpriv : ∀ p, scratch f r10 x p → priv x p) :
    let b := r10 + signExt16 site.off
    b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧ b.toNat % 8 = 0 ∧ b.toNat + 40 ≤ 2 ^ 64 ∧
    (∀ p, inSpan b 40 p → priv x p) ∧
    (∀ i j : Nat, i < 40 → j < 16 → site.off.toInt + (i : Int) ≠ (-16 : Int) + (j : Int)) := by
  have hgeo := displaced_layout_inFrame f site hl hdisp
  have hadm := clock_admissible hf hl hbytes halign hpos
  refine ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2, ?_, ?_⟩
  · intro p hp
    apply hpriv
    have h40 : UInt64.ofNat 40 = 40 := by decide
    exact buffer_private hf hl x p (by simpa only [hbytes, h40] using hp) (by omega)
  · intro i j hi hj
    exact displaced_buffer_avoids_abi16 site.off site.bytes hdisp hl.2.1 i j
      (by omega) hj

/-- Node-boundary load and SHA-256 slice separation: every raw load and `sol_sha256` read at a
    certificate-node boundary reads outside `x.privateRegion`. Internal loads executed inside a
    multi-step displaced clock region (which have no separate certificate node) are verified
    directly by `displacedClock_sim`. -/
def BoundaryLoadsOutsidePrivate (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  (∃ n ∈ ctx.cert.nodes.toList, ∃ env k mc, ms = .running n.srcCode env k mc) →
    LowerMemory.LoadsOutsidePrivate x ms ∧
      Sha256ReadsOutsidePrivate x ms ∧
      SyscallRespectsPrivate x ms

/-- Combined ABI invariant scoped to certificate-node boundaries. -/
def BoundaryABIInvariant (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  ABIScratch ctx x ms ∧ BoundaryLoadsOutsidePrivate ctx x ms

/-- Combined per-node simulation under `ScratchRel`: either a single-step transition or a
    deterministic multi-step region transition (such as a displaced clock buffer). -/
def ScratchNodeSim (priv : Input → Ptr → Prop) (ctx : LowerCtx) (n : LowerNode) : Prop :=
  ∀ ks x ms ic cs, ScratchRel priv ctx n ks x ms ic cs →
    BoundaryABIInvariant ctx { x with privateRegion := priv x } ms →
    Cursor.AllocationReady ctx x ms →
    DisplacedClockReady priv ctx x ms →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        CursorObsEqOutside priv x y z) ∧
    ((∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        ScratchRel priv ctx n' ks' x (.running code env k mc) ic' cs') ∨
     (∃ kMid mid, 0 < kMid ∧ MonoStepN ctx.source ctx.rodata kMid ms mid ∧
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        ScratchRel priv ctx n' ks' x mid ic' cs'))

/-- Single- or multi-step scratch-simulation conclusion for a single node. -/
abbrev ScratchStepResult (priv : Input → Ptr → Prop) (ctx : LowerCtx) (n : LowerNode)
    (x : Input) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor) : Prop :=
  (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
    ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
      CursorObsEqOutside priv x y z) ∧
  ((∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        ScratchRel priv ctx n' ks' x (.running code env k mc) ic' cs') ∨
   (∃ kMid mid, 0 < kMid ∧ MonoStepN ctx.source ctx.rodata kMid ms mid ∧
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        ScratchRel priv ctx n' ks' x mid ic' cs'))

/-- Core lift of `NodeSimulationWith (withFacts abiK) (ABIInvariant ctx)` without unused
    `AllocationReady` / `DisplacedClockReady` premises. -/
theorem scratch_ordinary_core {priv : Input → Ptr → Prop} {ctx n}
    (hsim : NodeSimulationWith (withFacts LowerABIEndToEnd.abiK) (ABIInvariant ctx) ctx n)
    (hn : n ∈ ctx.cert.nodes.toList)
    (hsafe : SafeCode n.srcCode) :
    ∀ ks x ms ic cs, ScratchRel priv ctx n ks x ms ic cs →
      BoundaryABIInvariant ctx { x with privateRegion := priv x } ms →
      ScratchStepResult priv ctx n x ms ic cs := by
  intro ks x ms ic cs hr habi
  obtain ⟨code, env, k, mc, hms, _, hr⟩ := hr
  have hcode : code = n.srcCode := by
    obtain ⟨c, e, kont, mach, he, hc, _⟩ := hr
    cases he
    exact hc
  subst ms
  have habiFull : ABIInvariant ctx { x with privateRegion := priv x } (.running code env k mc) :=
    ⟨habi.1, (habi.2 ⟨n, hn, env, k, mc, hcode ▸ rfl⟩).1⟩
  have habi' : ABIInvariant ctx { x with privateRegion := priv x }
      (.running code env k (rebaseMach ic.env.stackSp mc)) :=
    (cursor_abiInvariant_rebase ctx { x with privateRegion := priv x }
      ic.env.stackSp code env k mc).mp habiFull
  obtain ⟨hh, hn⟩ := hsim ks { x with privateRegion := priv x } _ ic cs hr habi'
  constructor
  · intro y hstep
    obtain ⟨ic', z, hseg, hret, ho⟩ := hh (rebaseOutput ic.env.stackSp y)
      (step_rebase _ (hcode ▸ hsafe) hstep)
    exact ⟨ic', z, hseg, hret, cursor_obs_outside_of_rebase priv x ic.env.stackSp y z ho⟩
  · left
    intro code' env' k' mc' hstep
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ :=
      hn code' env' k' (rebaseMach ic.env.stackSp mc') (step_rebase _ (hcode ▸ hsafe) hstep)
    have hsp : ic'.env.stackSp = ic.env.stackSp := by
      obtain ⟨c, e, kont, mach, he, _, _, _, _, _, _, _, hh, _⟩ := hr'
      cases he
      have hs := congrArg SvmMeta.stackSp hh
      exact hs
    refine ⟨j, hj, n', ks', ic', cs', hnode, hseg, ?_⟩
    apply scratchRel_of_rebased
    rw [hsp]
    exact hr'

/-- Lift any `NodeSimulationWith (withFacts abiK) (ABIInvariant ctx)` to `ScratchNodeSim`
    using `LowerCursorScratch.cursor_abiInvariant_rebase` and `cursor_obs_outside_of_rebase`. -/
theorem scratch_ordinary {priv : Input → Ptr → Prop} {ctx n}
    (hsim : NodeSimulationWith (withFacts LowerABIEndToEnd.abiK) (ABIInvariant ctx) ctx n)
    (hn : n ∈ ctx.cert.nodes.toList)
    (hsafe : SafeCode n.srcCode) :
    ScratchNodeSim priv ctx n :=
  fun ks x ms ic cs hr habi _ _ => scratch_ordinary_core hsim hn hsafe ks x ms ic cs hr habi

private theorem slicesVisible_of_mem_eq {R : UInt64 → Prop} {s t : SvmState} {p : UInt64} {n : Nat}
    (hm : s.mem = t.mem) (h : LowerSyscallFraming.SlicesVisible R s p n) :
    LowerSyscallFraming.SlicesVisible R t p n := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hread : ∀ a, s.readU64 a = t.readU64 a := fun a => by
      simp [SvmState.readU64, SvmState.readU32, hm]
    refine ⟨h1, h2, ?_, ih h4⟩
    simpa only [← hread p, ← hread (p + 8)] using h3

private theorem sha256_call_rebase (sp : Ptr)
    (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (mem : UInt64 → UInt8) (host : SvmMeta) {rv mem' host'}
    (h : solanaSyscallSem.call "sol_sha256" args mem host = some (rv, mem', host')) :
    solanaSyscallSem.call "sol_sha256" args mem { host with stackSp := sp } =
      some (rv, mem', { host' with stackSp := sp }) := by
  simp only [solanaSyscallSem, sysSha256] at h ⊢
  have hnull : (SvmState.ofMemMeta mem { host with stackSp := sp }).hasNullSlice args.1 args.2.1.toNat =
      (SvmState.ofMemMeta mem host).hasNullSlice args.1 args.2.1.toNat := by
    have hrec : ∀ n p, (SvmState.ofMemMeta mem { host with stackSp := sp }).hasNullSlice p n =
        (SvmState.ofMemMeta mem host).hasNullSlice p n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro p
        simp only [SvmState.hasNullSlice, ih]
        rfl
    exact hrec _ _
  rw [hnull]
  by_cases hg : (args.2.2.1 == 0 ||
      (args.2.1 != 0 && (args.1 == 0 || args.1.toNat % 8 != 0)) || args.2.1 > 20000 ||
      (SvmState.ofMemMeta mem host).hasNullSlice args.1 args.2.1.toNat) = true
  · simp [hg] at h
  · simp only [hg, Bool.false_eq_true, ite_false] at h ⊢
    cases h
    have hread : (SvmState.ofMemMeta mem { host with stackSp := sp }).readSliceVec
        args.1 args.2.1.toNat =
        (SvmState.ofMemMeta mem host).readSliceVec args.1 args.2.1.toNat := by
      have hbv : ∀ k q, LowerSyscallFraming.BytesVisible (fun _ => False) q k := by
        intro k
        induction k with
        | zero =>
          intro _
          trivial
        | succ k ih =>
          intro q
          exact ⟨fun hf => hf, ih (q + 1)⟩
      have hall : ∀ n p, LowerSyscallFraming.SlicesVisible (fun _ => False)
          (SvmState.ofMemMeta mem { host with stackSp := sp }) p n := by
        intro n
        induction n with
        | zero =>
          intro _
          trivial
        | succ n ih =>
          intro p
          exact ⟨fun _ _ hf => hf, fun _ _ hf => hf, hbv _ _, ih _⟩
      exact LowerSyscallFraming.readSlices_agree (fun _ => False)
        (SvmState.ofMemMeta mem { host with stackSp := sp })
        (SvmState.ofMemMeta mem host) args.1 args.2.1.toNat (fun _ _ => rfl) (hall _ _)
    have hmem : ∀ (s1 s2 : SvmState), s1.mem = s2.mem → ∀ out bs,
        (s1.writeBytes out bs).mem = (s2.writeBytes out bs).mem := by
      intro s1 s2 hm out bs
      induction bs generalizing s1 s2 out with
      | nil => exact hm
      | cons b bs ih =>
        exact ih _ _ (by
          funext a
          simp [SvmState.writeU8, hm]) (out + 1)
    rw [hread, LowerSyscallFraming.writeBytes_meta, LowerSyscallFraming.writeBytes_meta,
      SvmState.toMeta_ofMemMeta, SvmState.toMeta_ofMemMeta,
      hmem (SvmState.ofMemMeta mem { host with stackSp := sp }) (SvmState.ofMemMeta mem host) rfl]

private theorem sha256_step_rebase {m : MonoProgram} {ro : MonoRodata} (sp : Ptr)
    {dst : MonoVar} {args : List MonoAtom} {body : MonoCode}
    {env : MonoEnv} {k : MonoKont} {mc : MonoMach}
    {code' : MonoCode} {env' : MonoEnv} {k' : MonoKont} {mc' : MonoMach}
    (hstep : MonoStep m ro
      (.running (.letBind dst (.externCall "sol_sha256" args) body) env k mc)
      (.running code' env' k' mc')) :
    MonoStep m ro
      (.running (.letBind dst (.externCall "sol_sha256" args) body) env k (rebaseMach sp mc))
      (.running code' env' k' (rebaseMach sp mc')) := by
  cases hstep with
  | letVal he =>
    simp only [evalRhs] at he
    cases ha : evalAtoms env args with
    | none => simp [ha] at he
    | some vs =>
      simp only [ha] at he
      cases hp : sysArgs vs with
      | none => simp [hp] at he
      | some packed =>
        simp only [hp] at he
        cases hc : solanaSyscallSem.call "sol_sha256" packed mc.mem mc.host with
        | none => simp [hc] at he
        | some res =>
          rcases res with ⟨rv, mem', host'⟩
          simp only [hc, RhsOut.val.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hc' := sha256_call_rebase sp packed mc.mem mc.host hc
          exact .letVal (by simp [evalRhs, ha, hp, rebaseMach, hc'])
  | letCall he =>
    simp only [evalRhs] at he
    cases ha : evalAtoms env args with
    | none => simp [ha] at he
    | some vs =>
      simp only [ha] at he
      cases hp : sysArgs vs with
      | none => simp [hp] at he
      | some packed =>
        simp only [hp] at he
        cases hc : solanaSyscallSem.call "sol_sha256" packed mc.mem mc.host with
        | none => simp [hc] at he
        | some res => simp [hc] at he

/-- Core lift of `checkSha256ABI` without unused `AllocationReady` / `DisplacedClockReady`. -/
theorem checkSha256ABI_sim_core {priv : Input → Ptr → Prop} {ctx n}
    (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkSha256ABI ctx n = true) :
    ∀ ks x ms ic cs, ScratchRel priv ctx n ks x ms ic cs →
      BoundaryABIInvariant ctx { x with privateRegion := priv x } ms →
      ScratchStepResult priv ctx n x ms ic cs := by
  have hshape : ∃ dst args body, n.srcCode = .letBind dst (.externCall "sol_sha256" args) body := by
    obtain ⟨_, hs⟩ := Bool.and_eq_true_iff.mp h
    cases hc : n.srcCode with
    | letBind dst rhs body =>
      cases rhs with
      | externCall sym args =>
        simp only [hc, Bool.and_eq_true, beq_iff_eq] at hs
        exact ⟨dst, args, body, hs.1 ▸ rfl⟩
      | _ => simp [hc] at hs
    | _ => simp [hc] at hs
  obtain ⟨dst, args, body, hsrc⟩ := hshape
  intro ks x ms ic cs hr habi
  obtain ⟨code, env, k, mc, hms, _, hr⟩ := hr
  have hcode : code = n.srcCode := by
    obtain ⟨c, e, kont, mach, he, hc, _⟩ := hr
    cases he
    exact hc
  subst ms
  have hsha : Sha256ReadsOutsidePrivate { x with privateRegion := priv x }
      (.running code env k (rebaseMach ic.env.stackSp mc)) := by
    intro d0 a0 b0 env' k' mc' p len out heq hev
    cases heq
    have h0 := (habi.2 ⟨n, hn, env, k, mc, hcode ▸ rfl⟩).2.1 d0 a0 b0 env k mc p len out rfl hev
    exact slicesVisible_of_mem_eq
      (s := SvmState.ofMemMeta mc.mem mc.host)
      (t := SvmState.ofMemMeta (rebaseMach ic.env.stackSp mc).mem
        (rebaseMach ic.env.stackSp mc).host) rfl h0
  obtain ⟨hh, hstep⟩ :=
    checkSha256ABI_sound ctx n h ks { x with privateRegion := priv x } _ ic cs hr hsha
  constructor
  · intro y hs
    rw [hcode, hsrc] at hs
    cases hs
  · left
    intro code' env' k' mc' hs
    have hs' : MonoStep ctx.source ctx.rodata
        (.running code env k (rebaseMach ic.env.stackSp mc))
        (.running code' env' k' (rebaseMach ic.env.stackSp mc')) := by
      rw [hcode, hsrc] at hs ⊢
      exact sha256_step_rebase ic.env.stackSp hs
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ :=
      hstep code' env' k' (rebaseMach ic.env.stackSp mc') hs'
    have hsp : ic'.env.stackSp = ic.env.stackSp := by
      obtain ⟨c, e, kont, mach, he, _, _, _, _, _, _, _, hh, _⟩ := hr'
      cases he
      simpa [rebaseMach] using congrArg SvmMeta.stackSp hh
    refine ⟨j, hj, n', ks', ic', cs', hnode, hseg, ?_⟩
    apply scratchRel_of_rebased
    rw [hsp]
    exact hr'

/-- Lift `checkSha256ABI` into `ScratchNodeSim` using `BoundaryLoadsOutsidePrivate`. -/
theorem checkSha256ABI_sim {priv : Input → Ptr → Prop} {ctx n}
    (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkSha256ABI ctx n = true) :
    ScratchNodeSim priv ctx n :=
  fun ks x ms ic cs hr habi _ _ => checkSha256ABI_sim_core hn h ks x ms ic cs hr habi

/-- Core framed syscall simulation without unused `AllocationReady` / `DisplacedClockReady`. -/
theorem checkSafeSyscallABI_scratch_sim_core {priv : Input → Ptr → Prop} {ctx n}
    (hn : n ∈ ctx.cert.nodes.toList)
    (hsafe : SafeCode n.srcCode)
    (h : checkSafeSyscallABI ctx n = true) :
    ∀ ks x ms ic cs, ScratchRel priv ctx n ks x ms ic cs →
      BoundaryABIInvariant ctx { x with privateRegion := priv x } ms →
      ScratchStepResult priv ctx n x ms ic cs := by
  obtain ⟨hc, _⟩ := Bool.and_eq_true_iff.mp h
  intro ks x ms ic cs hr habi
  obtain ⟨code, env, k, mc, hms, _, hrC⟩ := hr
  have hcode : code = n.srcCode := by
    obtain ⟨c, e, kont, mach, he, hc0, _⟩ := hrC
    cases he
    exact hc0
  subst ms
  have hresp0 : SyscallRespectsPrivate { x with privateRegion := priv x } (.running code env k mc) :=
    (habi.2 ⟨n, hn, env, k, mc, hcode ▸ rfl⟩).2.2
  obtain ⟨c0, e0, kont0, mach0, he0, hc0, hk0, hd0, hf0, hb0, hl0, hm0, hh0, hsp0, hro0, hv0, hj0⟩ :=
    hrC
  have hrelPlain : StateRelWith LowerABIEndToEnd.abiK ctx n ks { x with privateRegion := priv x }
      (.running code env k (rebaseMach ic.env.stackSp mc)) ic cs :=
    ⟨c0, e0, kont0, mach0, he0, hc0, hk0.1, hd0, hf0, hb0, hl0, hm0, hh0, hsp0, hro0, hv0, hj0⟩
  have hfacts := hk0.2
  have hframed : ∀ dst sym args body env' k' mc' xs callArgs rv mem host mem2,
      MonoState.running code env k (rebaseMach ic.env.stackSp mc) =
        .running (.letBind dst (.externCall sym args) body) env' k' mc' →
      evalAtoms env' args = some xs →
      sysArgs xs = some callArgs →
      MemAgreeOutside (priv x) mc'.mem mem2 →
      solanaSyscallSem.call sym callArgs mc'.mem mc'.host = some (rv, mem, host) →
      ∃ mem', solanaSyscallSem.call sym callArgs mem2 mc'.host = some (rv, mem', host) ∧
        MemAgreeOutside (priv x) mem mem' := by
    intro dst sym args body env' k' mc' xs callArgs rv mem host mem2 hms' hev hsys hm hcall
    injection hms' with hce henv _ hmc'
    subst henv
    subst hmc'
    have hss : SafeSyscall sym := by
      have hsc : SafeCode (.letBind dst (.externCall sym args) body) := by
        rw [← hce, hcode]
        exact hsafe
      exact hsc
    have hreb := syscall_rebase sym callArgs mc.mem mc.host ic.env.stackSp hss
    dsimp only [rebaseMach] at hcall ⊢
    rw [hreb] at hcall
    cases horig : solanaSyscallSem.call sym callArgs mc.mem mc.host with
    | none => simp [horig, rebaseCall] at hcall
    | some orig =>
      rcases orig with ⟨rv0, mem0, host0⟩
      simp only [horig, rebaseCall, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl, rfl⟩ := hcall
      obtain ⟨mem', hcall2, hm'⟩ := hresp0 dst sym args body env k mc xs callArgs rv0 mem0 host0 mem2
        (hce ▸ rfl) hev hsys hm horig
      refine ⟨mem', ?_, hm'⟩
      rw [syscall_rebase sym callArgs mem2 mc.host ic.env.stackSp hss, hcall2]
      rfl
  obtain ⟨hh, hnext⟩ := OrdinaryLift.Effects.checkSyscall_sound_framed hc
    { x with privateRegion := priv x } ks _ ic cs hframed hrelPlain
  constructor
  · intro y hstep
    obtain ⟨ic', z, hseg, hret, ho⟩ := hh (rebaseOutput ic.env.stackSp y)
      (step_rebase _ (hcode ▸ hsafe) hstep)
    exact ⟨ic', z, hseg, hret, cursor_obs_outside_of_rebase priv x ic.env.stackSp y z ho⟩
  · left
    intro code' env' k' mc' hstep
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ :=
      hnext code' env' k' (rebaseMach ic.env.stackSp mc') (step_rebase _ (hcode ▸ hsafe) hstep)
    have hsp : ic'.env.stackSp = ic.env.stackSp := by
      obtain ⟨c, e, kont, mach, he, _, _, _, _, _, _, _, hh1, _⟩ := hr'
      cases he
      have hs := congrArg SvmMeta.stackSp hh1
      exact hs
    have hfacts' := StackSegs_preserves_facts (compute_checked ctx.target) hseg hfacts
    refine ⟨j, hj, n', ks', ic', cs', hnode, hseg, ?_⟩
    apply scratchRel_of_rebased
    rw [hsp]
    obtain ⟨c, e, kont, mach, he, hc0, hk, hd, hf, hb, hl, hm, hh0, hsp0, hro, hv, hj0⟩ := hr'
    exact ⟨c, e, kont, mach, he, hc0, ⟨hk, hfacts'⟩, hd, hf, hb, hl, hm, hh0, hsp0, hro, hv, hj0⟩

/-- Framed syscall simulation under `ScratchRel` for cursor-safe syscalls (`log64`, `clock`,
    `sol_try_find_program_address`, `sol_invoke_signed_c`), using `SyscallRespectsPrivate`
    from `BoundaryLoadsOutsidePrivate` and `LowerStackAlloc.Cursor.syscall_rebase`. -/
theorem checkSafeSyscallABI_scratch_sim {priv : Input → Ptr → Prop} {ctx n}
    (hn : n ∈ ctx.cert.nodes.toList)
    (hsafe : SafeCode n.srcCode)
    (h : checkSafeSyscallABI ctx n = true) :
    ScratchNodeSim priv ctx n :=
  fun ks x ms ic cs hr habi _ _ =>
    checkSafeSyscallABI_scratch_sim_core hn hsafe h ks x ms ic cs hr habi

private theorem eval_loadState_after_binds (env : MonoEnv) (shape : DisplacedClockShape)
    (vAlloc vPtr vRc vPair : MonoVal)
    (hun : loadStateUnshadowed shape shape.loadStateAtom = true)
    (hev : evalAtom env shape.loadStateAtom = some .erased) :
    let e1 := ((env.bind shape.allocRes vAlloc).bind shape.ptrVar vPtr).bind shape.rcVar vRc
    evalAtom e1 shape.loadStateAtom = some .erased ∧
      (∀ rcPair, shape.rcPair? = some rcPair →
        evalAtom (e1.bind rcPair vPair) shape.loadStateAtom = some .erased) := by
  dsimp only
  cases ha : shape.loadStateAtom with
  | erased =>
    exact ⟨rfl, fun _ _ => rfl⟩
  | lit _ =>
    simp [loadStateUnshadowed, ha] at hun
  | var v =>
    rw [ha] at hev
    simp only [loadStateUnshadowed, ha, Bool.and_eq_true, bne_iff_ne] at hun
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hun
    have he1 : evalAtom (((env.bind shape.allocRes vAlloc).bind shape.ptrVar vPtr).bind
        shape.rcVar vRc) (.var v) = some .erased := by
      simpa [evalAtom, MonoEnv.bind, h1, h2, h3] using hev
    refine ⟨he1, ?_⟩
    intro rcPair hrc
    rw [hrc] at h4
    have h4' : v ≠ rcPair := by simpa using h4
    simpa [evalAtom, MonoEnv.bind, h4'] using he1

private theorem matchDisplacedClockCode_spec {code : MonoCode} {shape : DisplacedClockShape}
    (h : matchDisplacedClockCode code = some shape) :
    (shape.rcPair? = none ∧
      code = .letBind shape.allocRes (.app `LeanSVM.rawStackAlloc [shape.sizeAtom, shape.stateAtom])
        (.letBind shape.ptrVar (.proj 0 shape.allocRes)
          (.letBind shape.rcVar (.externCall "sol_get_clock_sysvar" [.var shape.ptrVar])
            (.letBind shape.loadRes (.app `LeanSVM.rawLoadU64 [.var shape.ptrVar, shape.loadStateAtom])
              (.letBind shape.slotVar (.proj 0 shape.loadRes) shape.body))))) ∨
    (∃ rcPair, shape.rcPair? = some rcPair ∧
      code = .letBind shape.allocRes (.app `LeanSVM.rawStackAlloc [shape.sizeAtom, shape.stateAtom])
        (.letBind shape.ptrVar (.proj 0 shape.allocRes)
          (.letBind shape.rcVar (.externCall "sol_get_clock_sysvar" [.var shape.ptrVar])
            (.letBind rcPair (.ctor 0 [.var shape.rcVar, .erased])
              (.letBind shape.loadRes (.app `LeanSVM.rawLoadU64 [.var shape.ptrVar, shape.loadStateAtom])
                (.letBind shape.slotVar (.proj 0 shape.loadRes) shape.body)))))) := by
  unfold matchDisplacedClockCode at h
  split at h
  next allocRes fn sizeAtom stateAtom ptrVar allocRes' rcVar sym ptrVar1 rest =>
    split at h
    next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hcond
      split at h
      next rcPair rcVar' loadRes loadFn ptrVar2 loadStateAtom slotVar loadRes' body =>
        split at h
        next h2 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h2
          cases h
          exact Or.inr ⟨rcPair, rfl, rfl⟩
        next => contradiction
      next loadRes loadFn ptrVar2 loadStateAtom slotVar loadRes' body =>
        split at h
        next h2 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
          cases h
          exact Or.inl ⟨rfl, rfl⟩
        next => contradiction
      next => contradiction
    next => contradiction
  next => contradiction

theorem matches_regs_eq {a b : IRState} (h : a.vregs = b.vregs) (rep : VarRep) :
    ∀ v, rep.Matches a v → rep.Matches b v := by
  induction rep using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList a rs vs → VarRep.MatchesList b rs vs)
  case unitAny =>
    intro v hv
    exact hv
  case joinedStruct tag okRep errReg ih =>
    intro v hv
    by_cases hz : a.vregs tag = 0
    · simp only [VarRep.Matches, ← h, hz, ite_true] at hv ⊢
      obtain ⟨p, hp, hm⟩ := hv
      exact ⟨p, hp, ih p hm⟩
    · simpa only [VarRep.Matches, ← h, hz, ite_false] using hv
  all_goals intros
  all_goals rename_i v hv
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList]

theorem jp_regs_eq {ctx jm js a b} (h : a.vregs = b.vregs) (hj : JpEnvRel ctx jm js a) :
    JpEnvRel ctx jm js b := by
  induction hj with
  | mk hv hj ih =>
    refine .mk ?_ (fun q hq jp n hf hn => ih q hq jp n hf hn h)
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hlive, hm⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, hlive, ?_⟩
    intro p hpm hnot
    obtain ⟨v, he, hv⟩ := hm p hpm hnot
    exact ⟨v, he, matches_regs_eq h p.2 v hv⟩

private theorem hostResult_vregs_write (st : IRState) (d : Option VReg) (rv : UInt64)
    (mem : UInt64 → UInt8) (rep : VarRep) (v : MonoVal)
    (ha : match d with | none => True | some r => avoids r rep = true)
    (hm : rep.Matches st v) :
    rep.Matches (hostResult st d rv mem) v := by
  cases d with
  | none =>
    exact matches_regs_eq (a := st) (b := st.setMem mem) rfl rep v hm
  | some r =>
    have hm1 := matches_regs_eq (a := st) (b := st.setMem mem) rfl rep v hm
    exact matches_write _ _ _ _ _ ha hm1

private theorem hostResult_jp (ctx : LowerCtx) (d : Option VReg) (rv : UInt64)
    (mem : UInt64 → UInt8) {jm js st}
    (hp : match d with | none => True | some r => jpProtected ctx r jm)
    (hj : JpEnvRel ctx jm js st) :
    JpEnvRel ctx jm js (hostResult st d rv mem) := by
  cases d with
  | none =>
    exact jp_regs_eq (a := st) (b := st.setMem mem) rfl hj
  | some r =>
    exact jp_write hp (jp_regs_eq (a := st) (b := st.setMem mem) rfl hj) rv

private theorem hostResult_vreg_ne (st : IRState) (d : Option VReg) (rv : UInt64)
    (mem : UInt64 → UInt8) (r : VReg) (hne : d ≠ some r) :
    (hostResult st d rv mem).vregs r = st.vregs r := by
  cases d with
  | none => rfl
  | some dr =>
    have hne' : r ≠ dr := fun he => hne (by rw [he])
    simp [hostResult, IRState.setVReg, IRState.setMem, hne']

theorem displacedClockSite?_spec {ctx n shape f rPtr off dRc rSlot}
    (h : displacedClockSite? ctx n = some (shape, f, rPtr, off, dRc, rSlot)) :
    matchDisplacedClockCode n.srcCode = some shape ∧
    n.irLoc.func? ctx.target = some f ∧
    ∃ b' rest2, findBlock? f.blocks.toList n.irLoc.blockId = some b' ∧
      b'.stmts.toList.drop n.irLoc.stmtIdx =
        .stackAddr rPtr off :: .syscall dRc "sol_get_clock_sysvar" #[rPtr] ::
          .load .b8 rSlot rPtr 0 :: rest2 := by
  unfold displacedClockSite? at h
  simp only [Bind.bind, Option.bind] at h
  cases hmatch : matchDisplacedClockCode n.srcCode with
  | none => simp [hmatch] at h
  | some shape' =>
    simp only [hmatch] at h
    cases hfunc : n.irLoc.func? ctx.target with
    | none => simp [hfunc] at h
    | some f' =>
      simp only [hfunc] at h
      cases hblk : findBlock? f'.blocks.toList n.irLoc.blockId with
      | none => simp [hblk] at h
      | some b' =>
        simp only [hblk] at h
        split at h
        · next rPtr' off' dRc' sym' args' rSlot' rPtr2' rest2 hdrop =>
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
            cases h
            exact ⟨rfl, rfl, b', rest2, hblk, hdrop⟩
          · contradiction
        · contradiction

/-- Multi-step soundness of a displaced 40-byte clock-slot region under `ScratchRel` with an
    externally validated `RegFactsCert`. -/
theorem displacedClock_sim_cert {priv : Input → Ptr → Prop} {ctx n}
    (rf : RegFactsCert) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkDisplacedClockCert rf ctx n = true) :
    ∀ ks x ms ic cs, ScratchRel priv ctx n ks x ms ic cs →
      StackFactsOk ctx.target rf (ic :: cs) →
      DisplacedClockReady priv ctx x ms →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          CursorObsEqOutside priv x y z) ∧
      ((∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
          ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
            StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
            ScratchRel priv ctx n' ks' x (.running code env k mc) ic' cs') ∨
       (∃ kMid mid', 0 < kMid ∧ MonoStepN ctx.source ctx.rodata kMid ms mid' ∧
          ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
            StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
            ScratchRel priv ctx n' ks' x mid' ic' cs')) := by
  unfold checkDisplacedClockCert at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hrule, hdepth⟩, hbody⟩ := h
  cases hsucc : n.succs with
  | nil => simp [hsucc] at hbody
  | cons j js =>
    cases js with
    | cons _ _ => simp [hsucc] at hbody
    | nil =>
      cases hsite : displacedClockSite? ctx n with
      | none => simp [hsucc, hsite] at hbody
      | some tuple =>
        rcases tuple with ⟨shape, f, rPtr, off, dRc, rSlot⟩
        simp only [hsucc, hsite] at hbody
        cases hnode : ctx.cert.nodes[j]? with
        | none => simp [hnode] at hbody
        | some s =>
          simp only [hnode, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
            List.all_eq_true] at hbody
          obtain ⟨hleft, hsVars⟩ := hbody
          obtain ⟨hleft, havLoad⟩ := hleft
          obtain ⟨hleft, havRcPair⟩ := hleft
          obtain ⟨hleft, havRc⟩ := hleft
          obtain ⟨hleft, havPtr⟩ := hleft
          obtain ⟨hleft, havAlloc⟩ := hleft
          obtain ⟨hleft, hjpRc⟩ := hleft
          obtain ⟨hleft, hjpSlot⟩ := hleft
          obtain ⟨hleft, hjpPtr⟩ := hleft
          obtain ⟨hleft, houtGuard⟩ := hleft
          obtain ⟨hleft, hpend2⟩ := hleft
          obtain ⟨hleft, hpend1⟩ := hleft
          obtain ⟨hleft, hpend0⟩ := hleft
          obtain ⟨hleft, hsJpSub⟩ := hleft
          obtain ⟨hleft, hsFlow⟩ := hleft
          obtain ⟨hleft, hsLoc⟩ := hleft
          obtain ⟨hleft, hsBody⟩ := hleft
          obtain ⟨hleft, hnoLoadDecl⟩ := hleft
          obtain ⟨hleft, hnoAllocDecl⟩ := hleft
          obtain ⟨hleft, hldNePtr⟩ := hleft
          obtain ⟨hleft, hrcPairNePtr⟩ := hleft
          obtain ⟨hleft, hrcNePtr⟩ := hleft
          obtain ⟨hleft, hdRcNePtr⟩ := hleft
          obtain ⟨hleft, hunshadow⟩ := hleft
          obtain ⟨hleft, herasedLd⟩ := hleft
          obtain ⟨hleft, herasedSt⟩ := hleft
          obtain ⟨hleft, hsize40⟩ := hleft
          obtain ⟨hallocProg, hdispOff⟩ := hleft
          obtain ⟨hmatch, hfunc, b', rest2, hblkFind, hdrop⟩ := displacedClockSite?_spec hsite
          intro ks x ms ic cs hr hrf hclockReady
          obtain ⟨code, env, k, mc, hms, hcursor, hsr⟩ := hr
          obtain ⟨c, e, kont, mach, he, hc, hk, hd, hf, hb,
            ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hsr
          cases he
          subst ms
          have hff : f = ic.func := Option.some.inj (hfunc.symm.trans hf)
          subst f
          rw [← hb] at hblkFind
          have hbb : b' = blk := Option.some.inj (hblkFind.symm.trans hblk)
          subst b'
          obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hdepth
          have hhere : FactsHold
              (atLoc ctx.target rf n.irLoc) ic.st :=
            cursor_atLoc (hrf ic List.mem_cons_self) hf hb hblk hstmts
          have hargsAlloc : evalAtoms env [shape.sizeAtom, shape.stateAtom] =
              some [.scalar 40, .erased] :=
            allocArgs_evalAtoms hsize40 herasedSt hhere hv
          have hldErased : evalAtom env shape.loadStateAtom = some .erased :=
            allocErased_sound herasedLd hv
          have hoffDisp : displacedClockOff? ctx n = some off := by
            simp [displacedClockOff?, hsucc, hnode, hsite, hsBody, hsLoc, hdispOff]
          have hcr := hclockReady code env k mc rfl n hn hc.symm
            off d hoffDisp hd'
          dsimp only at hcr
          obtain ⟨ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, hPa, hPb⟩ := hcr
          have hr10 : ic.st.stackPtr =
              x.initStackSp + UInt64.ofNat (4096 * d) := by
            rw [hsp, hd d hd']
          let a : Ptr := mc.sp - 40
          let b : Ptr := ic.st.stackPtr + signExt16 off
          have hbEq : b = (x.initStackSp + UInt64.ofNat (4096 * d)) +
              signExt16 off := by
            dsimp only [b]
            rw [hr10]
          let s1 : SvmState := SvmState.ofMemMeta mc.mem
            { mc.host with stackSp := a }
          let s2 : SvmState := SvmState.ofMemMeta ic.st.mem ic.env
          have hslotEq : s1.slot = s2.slot := by
            have hsEq := congrArg SvmMeta.slot hh
            exact hsEq.symm
          have hmemEq : ∀ p, ¬ priv x p → s1.mem p = s2.mem p :=
            fun p hp => hm p hp
          have hbAdm : b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧
              b.toNat % 8 = 0 ∧ b.toNat + 40 ≤ 2 ^ 64 := by
            rw [hbEq]
            exact ⟨hb1, hb2, hb3, hb4⟩
          have hbPriv : ∀ p, inSpan b 40 p → priv x p := by
            rw [hbEq]
            exact hPb
          obtain ⟨t1, t2, hclk1, hclk2, hld1, hld2, hmemOut, hmeta1, hmeta2⟩ :=
            clock_region_mem_and_slot (priv x) a b s1 s2 hslotEq hmemEq
              ⟨ha1, ha2, ha3, ha4⟩ hbAdm hPa hbPriv
          have hcall1 : solanaSyscallSem.call "sol_get_clock_sysvar"
              (a, 0, 0, 0, 0) mc.mem { mc.host with stackSp := a } =
              some (0, t1.mem, t1.toMeta) := by
            change (match sysGetClock a s1 with
              | .ok rc t => some (rc, t.mem, t.toMeta)
              | .err _ _ => none) = _
            rw [hclk1]
          have hcall2 : solanaSyscallSem.call "sol_get_clock_sysvar"
              (b, 0, 0, 0, 0) ic.st.mem ic.env =
              some (0, t2.mem, t2.toMeta) := by
            change (match sysGetClock b s2 with
              | .ok rc t => some (rc, t.mem, t.toMeta)
              | .err _ _ => none) = _
            rw [hclk2]
          have hread1 : loadBytes t1.mem a .b8 = s1.slot := by
            have h1 : t1.readU64 a = s1.slot := by
              change SvmStep.ok (t1.readU64 a) t1 = _ at hld1
              exact (SvmStep.ok.inj hld1).1
            rw [← svmState_readU64_eq_loadBytes, h1]
          have hread2 : loadBytes t2.mem b .b8 = s1.slot := by
            have h2 : t2.readU64 b = s1.slot := by
              change SvmStep.ok (t2.readU64 b) t2 = _ at hld2
              exact (SvmStep.ok.inj hld2).1
            rw [← svmState_readU64_eq_loadBytes, h2]
          have ht2Meta : t2.toMeta = ic.env := by
            rw [hmeta2]
            exact SvmState.toMeta_ofMemMeta ic.st.mem ic.env
          have ht1Meta : t1.toMeta = { mc.host with stackSp := a } := by
            rw [hmeta1]
            exact SvmState.toMeta_ofMemMeta mc.mem { mc.host with stackSp := a }
          have hst0 : ic.stmts = .stackAddr rPtr off ::
              .syscall dRc "sol_get_clock_sysvar" #[rPtr] ::
              .load .b8 rSlot rPtr 0 :: rest2 := hstmts.trans hdrop
          let ic1 : IRCursor := { ic with
            stmts := .syscall dRc "sol_get_clock_sysvar" #[rPtr] ::
              .load .b8 rSlot rPtr 0 :: rest2
            st := ic.st.setVReg rPtr b }
          let ic2 : IRCursor := { ic1 with
            stmts := .load .b8 rSlot rPtr 0 :: rest2
            st := hostResult ic1.st dRc 0 t2.mem
            env := t2.toMeta }
          let ic3 : IRCursor := { ic2 with
            stmts := rest2
            st := ic2.st.setVReg rSlot s1.slot }
          have hstep1 : IRStep ctx.target ic ic1 :=
            .plain hst0 rfl rfl
          have hstep2 : IRStep ctx.target ic1 ic2 := by
            refine .syscall rfl ?_
            have hargsIr : evalCallArgs ic1.st #[rPtr] = (b, 0, 0, 0, 0) := by
              simp [evalCallArgs, ic1, IRState.setVReg]
            rw [hargsIr]
            exact hcall2
          have hstep3 : IRStep ctx.target ic2 ic3 := by
            refine .plain rfl rfl ?_
            have hrPtr2 : ic2.st.vregs rPtr = b := by
              have h1 := hostResult_vreg_ne ic1.st dRc 0 t2.mem rPtr hdRcNePtr
              simpa [ic2, ic1, IRState.setVReg] using h1
            have hmem2 : ic2.st.mem = t2.mem := by
              cases dRc
              all_goals rfl
            simp [evalIRStmt, hrPtr2, hmem2,
              show signExt16 0 = 0 from rfl, hread2]
          have hseg : IRSegs ctx.target ic ic3 :=
            .step hstep1 (.step hstep2 (.single hstep3))
          have hdrop1 : blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) =
              .syscall dRc "sol_get_clock_sysvar" #[rPtr] ::
                .load .b8 rSlot rPtr 0 :: rest2 := by
            rw [List.drop_add_one_eq_tail_drop, hdrop]
            rfl
          have hdrop2 : blk.stmts.toList.drop (n.irLoc.stmtIdx + 2) =
              .load .b8 rSlot rPtr 0 :: rest2 := by
            rw [List.drop_add_one_eq_tail_drop, hdrop1]
            rfl
          have hdrop3 : blk.stmts.toList.drop (n.irLoc.stmtIdx + 3) =
              rest2 := by
            rw [List.drop_add_one_eq_tail_drop, hdrop2]
            rfl
          have hgf1 : GuardedFuture ctx n.kont.site ic ic1 :=
            GuardedFuture.single_checked hpend0 ⟨hf, hb, blk, hblk, hstmts⟩ hstep1
          have hgf2 : GuardedFuture ctx n.kont.site ic1 ic2 :=
            GuardedFuture.single_checked hpend1
              ⟨by simpa [IRLoc.func?] using hf, hb, blk, hblk, hdrop1.symm⟩ hstep2
          have hgf3 : GuardedFuture ctx n.kont.site ic2 ic3 :=
            GuardedFuture.single_checked hpend2
              ⟨by simpa [IRLoc.func?] using hf, hb, blk, hblk, hdrop2.symm⟩ hstep3
          have hgf : GuardedFuture ctx n.kont.site ic ic3 :=
            hgf1.trans (hgf2.trans hgf3)
          have hstable : stable (modeOf ctx n.irLoc.helperLabel?)
              ic.st ic3.st := by
            intro sg hsg
            rw [hsg] at houtGuard
            simp only [Bool.and_eq_true, bne_iff_ne] at houtGuard
            obtain ⟨⟨hnePtr, hneSlot⟩, hneRc⟩ := houtGuard
            have h3 : ic3.st.vregs sg.out = ic2.st.vregs sg.out := by
              simp [ic3, IRState.setVReg, hneSlot]
            have h2 : ic2.st.vregs sg.out = ic1.st.vregs sg.out := by
              cases dRc with
              | none => rfl
              | some dr =>
                have hneDr : sg.out ≠ dr := by simpa using hneRc
                simp [ic2, hostResult, IRState.setVReg, IRState.setMem, hneDr]
            have h1 : ic1.st.vregs sg.out = ic.st.vregs sg.out := by
              simp [ic1, IRState.setVReg, hnePtr]
            rw [h3, h2, h1]
          have hframes : LowerABIEndToEnd.abiK ctx s { x with privateRegion := priv x }
              ic3 k ks cs := by
            have hlbl : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by
              simp [hsLoc]
            change ABIFramesScoped ctx { x with privateRegion := priv x }
              (modeOf ctx s.irLoc.helperLabel?) ic3 s.irLoc.helperLabel?
              s.kont k ks cs
            rw [hlbl, hsFlow.1]
            exact ABIFramesScoped.transport hk.1 hgf hstable
          have hfacts :=
            StackSegs_preserves_facts (compute_checked ctx.target)
              (StackSegs.of_segs hseg cs) hk.2
          have hjp3 : JpEnvRel ctx s.jpMap env.jps ic3.st := by
            have hjp0 := jp_subset hsJpSub hj
            have hjp1 : JpEnvRel ctx s.jpMap env.jps ic1.st :=
              jp_write hjpPtr hjp0 b
            have hjp2 : JpEnvRel ctx s.jpMap env.jps ic2.st := by
              apply hostResult_jp ctx dRc 0 t2.mem _ hjp1
              cases dRc with
              | none => trivial
              | some dr => simpa using hjpRc
            exact jp_write hjpSlot hjp2 s1.slot
          have hhost3 : ic3.env = (rebaseMach ic3.env.stackSp
              ⟨t1.mem, t1.toMeta, a⟩).host := by
            have h3e : ic3.env = ic.env := ht2Meta
            rw [h3e]
            dsimp only [rebaseMach]
            rw [ht1Meta]
            exact hh
          have hsp3 : ic3.st.stackPtr = ic.st.stackPtr := by
            have h2sp : ic2.st.stackPtr = ic1.st.stackPtr := by
              cases dRc
              all_goals rfl
            simp [ic3, ic1, h2sp, IRState.setVReg]
          have hro3 : ic3.st.rodataBytes = ctx.target.rodata := by
            have h2ro : ic2.st.rodataBytes = ic1.st.rodataBytes := by
              cases dRc
              all_goals rfl
            simpa [ic3, ic1, h2ro, IRState.setVReg] using hro
          have hmem3 : MemAgreeOutside (priv x) t1.mem ic3.st.mem := by
            have h2m : ic2.st.mem = t2.mem := by
              cases dRc
              all_goals rfl
            intro addr hna
            simpa [ic3, IRState.setVReg, h2m] using hmemOut addr hna
          have halign40 : sourceAlign8 40 = 40 := by decide
          have hallocStep : evalRhs ctx.source ctx.rodata env mc
              (.app `LeanSVM.rawStackAlloc [shape.sizeAtom, shape.stateAtom]) =
              .val (okVal (.scalar a))
                { mc with sp := a, host := { mc.host with stackSp := a } } := by
            simp only [evalRhs, hargsAlloc, hnoAllocDecl]
            change evalMemPrim ctx.rodata `LeanSVM.rawStackAlloc
              [.scalar 40, .erased] mc = _
            rw [source_allocation, halign40]
          have hloadStateEval := eval_loadState_after_binds env shape
            (okVal (.scalar a)) (.scalar a) (.scalar 0) (okVal (.scalar 0))
            hunshadow hldErased
          have hvarsPreserved : ∀ p ∈ s.varMap, p.1 ≠ shape.slotVar →
              ∃ v, env.vars p.1 = some v ∧ p.2.Matches ic3.st v := by
            intro p hp hneSlot
            have hvp := hsVars p hp
            simp only [hneSlot, ite_false, Bool.and_eq_true] at hvp
            obtain ⟨⟨⟨hmemN, havP⟩, havS⟩, havR⟩ := hvp
            obtain ⟨v, hve, hvm⟩ := hv p (of_decide_eq_true hmemN)
            refine ⟨v, hve, ?_⟩
            have hm1 : p.2.Matches ic1.st v :=
              matches_write _ _ _ _ _ havP hvm
            have hm2 : p.2.Matches ic2.st v := by
              apply hostResult_vregs_write ic1.st dRc 0 t2.mem p.2 v _ hm1
              cases dRc with
              | none => trivial
              | some dr => simpa using havR
            exact matches_write _ _ _ _ _ havS hm2
          have hslotRep : ∀ p ∈ s.varMap, p.1 = shape.slotVar →
              p.2 = .reg rSlot := by
            intro p hp heqSlot
            have hvp := hsVars p hp
            simpa [heqSlot] using hvp
          rcases matchDisplacedClockCode_spec hmatch with
            ⟨hrcNone, hcode5⟩ | ⟨rcPair, hrcSome, hcode6⟩
          · have hcodeEq : code = _ := hc.trans hcode5
            constructor
            · intro y hsHalt
              rw [hcodeEq] at hsHalt
              cases hsHalt
            · right
              let env1 := env.bind shape.allocRes (okVal (.scalar a))
              let env2 := env1.bind shape.ptrVar (.scalar a)
              let env3 := env2.bind shape.rcVar (.scalar 0)
              let env4 := env3.bind shape.loadRes (okVal (.scalar s1.slot))
              let env5 := env4.bind shape.slotVar (.scalar s1.slot)
              let mc1 : MonoMach :=
                { mc with sp := a, host := { mc.host with stackSp := a } }
              let mc2 : MonoMach := ⟨t1.mem, t1.toMeta, a⟩
              refine ⟨5, .running shape.body env5 k mc2, by decide, ?_,
                j, by simp, s, ks, ic3, cs, hnode,
                StackSegs.of_segs hseg cs, ?_⟩
              · rw [hcodeEq]
                refine .succ (.letVal hallocStep) ?_
                refine .succ (.letVal (x := .scalar a) (mc' := mc1)
                  (by simp [evalRhs, MonoEnv.bind, okVal, mc1])) ?_
                refine .succ (.letVal (x := .scalar 0) (mc' := mc2) ?_) ?_
                · simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind,
                    ↓reduceIte, sysArgs]
                  change (match solanaSyscallSem.call "sol_get_clock_sysvar"
                      (a, 0, 0, 0, 0) mc1.mem mc1.host with
                    | some (r, mem, host) =>
                        RhsOut.val (.scalar r) ⟨mem, host, mc1.sp⟩
                    | none => RhsOut.trap) = _
                  rw [hcall1]
                refine .succ (.letVal (x := okVal (.scalar s1.slot)) (mc' := mc2) ?_) ?_
                · have hptr3 : evalAtom env3 (.var shape.ptrVar) =
                      some (.scalar a) := by
                    simp [evalAtom, env3, env2, MonoEnv.bind, hrcNePtr.symm]
                  have hldSt : evalAtom env3 shape.loadStateAtom = some .erased :=
                    hloadStateEval.1
                  have hldA : evalAtoms env3
                      [.var shape.ptrVar, shape.loadStateAtom] =
                      some [.scalar a, .erased] := by
                    simp only [evalAtoms]
                    rw [hptr3, hldSt]
                    rfl
                  change evalRhs ctx.source ctx.rodata env3 mc2
                    (.app `LeanSVM.rawLoadU64 [.var shape.ptrVar, shape.loadStateAtom]) = _
                  simp only [evalRhs, hldA, hnoLoadDecl]
                  change RhsOut.val (okVal (.scalar (loadBytes t1.mem a .b8))) mc2 = _
                  rw [hread1]
                refine .succ (.letVal (x := .scalar s1.slot) (mc' := mc2)
                  (by simp [evalRhs, MonoEnv.bind, okVal]))
                  (.zero _)
              · apply scratchRel_of_rebased
                refine ⟨shape.body, env5, k, _, rfl, hsBody.symm,
                  ⟨hframes, hfacts⟩, hsFlow.depth hd,
                  by simpa [hsLoc, IRLoc.func?, ic3, ic2, ic1] using hf,
                  by simpa [hsLoc, ic3, ic2, ic1] using hb,
                  ⟨blk, hblk, by simpa [hsLoc, ic3] using hdrop3.symm⟩,
                  hmem3, hhost3, hsp3.trans hsp, hro3, ?_, hjp3⟩
                intro p hp
                by_cases hps : p.1 = shape.slotVar
                · refine ⟨.scalar s1.slot, by simp [env5, MonoEnv.bind, hps], ?_⟩
                  rw [hslotRep p hp hps]
                  simp [VarRep.Matches, ic3, IRState.setVReg]
                · have hne1 : p.1 ≠ shape.allocRes :=
                    (varMapAvoids_iff _ _).mp havAlloc p hp
                  have hne2 : p.1 ≠ shape.ptrVar :=
                    (varMapAvoids_iff _ _).mp havPtr p hp
                  have hne3 : p.1 ≠ shape.rcVar :=
                    (varMapAvoids_iff _ _).mp havRc p hp
                  have hne4 : p.1 ≠ shape.loadRes :=
                    (varMapAvoids_iff _ _).mp havLoad p hp
                  obtain ⟨v, hve, hvm⟩ := hvarsPreserved p hp hps
                  refine ⟨v, ?_, hvm⟩
                  simp [env5, env4, env3, env2, env1, MonoEnv.bind,
                    hps, hne4, hne3, hne2, hne1, hve]
          · have hcodeEq : code = _ := hc.trans hcode6
            constructor
            · intro y hsHalt
              rw [hcodeEq] at hsHalt
              cases hsHalt
            · right
              let env1 := env.bind shape.allocRes (okVal (.scalar a))
              let env2 := env1.bind shape.ptrVar (.scalar a)
              let env3 := env2.bind shape.rcVar (.scalar 0)
              let env3b := env3.bind rcPair (okVal (.scalar 0))
              let env4 := env3b.bind shape.loadRes (okVal (.scalar s1.slot))
              let env5 := env4.bind shape.slotVar (.scalar s1.slot)
              let mc1 : MonoMach :=
                { mc with sp := a, host := { mc.host with stackSp := a } }
              let mc2 : MonoMach := ⟨t1.mem, t1.toMeta, a⟩
              have hrcPairNePtr' : shape.ptrVar ≠ rcPair := by
                intro he
                apply hrcPairNePtr
                rw [hrcSome, he]
              refine ⟨6, .running shape.body env5 k mc2, by decide, ?_,
                j, by simp, s, ks, ic3, cs, hnode,
                StackSegs.of_segs hseg cs, ?_⟩
              · rw [hcodeEq]
                refine .succ (.letVal hallocStep) ?_
                refine .succ (.letVal (x := .scalar a) (mc' := mc1)
                  (by simp [evalRhs, MonoEnv.bind, okVal, mc1])) ?_
                refine .succ (.letVal (x := .scalar 0) (mc' := mc2) ?_) ?_
                · simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind,
                    ↓reduceIte, sysArgs]
                  change (match solanaSyscallSem.call "sol_get_clock_sysvar"
                      (a, 0, 0, 0, 0) mc1.mem mc1.host with
                    | some (r, mem, host) =>
                        RhsOut.val (.scalar r) ⟨mem, host, mc1.sp⟩
                    | none => RhsOut.trap) = _
                  rw [hcall1]
                refine .succ (.letVal (x := okVal (.scalar 0)) (mc' := mc2) (by
                  simp [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, okVal])) ?_
                refine .succ (.letVal (x := okVal (.scalar s1.slot)) (mc' := mc2) ?_) ?_
                · have hptr3b : evalAtom env3b (.var shape.ptrVar) =
                      some (.scalar a) := by
                    simp [evalAtom, env3b, env3, env2, MonoEnv.bind,
                      hrcPairNePtr', hrcNePtr.symm]
                  have hldSt : evalAtom env3b shape.loadStateAtom = some .erased :=
                    hloadStateEval.2 rcPair hrcSome
                  have hldA : evalAtoms env3b
                      [.var shape.ptrVar, shape.loadStateAtom] =
                      some [.scalar a, .erased] := by
                    simp only [evalAtoms]
                    rw [hptr3b, hldSt]
                    rfl
                  change evalRhs ctx.source ctx.rodata env3b mc2
                    (.app `LeanSVM.rawLoadU64 [.var shape.ptrVar, shape.loadStateAtom]) = _
                  simp only [evalRhs, hldA, hnoLoadDecl]
                  change RhsOut.val (okVal (.scalar (loadBytes t1.mem a .b8))) mc2 = _
                  rw [hread1]
                refine .succ (.letVal (x := .scalar s1.slot) (mc' := mc2)
                  (by simp [evalRhs, MonoEnv.bind, okVal]))
                  (.zero _)
              · apply scratchRel_of_rebased
                refine ⟨shape.body, env5, k, _, rfl, hsBody.symm,
                  ⟨hframes, hfacts⟩, hsFlow.depth hd,
                  by simpa [hsLoc, IRLoc.func?, ic3, ic2, ic1] using hf,
                  by simpa [hsLoc, ic3, ic2, ic1] using hb,
                  ⟨blk, hblk, by simpa [hsLoc, ic3] using hdrop3.symm⟩,
                  hmem3, hhost3, hsp3.trans hsp, hro3, ?_, hjp3⟩
                intro p hp
                by_cases hps : p.1 = shape.slotVar
                · refine ⟨.scalar s1.slot, by simp [env5, MonoEnv.bind, hps], ?_⟩
                  rw [hslotRep p hp hps]
                  simp [VarRep.Matches, ic3, IRState.setVReg]
                · have hne1 : p.1 ≠ shape.allocRes :=
                    (varMapAvoids_iff _ _).mp havAlloc p hp
                  have hne2 : p.1 ≠ shape.ptrVar :=
                    (varMapAvoids_iff _ _).mp havPtr p hp
                  have hne3 : p.1 ≠ shape.rcVar :=
                    (varMapAvoids_iff _ _).mp havRc p hp
                  have hne3b : p.1 ≠ rcPair := by
                    rw [hrcSome] at havRcPair
                    exact (varMapAvoids_iff _ _).mp havRcPair p hp
                  have hne4 : p.1 ≠ shape.loadRes :=
                    (varMapAvoids_iff _ _).mp havLoad p hp
                  obtain ⟨v, hve, hvm⟩ := hvarsPreserved p hp hps
                  refine ⟨v, ?_, hvm⟩
                  simp [env5, env4, env3b, env3, env2, env1, MonoEnv.bind,
                    hps, hne4, hne3b, hne3, hne2, hne1, hve]

/-- Multi-step soundness of a displaced 40-byte clock-slot region under `ScratchRel`,
    using `LowerClockRegionSim.clock_region_mem_and_slot` and `LowerClockNoEscape.varMapAvoids`. -/
theorem displacedClock_sim {priv : Input → Ptr → Prop} {ctx n}
    (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkDisplacedClock ctx n = true) :
    ScratchNodeSim priv ctx n := by
  intro ks x ms ic cs hr _ _ hclockReady
  have ⟨_, _, _, _, _, _, hsr⟩ := hr
  exact displacedClock_sim_cert (computeRegFacts ctx.target) hn h
    ks x ms ic cs hr (withFacts_rel.mp hsr).2 hclockReady

/-- Whole-program trace composition supporting both single-step ABI/cursor nodes and
    multi-step displaced clock-region nodes via strong induction on source step count. -/
theorem scratch_star (priv : Input → Ptr → Prop) (ctx : LowerCtx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, ScratchNodeSim priv ctx n) :
    ∀ k ms y n ks x ic cs,
      MonoStepN ctx.source ctx.rodata k ms (.halted y) →
      n ∈ ctx.cert.nodes.toList →
      ScratchRel priv ctx n ks x ms ic cs →
      StackGood ctx.target (ic :: cs) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s →
        BoundaryABIInvariant ctx { x with privateRegion := priv x } s) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s → Cursor.AllocationReady ctx x s) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s → DisplacedClockReady priv ctx x s) →
      ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧
        ic'.Ret z.retCode z.finalMem z.finalHost ∧ CursorObsEqOutside priv x y z := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ms y n ks x ic cs hsteps hn hr hg habi hready hclock
    obtain ⟨hh, hnext⟩ := hsim n hn ks x ms ic cs hr
      (habi ms (.refl _)) (hready ms (.refl _)) (hclock ms (.refl _))
    cases hsteps with
    | zero =>
      obtain ⟨code, env, k', mc, hms, _⟩ := hr
      cases hms
    | @succ k' _ mid _ hs hrest =>
      rcases hnext with h1step | ⟨kMid, mid', hpos, hmulti, j, _, n', ks', ic', cs', hn', hseg, hr'⟩
      · cases mid with
        | halted o =>
          have ho : o = y := by
            cases hrest with
            | zero => rfl
            | succ h _ => cases h
          subst o
          have hcs : cs = [] := by
            obtain ⟨code, env, kont, mc, hms, _, hsr⟩ := hr
            obtain ⟨c, e, kt, mach, he, _, hk, _⟩ := hsr
            cases he
            subst ms
            cases hs
            exact (withFacts_empty LowerABIEndToEnd.abi_empty hk).2
          subst cs
          exact hh y hs
        | trapped =>
          cases hrest with
          | succ h _ => cases h
        | running code env kont mc =>
          obtain ⟨j, _, n', ks', ic', cs', hn', hseg, hr'⟩ := h1step code env kont mc hs
          have hmem : n' ∈ ctx.cert.nodes.toList :=
            Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn')
          obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
          obtain ⟨last, z, hrun, hret, ho⟩ := ih k' (Nat.lt_succ_self k')
            (.running code env kont mc) y n' ks' x ic' cs' hrest hmem hr' hg'
            (fun s h => habi s (.step hs h))
            (fun s h => hready s (.step hs h))
            (fun s h => hclock s (.step hs h))
          exact ⟨last, z, (hbot ic cs ic' cs' rfl rfl).trans hrun, hret, ho⟩
      · obtain ⟨hle, hrem⟩ := monoStepN_prefix_halted hmulti (.succ hs hrest)
        have hlt : k' + 1 - kMid < k' + 1 := Nat.sub_lt (Nat.succ_pos k') hpos
        have hmem : n' ∈ ctx.cert.nodes.toList :=
          Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn')
        obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
        have hstarMid : MonoStepStar ctx.source ctx.rodata ms mid' := monoStepN_to_star hmulti
        obtain ⟨last, z, hrun, hret, ho⟩ := ih (k' + 1 - kMid) hlt
          mid' y n' ks' x ic' cs' hrem hmem hr' hg'
          (fun s h => habi s (monoStepStar_trans hstarMid h))
          (fun s h => hready s (monoStepStar_trans hstarMid h))
          (fun s h => hclock s (monoStepStar_trans hstarMid h))
        exact ⟨last, z, (hbot ic cs ic' cs' rfl rfl).trans hrun, hret, ho⟩

theorem scratch_compose (priv : Input → Ptr → Prop) (ctx : LowerCtx)
    (he : EntryRelWith (withFacts LowerABIEndToEnd.abiK) ctx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, ScratchNodeSim priv ctx n)
    (x : Input)
    (habi : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryABIInvariant ctx { x with privateRegion := priv x } s)
    (hready : Cursor.ReachableFrontierAt ctx x)
    (hclock : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      DisplacedClockReady priv ctx x s) :
    LowerRefinesCursorAt priv ctx.source ctx.rodata ctx.target x := by
  intro y hy
  unfold MonoHalts at hy
  unfold Cursor.ReachableFrontierAt at hready
  generalize hinit : MonoState.init ctx.source x = s at hy habi hready hclock
  cases s with
  | halted o =>
    unfold MonoState.init at hinit
    split at hinit
    · split at hinit
      all_goals cases hinit
    · cases hinit
  | trapped =>
    cases hy with
    | step h _ => cases h
  | running code env k mc =>
    obtain ⟨blk, hb, n, hn, hr⟩ := he { x with privateRegion := priv x } code env k mc hinit
    have hm : n ∈ ctx.cert.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn)
    obtain ⟨steps, hsteps⟩ := monoStepN_of_star hy
    obtain ⟨last, z, hrun, hret, ho⟩ := scratch_star priv ctx hsim steps
      (.running code env k mc) y n [] x _ [] hsteps hm
      (scratchRel_of_exact hr) True.intro habi hready hclock
    exact ⟨z, irRun_to_halts ⟨blk, hb, last, hrun, hret⟩, ho⟩

end LeanSVM.Compiler.LowerCursorDisplaced

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerCursorDisplaced."

#print axioms LeanSVM.Compiler.LowerCursorDisplaced.respects_clock
#print axioms LeanSVM.Compiler.LowerCursorDisplaced.checkSafeSyscallABI_scratch_sim
#print axioms LeanSVM.Compiler.LowerCursorDisplaced.displacedClock_sim
#print axioms LeanSVM.Compiler.LowerCursorDisplaced.scratch_compose
