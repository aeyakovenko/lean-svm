/-
  LeanSVM.Compiler.LowerReachClock
  Milestone M13c (`#169` / `lean-svm#75`): displaced clock-buffer layout certificate,
  `reachable_displacedClockReady`, and universal `reachable_clock` (`ReachableClockAt`)
  backed by M10 `FrameLayoutCert` and M13a `lowerPrivate`.
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Compiler.LowerReachSafety
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerReachClock
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open Proofs LowerObservation LowerProofs LowerSource LowerSemantics LowerCertificate
open LowerHelperABI LowerScratchObs LowerABIEndToEnd LowerCursorDisplaced
open ProgramRefinement ProgramMachine ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility RuntimeFrameSafety LowerReachSafety
/-! ### 1. Displaced Clock-Buffer Layout Certificate & Span Geometry -/

/-- Solana Clock sysvar size: 5 × 8-byte fields (`slot`, `epochStartTimestamp`, `epoch`,
    `leaderScheduleEpoch`, `unixTimestamp`). -/
def clockBufBytes : Nat := 40
/-- Static displaced-clock buffer layout certificate paired with M10's `FrameLayoutCert`. -/
structure ClockLayoutCert where
  buf1Off : Int16
  buf2Off : Int16
  maxSrcBump : Nat
  minSpillBase : Nat
  deriving Repr, DecidableEq
/-- Check a single 40-byte displaced clock buffer: inside `[sp - minSpillBase, sp - 16)` and 8-byte aligned. -/
def checkClockBuf (minSpillBase : Nat) (off : Int16) : Bool :=
  decide (-(minSpillBase : Int) ≤ off.toInt) &&
  decide (off.toInt + (clockBufBytes : Int) ≤ -16) && decide (off.toInt % 8 = 0)
/-- Per-node displaced clock buffer: any 8-byte aligned 40-byte slot in the node's own frame,
    including `[r10 - 40, r10)` as allocated by helper `Clock` reads. -/
def checkClockNodeBuf (minSpillBase : Nat) (off : Int16) : Bool :=
  decide (-(minSpillBase : Int) ≤ off.toInt) &&
  decide (off.toInt + (clockBufBytes : Int) ≤ 0) && decide (off.toInt % 8 = 0)
/-- Check that two 40-byte clock buffers are strictly disjoint. -/
def checkClockBufsDisjoint (off1 off2 : Int16) : Bool :=
  decide (off1.toInt + (clockBufBytes : Int) ≤ off2.toInt ∨ off2.toInt + (clockBufBytes : Int) ≤ off1.toInt)
/-- Computable checker for both 40-byte clock buffers, disjointness, own spills, and clock nodes. -/
def checkClockLayout (fcert : FrameLayoutCert) (ccert : ClockLayoutCert) (ctx : LowerCtx) : Bool :=
  decide (8 ≤ fcert.maxFrameBytes ∧ fcert.maxFrameBytes ≤ 4096 ∧ ccert.minSpillBase ≤ fcert.maxFrameBytes ∧
    ccert.maxSrcBump % 8 = 0 ∧ ccert.maxSrcBump + clockBufBytes ≤ fcert.maxFrameBytes) &&
  checkClockBuf ccert.minSpillBase ccert.buf1Off && checkClockBuf ccert.minSpillBase ccert.buf2Off &&
  checkClockBufsDisjoint ccert.buf1Off ccert.buf2Off &&
  ctx.cert.nodes.toList.all fun n => match displacedClockOff? ctx n with
    | none => true
    | some off => match n.callDepth? with
      | some d => decide (d ≤ fcert.maxDepth) && checkClockNodeBuf ccert.minSpillBase off
      | none => false
/-- Source bump-pointer readiness: `mc.host.stackSp` stays 8-byte aligned in frame 0 with 40-byte headroom. -/
def SrcBumpReady (ccert : ClockLayoutCert) (x : Input) (ms : MonoState) : Prop :=
  ∀ code env k mc, ms = .running code env k mc →
    x.initStackSp.toNat - ccert.maxSrcBump ≤ mc.host.stackSp.toNat ∧ mc.host.stackSp.toNat ≤ x.initStackSp.toNat ∧
      mc.host.stackSp.toNat % 8 = 0
/-- Alias for `LowerABIEndToEnd.ReachableDisplacedClockAt`. -/
abbrev ReachableClockAt := LowerABIEndToEnd.ReachableDisplacedClockAt

/-- Every byte of the 5 Clock sysvar fields (`0, 8, 16, 24, 32`) lies in `inSpan b 40`. -/
theorem clockField_inSpan {b : Ptr} {fieldOff k : Nat} (hNW : b.toNat + 40 ≤ 2 ^ 64)
    (hf : fieldOff = 0 ∨ fieldOff = 8 ∨ fieldOff = 16 ∨ fieldOff = 24 ∨ fieldOff = 32) (hk : k < 8) :
    inSpan b 40 (b + UInt64.ofNat fieldOff + UInt64.ofNat k) := by
  have h40 : (40 : UInt64).toNat = 40 := by decide
  have h1 : (b + UInt64.ofNat fieldOff).toNat = b.toNat + fieldOff := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (b + UInt64.ofNat fieldOff + UInt64.ofNat k).toNat = b.toNat + fieldOff + k := by
    rw [UInt64.toNat_add, h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by rw [h40]
                      omega⟩
private theorem checkClockBuf_parts {minSpillBase : Nat} {off : Int16} (h : checkClockBuf minSpillBase off = true) :
    -(minSpillBase : Int) ≤ off.toInt ∧ off.toInt + 40 ≤ -16 ∧ off.toInt % 8 = 0 := by
  simp only [checkClockBuf, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩
private theorem checkClockNodeBuf_parts {minSpillBase : Nat} {off : Int16}
    (h : checkClockNodeBuf minSpillBase off = true) :
    -(minSpillBase : Int) ≤ off.toInt ∧ off.toInt + 40 ≤ 0 ∧ off.toInt % 8 = 0 := by
  simp only [checkClockNodeBuf, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩
/-- The stricter layout-witness check implies the per-node check. -/
theorem checkClockNodeBuf_of_checkClockBuf {minSpillBase : Nat} {off : Int16}
    (h : checkClockBuf minSpillBase off = true) : checkClockNodeBuf minSpillBase off = true := by
  obtain ⟨h1, h2, h3⟩ := checkClockBuf_parts h
  have h0 : off.toInt + (clockBufBytes : Int) ≤ 0 := by
    simp only [clockBufBytes]
    omega
  unfold checkClockNodeBuf
  rw [decide_eq_true h1, decide_eq_true h0, decide_eq_true h3]
  rfl
/-- Geometry lemma for a checked IR displaced 40-byte clock buffer at depth `d`. -/
theorem clockBuf_admissible_and_private {fcert : FrameLayoutCert} {minSpillBase d : Nat}
    {off : Int16} {x : Input} (hMaxF : fcert.maxFrameBytes ≤ 4096) (hMinB : minSpillBase ≤ fcert.maxFrameBytes)
    (hd : d ≤ fcert.maxDepth) (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hSpAlign : x.initStackSp.toNat % 8 = 0) (hBuf : checkClockNodeBuf minSpillBase off = true) :
    let r10 := x.initStackSp + UInt64.ofNat (4096 * d)
    let b := r10 + signExt16 off
    b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧ b.toNat % 8 = 0 ∧ b.toNat + 40 ≤ 2 ^ 64 ∧
    (∀ p, inSpan b 40 p → inFrameSlot r10 minSpillBase p ∧
      inFrameSlot r10 fcert.maxFrameBytes p ∧ frameSlotRegion fcert x p ∧ p.toNat < ACC_MEM_LO.toNat) := by
  obtain ⟨hOffLo, hOffHi, hOffMod⟩ := checkClockNodeBuf_parts hBuf
  have hR10 := frame_sp_toNat hSpHi hd
  obtain ⟨hLoPos, hGap, hAccLt⟩ : 0 < STACK_MEM_LO.toNat ∧ STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧
      ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have hB := sp_negOff_toNat (sp := x.initStackSp + UInt64.ofNat (4096 * d)) (bound := minSpillBase)
    (by omega) (by omega) hOffLo (by omega)
  refine ⟨fun hZ => by have : (x.initStackSp + UInt64.ofNat (4096 * d) + signExt16 off).toNat = 0 := hZ ▸ rfl
                       omega, by omega, by omega, by omega, fun p ⟨hp1, hp2⟩ => ?_⟩
  have h40 : (40 : UInt64).toNat = 40 := by decide
  have hSlotMax : inFrameSlot (x.initStackSp + UInt64.ofNat (4096 * d)) fcert.maxFrameBytes p :=
    inFrameSlot_of_bounds (by omega) hMaxF (by omega) (by omega) (by omega)
  exact ⟨inFrameSlot_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega),
    hSlotMax, ⟨d, hd, hSlotMax⟩, by omega⟩
/-- Geometry lemma for the source bump clock buffer `a = mc.host.stackSp - 40` in frame 0. -/
theorem srcClockBuf_admissible_and_private {fcert : FrameLayoutCert} {ccert : ClockLayoutCert}
    {x : Input} {mc : MonoMach} (hGe8 : 8 ≤ fcert.maxFrameBytes) (hMaxF : fcert.maxFrameBytes ≤ 4096)
    (hBumpBound : ccert.maxSrcBump + 40 ≤ fcert.maxFrameBytes)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hMcLo : x.initStackSp.toNat - ccert.maxSrcBump ≤ mc.host.stackSp.toNat)
    (hMcHi : mc.host.stackSp.toNat ≤ x.initStackSp.toNat) (hMcAlign : mc.host.stackSp.toNat % 8 = 0) :
    let a := mc.host.stackSp - 40
    a ≠ 0 ∧ a.toNat < ACC_MEM_LO.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 40 ≤ 2 ^ 64 ∧
    (∀ p, inSpan a 40 p → frameSlotRegion fcert x p) := by
  obtain ⟨hLoPos, hGap, hAccLt⟩ : 0 < STACK_MEM_LO.toNat ∧ STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧
      ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have h40 : (40 : UInt64).toNat = 40 := by decide
  have hSub : (mc.host.stackSp - 40).toNat = mc.host.stackSp.toNat - 40 := by
    rw [UInt64.toNat_sub_of_le]
    · rw [h40]
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h40]
                                           omega)
  refine ⟨fun hZ => by have : (mc.host.stackSp - 40).toNat = 0 := hZ ▸ rfl
                       omega, by omega, by omega, by omega, fun p ⟨hp1, hp2⟩ => ?_⟩
  have hSlot : inFrameSlot x.initStackSp fcert.maxFrameBytes p :=
    inFrameSlot_of_bounds hGe8 hMaxF hSpLo (by omega) (by omega)
  have hZeroSp : x.initStackSp + UInt64.ofNat (4096 * 0) = x.initStackSp := by simp [UInt64.add_zero]
  exact ⟨0, Nat.zero_le _, by simpa only [hZeroSp] using hSlot⟩
/-- Two checked, mutually disjoint clock offsets produce disjoint 40-byte address spans. -/
theorem clockBufs_disjoint {sp : Ptr} {minSpillBase : Nat} {off1 off2 : Int16}
    (hLo : STACK_MEM_LO.toNat + minSpillBase ≤ sp.toNat) (hMax : minSpillBase ≤ 4096)
    (h1 : checkClockBuf minSpillBase off1 = true) (h2 : checkClockBuf minSpillBase off2 = true)
    (hDisj : checkClockBufsDisjoint off1 off2 = true) :
    spansDisjoint (sp + signExt16 off1) 40 (sp + signExt16 off2) 40 := by
  obtain ⟨hLo1, hHi1, _⟩ := checkClockBuf_parts h1
  obtain ⟨hLo2, hHi2, _⟩ := checkClockBuf_parts h2
  have h40 : (40 : UInt64).toNat = 40 := by decide
  have hD : off1.toInt + 40 ≤ off2.toInt ∨ off2.toInt + 40 ≤ off1.toInt := of_decide_eq_true hDisj
  unfold spansDisjoint
  rw [sp_negOff_toNat hLo hMax hLo1 (by omega), sp_negOff_toNat hLo hMax hLo2 (by omega), h40]
  omega

/-! ### 2. `reachable_displacedClockReady` & Universal `reachable_clock` -/

theorem checkClockLayout_parts {fcert : FrameLayoutCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} (h : checkClockLayout fcert ccert ctx = true) :
    8 ≤ fcert.maxFrameBytes ∧ fcert.maxFrameBytes ≤ 4096 ∧
    ccert.minSpillBase ≤ fcert.maxFrameBytes ∧ ccert.maxSrcBump % 8 = 0 ∧
    ccert.maxSrcBump + 40 ≤ fcert.maxFrameBytes ∧ checkClockBuf ccert.minSpillBase ccert.buf1Off = true ∧
    checkClockBuf ccert.minSpillBase ccert.buf2Off = true ∧
    checkClockBufsDisjoint ccert.buf1Off ccert.buf2Off = true ∧
    ∀ n ∈ ctx.cert.nodes.toList, ∀ off, displacedClockOff? ctx n = some off →
      ∃ d, n.callDepth? = some d ∧ d ≤ fcert.maxDepth ∧ checkClockNodeBuf ccert.minSpillBase off = true := by
  simp only [checkClockLayout, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h8, hM, hB, hA, hS⟩ := of_decide_eq_true h.1.1.1.1
  refine ⟨h8, hM, hB, hA, hS, h.1.1.1.2, h.1.1.2, h.1.2, fun n hn off hoff => ?_⟩
  have hN := h.2 n hn
  simp only [hoff] at hN
  cases hCD : n.callDepth? with
  | none => simp [hCD] at hN
  | some d =>
    simp only [hCD, Bool.and_eq_true] at hN
    exact ⟨d, rfl, of_decide_eq_true hN.1, hN.2⟩
private theorem reach_saved_bounds {fcert : FrameLayoutCert} {p : Program} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} {f : Func} {fc : FuncCert} {d : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location} {ir : IRState} {env : Host}
    (hCert : checkCertFrames fcert ec hs = true) (hr : Reach p ec hs x f fc d saved loc ir env) :
    fcTotal fc ≤ fcert.maxFrameBytes ∧ ∀ fr ∈ saved, ∃ d' < d,
      fr.1 = x.initStackSp + UInt64.ofNat (4096 * d') ∧ fr.2.2 ≤ fcert.maxFrameBytes := by
  simp only [checkCertFrames, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCert
  induction hr with
  | entry => exact ⟨hCert.1, fun _ hM => nomatch hM⟩
  | body _ _ ih | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih
  | resumeTagWord _ _ _ _ ih | jump _ _ _ _ _ _ ih => exact ih
  | callee hrC _ _ hcM _ ih =>
    refine ⟨hCert.2 _ hcM, fun fr hM => ?_⟩
    cases hM with
    | head => exact ⟨_, Nat.lt_succ_self _, by rw [reach_stackPtr hrC, mul_4096_eq], ih.1⟩
    | tail _ hT =>
      obtain ⟨d', hd', hS, hTot⟩ := ih.2 fr hT
      exact ⟨d', Nat.lt_succ_of_lt hd', hS, hTot⟩
  | calleeTagWord hrC _ _ hcM _ ih =>
    refine ⟨hCert.2 _ hcM, fun fr hM => ?_⟩
    cases hM with
    | head => exact ⟨_, Nat.lt_succ_self _, by rw [reach_stackPtr hrC, mul_4096_eq], ih.1⟩
    | tail _ hT =>
      obtain ⟨d', hd', hS, hTot⟩ := ih.2 fr hT
      exact ⟨d', Nat.lt_succ_of_lt hd', hS, hTot⟩
theorem clockNodes_bounds {fcert : FrameLayoutCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} (hClock : checkClockLayout fcert ccert ctx = true) :
    8 ≤ fcert.maxFrameBytes ∧ fcert.maxFrameBytes ≤ 4096 ∧
    ∀ n ∈ ctx.cert.nodes.toList, ∀ off,
      displacedClockOff? ctx n = some off →
      ∃ d, n.callDepth? = some d ∧ d ≤ fcert.maxDepth ∧
        -(fcert.maxFrameBytes : Int) ≤ off.toInt ∧ off.toInt + 40 ≤ 0 := by
  obtain ⟨hGe8, hMaxF, hMinB, _, _, _, _, _, hNodes⟩ := checkClockLayout_parts hClock
  refine ⟨hGe8, hMaxF, fun n hn off hoff => ?_⟩
  obtain ⟨d, hd, hdLe, hBuf⟩ := hNodes n hn off hoff
  obtain ⟨hLo, hHi, _⟩ := checkClockNodeBuf_parts hBuf
  exact ⟨d, hd, hdLe, by omega, hHi⟩

/-- Every static IR displaced clock byte under `checkClockLayout` lies in `frameSlotRegion`. -/
theorem irClockPrivate_of_checkClockLayout {fcert : FrameLayoutCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} {x : Input} (hClock : checkClockLayout fcert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat) :
    ∀ a, irClockPrivate ctx x a → frameSlotRegion fcert x a := by
  obtain ⟨hGe8, hMaxF, hNodes⟩ := clockNodes_bounds hClock
  exact irClockPrivate_sub_frameSlotRegion hGe8 hMaxF hSpLo hSpHi hNodes

/-- Frame-0 byte-interval classification for `irClockPrivate` under `checkClockLayout`. -/
theorem irClockPrivate_cases_of_clock {fcert : FrameLayoutCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} {x : Input} (hClock : checkClockLayout fcert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    {a : Ptr} (ha : irClockPrivate ctx x a) :
    x.initStackSp.toNat ≤ a.toNat ∨
    ∃ n ∈ ctx.cert.nodes.toList, ∃ off,
      n.callDepth? = some 0 ∧ displacedClockOff? ctx n = some off ∧
      let cLo := (-off.toInt).toNat
      40 ≤ cLo ∧ cLo ≤ fcert.maxFrameBytes ∧
      x.initStackSp.toNat - cLo ≤ a.toNat ∧ a.toNat < x.initStackSp.toNat - (cLo - 40) := by
  obtain ⟨_, hMaxF, hNodes⟩ := clockNodes_bounds hClock
  exact irClockPrivate_cases hMaxF hSpLo hSpHi hNodes ha

/-- Every source bump clock byte under `checkClockLayout` + `SrcBumpReady` lies in `frameSlotRegion`. -/
theorem srcClockPrivate_of_bump {fcert : FrameLayoutCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} {x : Input} (hClock : checkClockLayout fcert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      SrcBumpReady ccert x s) :
    ∀ a, srcClockPrivate ctx x a → frameSlotRegion fcert x a := by
  obtain ⟨hGe8, hMaxF, _, _, hBumpB, _, _, _, _⟩ := checkClockLayout_parts hClock
  intro a ⟨code, env, k, mc, _, _, hStar, _, _, _, ha⟩
  obtain ⟨hMcLo, hMcHi, hMcAlign⟩ := hBump _ hStar code env k mc rfl
  exact (srcClockBuf_admissible_and_private hGe8 hMaxF hBumpB hSpLo hSpHi hMcLo hMcHi hMcAlign).2.2.2.2
    a ha

/-- Combined compiler-scratch containment + observation bounds from `checkClockLayout` + `SrcBumpReady`. -/
theorem lowerPrivate_sub_observation_of_clock {fcert : FrameLayoutCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} {x : Input} (hLay : checkFrameLayout fcert ctx.target = true)
    (hD : checkCertCallDepths fcert ctx = true) (hClock : checkClockLayout fcert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      SrcBumpReady ccert x s) :
    (∀ a, lowerPrivate ctx x a → frameSlotRegion fcert x a) ∧
    (∀ a, lowerPrivate ctx x a → backendPrivate a) ∧
    (∀ a, lowerPrivate ctx x a → a.toNat < ACC_MEM_LO.toNat) ∧
    (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ lowerPrivate ctx x a) :=
  lowerPrivate_sub_observation hLay hD hSpLo hSpHi
    (irClockPrivate_of_checkClockLayout hClock hSpLo hSpHi)
    (srcClockPrivate_of_bump hClock hSpLo hSpHi hBump)

/-- Layout-certificate discharge of `DisplacedClockReady` into compiler-scratch `lowerPrivate ctx`. -/
theorem displacedClockReady_of_layout {fcert : FrameLayoutCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} {x : Input} {ms : MonoState} (hClock : checkClockLayout fcert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hSpAlign : x.initStackSp.toNat % 8 = 0)
    (hs : MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) ms)
    (hBump : SrcBumpReady ccert x ms) :
    DisplacedClockReady (lowerPrivate ctx) ctx x ms := by
  obtain ⟨hGe8, hMaxF, hMinB, _, hBumpB, _, _, _, hNodes⟩ := checkClockLayout_parts hClock
  intro code env k mc hms n hn hCode off d hoff hd
  obtain ⟨d', hd', hdLe, hBuf⟩ := hNodes n hn off hoff
  cases Option.some.inj (hd.symm.trans hd')
  obtain ⟨hMcLo, hMcHi, hMcAlign⟩ := hBump code env k mc hms
  have hS := srcClockBuf_admissible_and_private hGe8 hMaxF hBumpB hSpLo hSpHi hMcLo hMcHi hMcAlign
  have hI := clockBuf_admissible_and_private hMaxF hMinB hdLe hSpLo hSpHi hSpAlign hBuf
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1,
    fun p hp => Or.inr (Or.inr ⟨code, env, k, mc, n, off, hms ▸ hs, hn, hCode, hoff, hp⟩),
    fun p hp => Or.inr (Or.inl ⟨n, hn, d, off, hd, hoff, hp⟩)⟩
/-- M13c core theorem 1 (`reachable_displacedClockReady`): proves `DisplacedClockReady`,
    mutual disjointness of both 40-byte clock buffers, admissibility, privacy in `frameSlotRegion`
    and `x.privateRegion`, own-spill separation, and caller-frame separation. -/
theorem reachable_displacedClockReady {fcert : FrameLayoutCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    {f : Func} {fc : FuncCert} {d : Nat} {saved : List (UInt64 × Nat × Nat)}
    {loc : Location} {ir : IRState} {env : Host} {ms : MonoState}
    (hLay : checkFrameLayout fcert ctx.target = true) (hCert : checkCertFrames fcert ec hs = true)
    (hClock : checkClockLayout fcert ccert ctx = true) (hSpillBase : ccert.minSpillBase ≤ fcBase fc)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hSpAlign : x.initStackSp.toNat % 8 = 0) (hPriv : ∀ a, backendPrivate a → x.privateRegion a)
    (hr : Reach ctx.target ec hs x f fc d saved loc ir env)
    (hReach : MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) ms)
    (hBump : SrcBumpReady ccert x ms) :
    let b1 := ir.stackPtr + signExt16 ccert.buf1Off
    let b2 := ir.stackPtr + signExt16 ccert.buf2Off
    DisplacedClockReady (lowerPrivate ctx) ctx x ms ∧ spansDisjoint b1 40 b2 40 ∧
    (∀ b, (b = b1 ∨ b = b2) →
      b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧ b.toNat % 8 = 0 ∧ b.toNat + 40 ≤ 2 ^ 64 ∧
      (∀ p, inSpan b 40 p → frameSlotRegion fcert x p ∧ x.privateRegion p ∧ p.toNat < ACC_MEM_LO.toNat ∧
        ¬ inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) p ∧
        ∀ fr ∈ saved, ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 p ∧ ¬ inFrameSlot fr.1 fcert.maxFrameBytes p)) := by
  obtain ⟨_, hMaxF, hMinB, _, _, hBuf1, hBuf2, hDisj, _⟩ := checkClockLayout_parts hClock
  have hd : d ≤ fcert.maxDepth := reach_depth_bound hLay hr
  have hSp : ir.stackPtr = x.initStackSp + UInt64.ofNat (4096 * d) := by rw [reach_stackPtr hr, mul_4096_eq]
  have hR10 := frame_sp_toNat hSpHi hd
  have hObs := frameSlotRegion_sub_observation hMaxF hSpLo hSpHi
  obtain ⟨hFcTot, hSaved⟩ := reach_saved_bounds hCert hr
  refine ⟨displacedClockReady_of_layout hClock hSpLo hSpHi hSpAlign hReach hBump,
    by rw [hSp]
       exact clockBufs_disjoint (by omega) (by omega) hBuf1 hBuf2 hDisj, fun b hb => ?_⟩
  obtain ⟨off, rfl, hBuf⟩ : ∃ off, b = ir.stackPtr + signExt16 off ∧ checkClockBuf ccert.minSpillBase off = true :=
    hb.elim (fun h => ⟨ccert.buf1Off, h, hBuf1⟩) (fun h => ⟨ccert.buf2Off, h, hBuf2⟩)
  have hGeo := clockBuf_admissible_and_private hMaxF hMinB hd hSpLo hSpHi hSpAlign
    (checkClockNodeBuf_of_checkClockBuf hBuf)
  rw [hSp]
  refine ⟨hGeo.1, hGeo.2.1, hGeo.2.2.1, hGeo.2.2.2.1, fun p hp => ?_⟩
  obtain ⟨hSlotMin, hSlotMax, hLP, hAcc⟩ := hGeo.2.2.2.2 p hp
  have hNoOwn : ¬ inFrameSpill (x.initStackSp + UInt64.ofNat (4096 * d)) (fcBase fc) (fcTotal fc) p := by
    by_cases hBaseLe : fcBase fc ≤ fcTotal fc
    · exact inFrameSlot_disjoint_own_spill (by omega) hSpillBase hBaseLe (by omega) hSlotMin
    · exact fun ⟨_, _, hoLoS, hoHiS, _, _⟩ => by omega
  refine ⟨hLP, hPriv p (hObs.1 p hLP), hAcc, hNoOwn, fun fr hFr => ?_⟩
  obtain ⟨d', hd', hFrSp, hFrTot⟩ := hSaved fr hFr
  rw [hFrSp]
  have hD := hObs.2.2.2.2 (base' := fr.2.1) hd' hd (Nat.le_refl _) (Nat.le_refl _) hFrTot p hSlotMax
  exact ⟨hD.2, hD.1⟩
/-- M13c core theorem 2 (`reachable_clock`): universal discharge of `ReachableClockAt`. -/
theorem reachable_clock {fcert : FrameLayoutCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} {x : Input} (hClock : checkClockLayout fcert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hSpAlign : x.initStackSp.toNat % 8 = 0)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      SrcBumpReady ccert x s) : ReachableClockAt (lowerPrivate ctx) ctx x :=
  fun s hs => displacedClockReady_of_layout hClock hSpLo hSpHi hSpAlign hs (hBump s hs)

/-! ### 3. Concrete Depth-1 Displaced-Clock Witness & Negative Rejection Tests -/

private def mkWCert (f : Func) (tot : Nat) : FuncCert :=
  { func := f, alloc := (⟨∅, f.blocks, tot, 0, false⟩ : AllocResult), inCert := [], outCert := [] }
def witnessPost4 : MonoCode := .letBind 4 (.proj 0 3) (.ret 4)
def witnessPost3 : MonoCode := .letBind 3 (.app `LeanSVM.rawLoadU64 [.var 1, .erased]) witnessPost4
def witnessPost2 : MonoCode := .letBind 2 (.externCall "sol_get_clock_sysvar" [.var 1]) witnessPost3
def witnessPost1 : MonoCode := .letBind 1 (.proj 0 0) witnessPost2
def witnessClockCode : MonoCode := .letBind 0 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 40), .erased]) witnessPost1
def witnessMonoProg : MonoProgram := ⟨`entry, [⟨`entry, [0], witnessClockCode⟩]⟩
def witnessClockHelper : Func :=
  { name := "clockHelper", labelPrefix := "clockHelper", isEntry := false, params := #[0],
    stackAllocBytes := 112, nextVReg := 3, blocks := #[{ id := 0, stmts := #[.stackAddr 0 (-56),
      .syscall (some 1) "sol_get_clock_sysvar" #[0], .load .b8 2 0 0], term := .ret 2 }] }
def witnessClockEntry : Func :=
  { name := "entry", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 32,
    nextVReg := 2, blocks := #[{ id := 0, stmts := #[.call (some 1) "clockHelper" #[0]], term := .ret 1 }] }
def witnessClockProg : Program :=
  { entry := witnessClockEntry, helpers := #[witnessClockHelper], rodata := ByteArray.empty }
def witnessClockNode : LowerNode :=
  { id := 0, srcCode := witnessClockCode, irLoc := ⟨some "clockHelper", 0, 0⟩,
    varMap := [], jpMap := [], rule := .mem, succs := [1], callDepth? := some 1 }
def witnessClockSucc : LowerNode :=
  { id := 1, srcCode := .ret 4, irLoc := ⟨some "clockHelper", 0, 3⟩,
    varMap := [], jpMap := [], rule := .ret, succs := [], callDepth? := some 1 }
def witnessClockCtx : LowerCtx :=
  ⟨witnessMonoProg, [], witnessClockProg, ⟨#[witnessClockNode, witnessClockSucc], 0, #[]⟩⟩
def witnessFrameLayout : FrameLayoutCert := ⟨1, 128, 1, [("clockHelper", 0)]⟩
def witnessClockLayout : ClockLayoutCert := ⟨-56, -96, 40, 112⟩
def witnessClockInput (mem : UInt64 → UInt8) (host : Host) : Input :=
  { ptr := ACC_MEM_LO, initMem := mem, initStackSp := STACK_MEM_LO + 4096,
    hostState := { host with stackSp := STACK_MEM_LO + 4096 }, rodataBase := 0, privateRegion := backendPrivate }

private def witnessSpInv (x : Input) : MonoState → Prop
  | .running code _ k mc => k = [] ∧ ((mc.host.stackSp = x.initStackSp ∧ code = witnessClockCode) ∨
      (mc.host.stackSp = x.initStackSp - 40 ∧ (code = witnessPost1 ∨ code = witnessPost2 ∨
        code = witnessPost3 ∨ code = witnessPost4 ∨ code = .ret 4)))
  | _ => True
private theorem witness_rhs_ok {e mc rhs}
    (hR : ((∃ r, rhs = .proj 0 r) ∨ rhs = .externCall "sol_get_clock_sysvar" [.var 1]) ∨
      rhs = .app `LeanSVM.rawLoadU64 [.var 1, .erased]) :
    (∀ v mc', evalRhs witnessMonoProg [] e mc rhs = .val v mc' → mc'.host.stackSp = mc.host.stackSp) ∧
    (∀ cb e', evalRhs witnessMonoProg [] e mc rhs ≠ .call cb e') := by
  rcases hR with h1 | rfl
  · rcases h1 with ⟨r, rfl⟩ | rfl
    all_goals simp only [evalRhs, evalAtoms, evalAtom]
    all_goals refine ⟨fun _ _ h => ?_, fun _ _ h => ?_⟩
    all_goals split at h
    all_goals try (split at h)
    all_goals try (split at h)
    all_goals cases h
    all_goals first | rfl | exact StackHostFree.call_stackSp (by assumption)
  · cases hv : e.vars 1 with
    | none =>
      have hT : evalRhs witnessMonoProg [] e mc (.app `LeanSVM.rawLoadU64 [.var 1, .erased]) = .trap := by
        simp [evalRhs, evalAtoms, evalAtom, hv]
      exact ⟨fun _ _ h => (by cases hT.symm.trans h), fun _ _ h => (by cases hT.symm.trans h)⟩
    | some v => cases v with
      | scalar p =>
        have hV : evalRhs witnessMonoProg [] e mc (.app `LeanSVM.rawLoadU64 [.var 1, .erased]) =
            .val (okVal (.scalar (loadBytes mc.mem p .b8))) mc := by
          simp only [evalRhs, evalAtoms, evalAtom, hv]
          rfl
        exact ⟨fun _ _ h => (by cases hV.symm.trans h
                                rfl), fun _ _ h => (by cases hV.symm.trans h)⟩
      | nat _ | ctor _ _ | erased =>
        have hT : evalRhs witnessMonoProg [] e mc (.app `LeanSVM.rawLoadU64 [.var 1, .erased]) = .trap := by
          simp only [evalRhs, evalAtoms, evalAtom, hv]
          rfl
        exact ⟨fun _ _ h => (by cases hT.symm.trans h), fun _ _ h => (by cases hT.symm.trans h)⟩
private theorem witness_star_bump (mem : UInt64 → UInt8) (host : Host) :
    ∀ s, MonoStepStar witnessMonoProg [] (MonoState.init witnessMonoProg (witnessClockInput mem host)) s →
      SrcBumpReady witnessClockLayout (witnessClockInput mem host) s := by
  have hA : ∀ e mc, evalRhs witnessMonoProg [] e mc (.app `LeanSVM.rawStackAlloc [.lit (.uint64 40), .erased]) =
      .val (okVal (.scalar (mc.host.stackSp - 40)))
        { mc with host := { mc.host with stackSp := mc.host.stackSp - 40 } } := fun _ _ => rfl
  have hStar : ∀ {a b}, witnessSpInv (witnessClockInput mem host) a →
      MonoStepStar witnessMonoProg [] a b → witnessSpInv (witnessClockInput mem host) b := fun ha hs => by
    induction hs with
    | refl _ => exact ha
    | step h1 _ ih =>
      apply ih
      cases h1 with
      | letVal he =>
        obtain ⟨hk, ⟨hEq, hC⟩ | ⟨hEq, hC | hC | hC | hC | hC⟩⟩ := ha
        all_goals cases hC
        · rw [hA] at he
          cases he
          exact ⟨hk, Or.inr ⟨hEq ▸ rfl, Or.inl rfl⟩⟩
        · exact ⟨hk, Or.inr ⟨((witness_rhs_ok (Or.inl (Or.inl ⟨0, rfl⟩))).1 _ _ he).trans hEq, Or.inr (Or.inl rfl)⟩⟩
        · exact ⟨hk, Or.inr ⟨((witness_rhs_ok (Or.inl (Or.inr rfl))).1 _ _ he).trans hEq, Or.inr (Or.inr (Or.inl rfl))⟩⟩
        · exact ⟨hk, Or.inr ⟨((witness_rhs_ok (Or.inr rfl)).1 _ _ he).trans hEq, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩
        · exact ⟨hk, Or.inr ⟨((witness_rhs_ok (Or.inl (Or.inl ⟨3, rfl⟩))).1 _ _ he).trans hEq,
            Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩⟩
      | letCall he =>
        obtain ⟨_, ⟨_, hC⟩ | ⟨_, hC | hC | hC | hC | hC⟩⟩ := ha
        all_goals cases hC
        · rw [hA] at he
          cases he
        · exact absurd he ((witness_rhs_ok (Or.inl (Or.inl ⟨0, rfl⟩))).2 _ _)
        · exact absurd he ((witness_rhs_ok (Or.inl (Or.inr rfl))).2 _ _)
        · exact absurd he ((witness_rhs_ok (Or.inr rfl)).2 _ _)
        · exact absurd he ((witness_rhs_ok (Or.inl (Or.inl ⟨3, rfl⟩))).2 _ _)
      | retFrame _ => cases ha.1
      | letTrap _ | retTop _ | retTopBad _ | retFrameBad _ | jmpTrap _ | casesTrap _ | unreach => trivial
      | jpDef | jmp _ | casesTake _ =>
        rcases ha.2 with ⟨_, hC⟩ | ⟨_, hC | hC | hC | hC | hC⟩
        all_goals cases hC
  intro s hs code env k mc hms
  have hInv := hStar (show witnessSpInv _ (MonoState.init witnessMonoProg _) from ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) hs
  rw [hms] at hInv
  rcases hInv.2 with ⟨hEq, _⟩ | ⟨hEq, _⟩
  all_goals rw [hEq, show (witnessClockInput mem host).initStackSp = STACK_MEM_LO + 4096 from rfl]
  all_goals exact ⟨by decide, by decide, by decide⟩
/-- Non-vacuous depth-1 displaced-clock witness (`entry → clockHelper`). -/
theorem witness_m13c_depth1 (mem : UInt64 → UInt8) (host : Host) :
    let x := witnessClockInput mem host
    let sp1 := (STACK_MEM_LO + 4096 : UInt64) + 4096
    let ec := mkWCert witnessClockEntry 48
    let hc1 := mkWCert witnessClockHelper 128
    let b1 := sp1 + signExt16 (-56 : Int16)
    let b2 := sp1 + signExt16 (-96 : Int16)
    displacedClockOff? witnessClockCtx witnessClockNode = some (-56 : Int16) ∧ spansDisjoint b1 40 b2 40 ∧
    (∀ b, (b = b1 ∨ b = b2) →
      b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧ b.toNat % 8 = 0 ∧ b.toNat + 40 ≤ 2 ^ 64 ∧
      (∀ p, inSpan b 40 p → frameSlotRegion witnessFrameLayout x p ∧ x.privateRegion p ∧
        p.toNat < ACC_MEM_LO.toNat ∧ ¬ inFrameSpill sp1 (fcBase hc1) (fcTotal hc1) p ∧
        ¬ inFrameSpill (STACK_MEM_LO + 4096) (fcBase ec) (fcTotal ec) p ∧
        ¬ inFrameSlot (STACK_MEM_LO + 4096) witnessFrameLayout.maxFrameBytes p)) ∧
    ReachableClockAt (lowerPrivate witnessClockCtx) witnessClockCtx x := by
  intro x sp1 ec hc1 b1 b2
  let ir0 := initFuncIRState witnessClockEntry [ACC_MEM_LO] mem (STACK_MEM_LO + 4096) 0 ByteArray.empty
  let ir1 := initFuncIRState witnessClockHelper [ACC_MEM_LO] ir0.mem (ir0.stackPtr + 4096) 0 ByteArray.empty
  have hReach : Reach witnessClockProg ec [hc1] x witnessClockHelper hc1 1
      [(STACK_MEM_LO + 4096, fcBase ec, fcTotal ec)] (.stmts witnessClockHelper.blocks[0]!.stmts.toList) ir1
        x.hostState :=
    Reach.body (Reach.callee (Reach.body Reach.entry (b := witnessClockEntry.blocks[0]!) rfl)
      (hf := witnessClockHelper) (hc := hc1) rfl rfl List.mem_cons_self rfl) (b := witnessClockHelper.blocks[0]!) rfl
  obtain ⟨hLo, hHi, hAlign⟩ : STACK_MEM_LO.toNat + 128 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat + 4096 * 1 ≤ STACK_MEM_HI.toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  have hChk : checkClockLayout witnessFrameLayout witnessClockLayout witnessClockCtx = true := by decide +kernel
  have hRes := reachable_displacedClockReady (fcert := witnessFrameLayout) (ccert := witnessClockLayout)
    (ctx := witnessClockCtx) (ec := ec) (hs := [hc1]) (x := x) (ms := MonoState.init witnessMonoProg x)
    (by decide) (by decide) hChk (by decide) hLo hHi hAlign (fun _ h => h) hReach (.refl _)
    (witness_star_bump mem host _ (.refl _))
  refine ⟨by decide +kernel, hRes.2.1, fun b hb => ?_, reachable_clock (fcert := witnessFrameLayout)
    (ccert := witnessClockLayout) (ctx := witnessClockCtx) hChk hLo hHi hAlign (witness_star_bump mem host)⟩
  obtain ⟨h1, h2, h3, h4, hP⟩ := hRes.2.2 b hb
  exact ⟨h1, h2, h3, h4, fun p hp =>
    let ⟨hLP, hPr, hAcc, hOwn, hS⟩ := hP p hp
    let ⟨hC1, hC2⟩ := hS _ List.mem_cons_self
    ⟨hLP, hPr, hAcc, hOwn, hC1, hC2⟩⟩
/-- Negative tests: overlapping, out-of-frame, ABI-colliding, and misaligned clock buffers. -/
theorem clockLayout_rejects_invalid :
    let chk (b1 b2 : Int16) := checkClockLayout witnessFrameLayout ⟨b1, b2, 40, 112⟩ witnessClockCtx = false
    chk (-56) (-72) ∧ chk (-56) (-160) ∧ chk (-48) (-96) ∧ chk (-60) (-104) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReachClock."
end LeanSVM.Compiler.LowerReachClock
