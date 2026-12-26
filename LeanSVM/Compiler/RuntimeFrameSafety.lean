/-
  LeanSVM.Compiler.RuntimeFrameSafety
  Milestone M10 (`#169` / `lean-svm#73`): generic static call-graph rank and frame-layout
  certificate discharging `RuntimeAdmissibility.frame` universally by induction on
  `CertifiedAdmissibility.Reach`, without per-input reachability proofs.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Compiler.CertifiedAdmissibilityCore
import LeanSVM.Compiler.ExecutionContract
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.RuntimeFrameSafety

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open Proofs LowerObservation LowerProofs ProgramRefinement ProgramMachine
open ProgramBlockRefinement ProgramCallRefinement CertifiedAdmissibility

/-! ### 1. Static Call-Graph Rank & Frame-Layout Certificate -/

/-- Static call-graph rank and frame-size certificate for an IR `Program`.
    Every internal `call` must strictly decrease function rank, bounding maximum reachable
    call depth by `maxDepth` without per-input `Reach` inductions. -/
structure FrameLayoutCert where
  maxDepth : Nat
  maxFrameBytes : Nat
  entryRank : Nat
  helperRanks : List (String × Nat)
  deriving Repr, DecidableEq

/-- Lookup a helper's static call-graph rank by assembly label prefix. -/
def lookupRank (ranks : List (String × Nat)) (lbl : String) : Option Nat :=
  (ranks.find? (fun p => p.1 == lbl)).map Prod.snd
/-- Check that every local call in `ss` targets a ranked helper of strictly lower rank. -/
def checkStmtsCalls (ranks : List (String × Nat)) (callerRank : Nat) (ss : List Stmt) : Bool :=
  ss.all fun s => match s with
    | .call _ fnLabel _ | .callTagWord _ _ fnLabel _ => match lookupRank ranks fnLabel with
      | some calleeRank => decide (calleeRank < callerRank)
      | none => false
    | _ => true
/-- Check rank-decreasing calls and stack allocation bound for a single function. -/
def checkFuncLayout (cert : FrameLayoutCert) (callerRank : Nat) (f : Func) : Bool :=
  decide (callerRank ≤ cert.maxDepth) && decide (f.stackAllocBytes ≤ cert.maxFrameBytes) &&
  f.blocks.toList.all (fun b => checkStmtsCalls cert.helperRanks callerRank b.stmts.toList)
/-- Computable Boolean checker for acyclic call-graph rank decrease and frame size bounds. -/
def checkFrameLayout (cert : FrameLayoutCert) (p : Program) : Bool :=
  -- The deepest frame the VM allows ends on the stack cell, so it is not used.
  decide (cert.maxDepth < maxCallDepth - 1) && decide (cert.maxFrameBytes ≤ 4096) &&
  checkFuncLayout cert cert.entryRank p.entry &&
  p.helpers.toList.all fun hf => match lookupRank cert.helperRanks hf.labelPrefix with
    | some r => checkFuncLayout cert r hf
    | none => false
/-- Computable Boolean checker that entry and helper `FuncCert`s respect `cert.maxFrameBytes`. -/
def checkCertFrames (cert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) : Bool :=
  decide (fcTotal ec ≤ cert.maxFrameBytes) &&
  hs.all (fun hc => decide (fcTotal hc ≤ cert.maxFrameBytes))

/-! ### 2. Backend-Private Stack Region & Empty Rodata Mirror -/

/-- Canonical backend-private address region covering the sBPF stack `[STACK_MEM_LO, STACK_MEM_HI)`. -/
def backendPrivate (a : Ptr) : Prop :=
  STACK_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < STACK_MEM_HI.toNat

/-- Every account-memory address (`≥ ACC_MEM_LO`) lies strictly outside `backendPrivate`. -/
theorem backendPrivate_account_visible (a : Ptr) (hAcc : ACC_MEM_LO.toNat ≤ a.toNat) :
    ¬ backendPrivate a := by
  intro ⟨_, hHi⟩
  have hGap : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  omega

/-- An empty `.rodata` pool is trivially mirrored in any memory at any base address. -/
theorem rodataMirror_empty (mem : UInt64 → UInt8) (base : UInt64) :
    RodataMirror mem base ByteArray.empty :=
  fun k hk => absurd hk (Nat.not_lt_zero k)

private theorem signExt16_neg_toNat (off : Int16) (hLo : -(4096 : Int) ≤ off.toInt)
    (hHi : off.toInt ≤ -8) :
    (signExt16 off).toNat = 2 ^ 64 - (-off.toInt).toNat := by
  unfold signExt16
  have hMod : (Int64.ofInt off.toInt).toUInt64.toNat =
      (off.toInt % (2 ^ 64 : Int)).toNat := by
    change (BitVec.ofInt 64 off.toInt).toNat = (off.toInt % (2 ^ 64 : Int)).toNat
    rw [BitVec.toNat_ofInt]
    rfl
  rw [hMod]
  have hEmod : off.toInt % (2 ^ 64 : Int) = off.toInt + (2 ^ 64 : Int) := by
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hEmod]
  omega

/-- Every spill byte of a frame inside `[STACK_MEM_LO + total, STACK_MEM_HI]` lies in `backendPrivate`. -/
theorem inFrameSpill_bounds {sp : UInt64} {base total : Nat} {a : Ptr}
    (hLo : STACK_MEM_LO.toNat + total ≤ sp.toNat) (hTot : total ≤ 4096) (hSpill : inFrameSpill sp base total a) :
    STACK_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < sp.toNat := by
  obtain ⟨off, k, hoLo, hoHi, hk, rfl⟩ := hSpill
  have hSE := signExt16_neg_toNat off (by omega) (by omega)
  let d := (-off.toInt).toNat
  have hSpLt : sp.toNat < 2 ^ 64 := sp.toNat_lt
  have hMid : (sp + signExt16 off).toNat = sp.toNat - d := by
    rw [UInt64.toNat_add, hSE]
    change (sp.toNat + (2 ^ 64 - d)) % 2 ^ 64 = sp.toNat - d
    have hEq : sp.toNat + (2 ^ 64 - d) = (sp.toNat - d) + 2 ^ 64 := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hkMod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  have hFin : (sp + signExt16 off + UInt64.ofNat k).toNat = sp.toNat - d + k := by
    rw [UInt64.toNat_add, hMid, UInt64.toNat_ofNat', hkMod]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

theorem inFrameSpill_subset_backendPrivate {sp : UInt64} {base total : Nat} {a : Ptr}
    (hLo : STACK_MEM_LO.toNat + total ≤ sp.toNat) (hHi : sp.toNat ≤ STACK_MEM_HI.toNat)
    (hTot : total ≤ 4096) (hSpill : inFrameSpill sp base total a) :
    backendPrivate a :=
  have bounds := inFrameSpill_bounds hLo hTot hSpill
  ⟨bounds.1, Nat.lt_of_lt_of_le bounds.2 hHi⟩

/-! ### 3. Universal `Reach` Stack-Pointer, Depth & Frame-Disjointness Theorems -/

private theorem retState_stackPtr (ir : IRState) (dst? : Option VReg) (rv : UInt64)
    (mem' : UInt64 → UInt8) : (retState ir dst? rv mem').stackPtr = ir.stackPtr := by
  cases dst?
  all_goals rfl

/-- Statement-list evaluation preserves `IRState.stackPtr` across plain ops, syscalls, and calls. -/
theorem evalIRProgStmts_sp {σ : Type} (p : Program) (sys : IRSyscallSem σ) (fuel : Nat)
    (ss : List Stmt) (ir ir' : IRState) (env env' : σ)
    (h : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (ir', env')) :
    ir'.stackPtr = ir.stackPtr := by
  induction ss generalizing ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at h
    cases h
    rfl
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at h
    cases s with
    | syscall dst? _ _ =>
      dsimp only at h
      split at h
      · cases h
      · have hStep := ih _ _ h
        cases dst?
        all_goals exact hStep
    | call dst? _ _ =>
      dsimp only at h
      split at h
      · cases h
      · split at h
        · split at h
          all_goals first | (cases h; done) | skip
          have hStep := ih _ _ h
          cases dst?
          all_goals exact hStep
        · cases h
    | callTagWord t w _ _ =>
      dsimp only at h
      split at h
      · cases h
      · split at h
        · split at h
          all_goals first | (cases h; done) | skip
          have hStep := ih _ _ h
          exact hStep
        · cases h
    | _ =>
      dsimp only at h
      cases hStmt : evalIRStmt _ ir with
      | none =>
        rw [hStmt] at h
        cases h
      | some ir1 =>
        rw [hStmt] at h
        exact (ih ir1 env h).trans (evalIRStmt_sp _ ir ir1 hStmt)

theorem mul_4096_u64 (d : Nat) :
    (4096 : UInt64) * UInt64.ofNat d = UInt64.ofNat (d * 4096) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  change (4096 * (d % 2 ^ 64)) % 2 ^ 64 = (d * 4096) % 2 ^ 64
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

theorem stackPtr_step (sp : UInt64) (d : Nat) :
    sp + 4096 * UInt64.ofNat d + 4096 = sp + 4096 * UInt64.ofNat (d + 1) := by
  rw [mul_4096_u64 d, mul_4096_u64 (d + 1)]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
  change ((sp.toNat + d * 4096 % 2 ^ 64) % 2 ^ 64 + 4096) % 2 ^ 64 =
    (sp.toNat + (d + 1) * 4096 % 2 ^ 64) % 2 ^ 64
  omega

/-- Exact stack pointer invariant at call depth `d` for every reachable IR state. -/
theorem reach_stackPtr {p ec hs x f fc d saved loc ir env}
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d := by
  induction hr with
  | entry => simp [initFuncIRState]
  | body _ _ ih => exact ih
  | plain _ he ih => exact (evalIRStmt_sp _ _ _ he).trans ih
  | syscall _ _ ih => exact (retState_stackPtr _ _ _ _).trans ih
  | callee _ _ _ _ _ ih =>
    simp only [initFuncIRState, bindParallelVals_stackPtr, ih]
    exact stackPtr_step x.initStackSp _
  | resume _ _ _ _ ih => exact (retState_stackPtr _ _ _ _).trans ih
  | calleeTagWord _ _ _ _ _ ih =>
    simp only [initFuncIRState, bindParallelVals_stackPtr, ih]
    exact stackPtr_step x.initStackSp _
  | resumeTagWord _ _ _ _ ih => exact ih
  | jump _ _ he _ _ _ ih =>
    simp only [LowerProofs.bindBlockParams, bindParallelVals_stackPtr]
    exact (evalIRProgStmts_sp _ _ _ _ _ _ _ _ he).trans ih

private def LocInFunc (f : Func) : Location → Prop
  | .block _ => True
  | .stmts ss => ∀ s ∈ ss, ∃ b ∈ f.blocks.toList, s ∈ b.stmts.toList

theorem checkFrameLayout_parts {cert p} (h : checkFrameLayout cert p = true) :
    cert.maxDepth < maxCallDepth - 1 ∧
    cert.maxFrameBytes ≤ 4096 ∧
    checkFuncLayout cert cert.entryRank p.entry = true ∧
    ∀ hf ∈ p.helpers.toList, ∃ r, lookupRank cert.helperRanks hf.labelPrefix = some r ∧
      checkFuncLayout cert r hf = true := by
  unfold checkFrameLayout at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, ?_⟩
  intro hf hMem
  have hHf := h.2 hf hMem
  cases hLook : lookupRank cert.helperRanks hf.labelPrefix with
  | none =>
    rw [hLook] at hHf
    cases hHf
  | some r =>
    rw [hLook] at hHf
    exact ⟨r, rfl, hHf⟩

theorem checkFuncLayout_call {cert r f b dst fnLabel args}
    (hFunc : checkFuncLayout cert r f = true) (hb : b ∈ f.blocks.toList)
    (hs : Stmt.call dst fnLabel args ∈ b.stmts.toList) :
    ∃ r', lookupRank cert.helperRanks fnLabel = some r' ∧ r' < r := by
  unfold checkFuncLayout at hFunc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hFunc
  have hBlock := hFunc.2 b hb
  unfold checkStmtsCalls at hBlock
  rw [List.all_eq_true] at hBlock
  have hStmt := hBlock (.call dst fnLabel args) hs
  dsimp only at hStmt
  cases hLook : lookupRank cert.helperRanks fnLabel with
  | none =>
    rw [hLook] at hStmt
    cases hStmt
  | some r' =>
    rw [hLook, decide_eq_true_eq] at hStmt
    exact ⟨r', rfl, hStmt⟩

theorem checkFuncLayout_callTagWord {cert r f b t w fnLabel args}
    (hFunc : checkFuncLayout cert r f = true) (hb : b ∈ f.blocks.toList)
    (hs : Stmt.callTagWord t w fnLabel args ∈ b.stmts.toList) :
    ∃ r', lookupRank cert.helperRanks fnLabel = some r' ∧ r' < r := by
  unfold checkFuncLayout at hFunc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hFunc
  have hBlock := hFunc.2 b hb
  unfold checkStmtsCalls at hBlock
  rw [List.all_eq_true] at hBlock
  have hStmt := hBlock (.callTagWord t w fnLabel args) hs
  dsimp only at hStmt
  cases hLook : lookupRank cert.helperRanks fnLabel with
  | none =>
    rw [hLook] at hStmt
    cases hStmt
  | some r' =>
    rw [hLook, decide_eq_true_eq] at hStmt
    exact ⟨r', rfl, hStmt⟩

private theorem reach_rank_inv {cert p ec hs x f fc d saved loc ir env}
    (hLay : checkFrameLayout cert p = true)
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    (∃ r, d + r ≤ cert.maxDepth ∧ checkFuncLayout cert r f = true) ∧ LocInFunc f loc := by
  obtain ⟨_, _, hEntry, hHelpers⟩ := checkFrameLayout_parts hLay
  have hEntryRank : cert.entryRank ≤ cert.maxDepth := by
    unfold checkFuncLayout at hEntry
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hEntry
    exact hEntry.1.1
  induction hr with
  | entry => exact ⟨⟨cert.entryRank, by omega, hEntry⟩, trivial⟩
  | body _ hb ih => exact ⟨ih.1, fun _ hs => ⟨_, List.mem_of_find?_eq_some hb, hs⟩⟩
  | plain _ _ ih => exact ⟨ih.1, fun s hs => ih.2 s (List.mem_cons_of_mem _ hs)⟩
  | syscall _ _ ih => exact ⟨ih.1, fun s hs => ih.2 s (List.mem_cons_of_mem _ hs)⟩
  | callee _ hFind _ _ _ ih =>
    obtain ⟨⟨r, hDepth, hFunc⟩, hLoc⟩ := ih
    obtain ⟨b, hbMem, hsMem⟩ := hLoc _ (List.mem_cons_self ..)
    obtain ⟨r', hLook, hLt⟩ := checkFuncLayout_call hFunc hbMem hsMem
    unfold findHelper? at hFind
    have hHfMem := List.mem_of_find?_eq_some hFind
    have hBeq := List.find?_some hFind
    have hLblEq := beq_iff_eq.mp hBeq
    obtain ⟨rH, hLookH, hFuncH⟩ := hHelpers _ hHfMem
    rw [hLblEq, hLook] at hLookH
    cases hLookH
    exact ⟨⟨r', by omega, hFuncH⟩, trivial⟩
  | calleeTagWord _ hFind _ _ _ ih =>
    obtain ⟨⟨r, hDepth, hFunc⟩, hLoc⟩ := ih
    obtain ⟨b, hbMem, hsMem⟩ := hLoc _ (List.mem_cons_self ..)
    obtain ⟨r', hLook, hLt⟩ := checkFuncLayout_callTagWord hFunc hbMem hsMem
    unfold findHelper? at hFind
    have hHfMem := List.mem_of_find?_eq_some hFind
    have hBeq := List.find?_some hFind
    have hLblEq := beq_iff_eq.mp hBeq
    obtain ⟨rH, hLookH, hFuncH⟩ := hHelpers _ hHfMem
    rw [hLblEq, hLook] at hLookH
    cases hLookH
    exact ⟨⟨r', by omega, hFuncH⟩, trivial⟩
  | resume _ _ _ _ ih | resumeTagWord _ _ _ _ ih => exact ⟨ih.1, fun s hs => ih.2 s (List.mem_cons_of_mem _ hs)⟩
  | jump _ _ _ _ _ _ ih => exact ⟨ih.1, trivial⟩

/-- Static call-graph rank certificate bounds every reachable call depth `d ≤ cert.maxDepth`. -/
theorem reach_depth_bound {cert p ec hs x f fc d saved loc ir env}
    (hLay : checkFrameLayout cert p = true)
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    d ≤ cert.maxDepth := by
  obtain ⟨⟨r, hBound, _⟩, _⟩ := reach_rank_inv hLay hr
  omega

private theorem reach_saved_inv {cert p ec hs x f fc d saved loc ir env}
    (hCert : checkCertFrames cert ec hs = true)
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    fcTotal fc ≤ cert.maxFrameBytes ∧
    ∀ fr ∈ saved, ∃ d' < d,
      fr.1 = x.initStackSp + 4096 * UInt64.ofNat d' ∧ fr.2.2 ≤ cert.maxFrameBytes := by
  unfold checkCertFrames at hCert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCert
  induction hr with
  | entry => exact ⟨hCert.1, fun _ hMem => nomatch hMem⟩
  | body _ _ ih => exact ih
  | plain _ _ ih => exact ih
  | syscall _ _ ih => exact ih
  | callee hrCaller _ _ hcMem _ ih =>
    refine ⟨hCert.2 _ hcMem, ?_⟩
    intro fr hMem
    cases hMem with
    | head => exact ⟨_, Nat.lt_succ_self _, reach_stackPtr hrCaller, ih.1⟩
    | tail _ hTail =>
      obtain ⟨d', hd', hSp, hTot⟩ := ih.2 fr hTail
      exact ⟨d', Nat.lt_succ_of_lt hd', hSp, hTot⟩
  | calleeTagWord hrCaller _ _ hcMem _ ih =>
    refine ⟨hCert.2 _ hcMem, ?_⟩
    intro fr hMem
    cases hMem with
    | head => exact ⟨_, Nat.lt_succ_self _, reach_stackPtr hrCaller, ih.1⟩
    | tail _ hTail =>
      obtain ⟨d', hd', hSp, hTot⟩ := ih.2 fr hTail
      exact ⟨d', Nat.lt_succ_of_lt hd', hSp, hTot⟩
  | resume _ _ _ _ ih | resumeTagWord _ _ _ _ ih => exact ih
  | jump _ _ _ _ _ _ ih => exact ih

/-- Nonwrapping addresses, per-function frame size bounds, backend-private containment,
    and saved-spill separation across all reachable call frames. -/
theorem reach_frame_disjoint {cert p ec hs x f fc d saved loc ir env}
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    x.initStackSp.toNat + 4096 * d < 2 ^ 64 ∧
    STACK_MEM_LO.toNat + fcTotal fc ≤ ir.stackPtr.toNat ∧
    ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat ∧
    (∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → backendPrivate a) ∧
    (∀ fr ∈ saved, ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 a) := by
  obtain ⟨hMaxD, hMaxF, _, _⟩ := checkFrameLayout_parts hLay
  have hd : d ≤ cert.maxDepth := reach_depth_bound hLay hr
  have hSp := reach_stackPtr hr
  obtain ⟨hFcTot, hSaved⟩ := reach_saved_inv hCert hr
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hNoWrap : x.initStackSp.toNat + 4096 * d < 2 ^ 64 := by omega
  have hmMod : (d * 4096) % 2 ^ 64 = d * 4096 := Nat.mod_eq_of_lt (by omega)
  have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := by
    rw [hSp, mul_4096_u64, UInt64.toNat_add, UInt64.toNat_ofNat', hmMod]
    omega
  have hIrLo : STACK_MEM_LO.toNat + fcTotal fc ≤ ir.stackPtr.toNat := by omega
  have hIrHi : ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat := by omega
  refine ⟨hNoWrap, hIrLo, hIrHi,
    fun a ha => inFrameSpill_subset_backendPrivate hIrLo hIrHi (by omega) ha, ?_⟩
  intro fr hFrMem a haCur haSaved
  obtain ⟨d', hd', hFrSp, hFrTot⟩ := hSaved fr hFrMem
  have hCurEq : ir.stackPtr = x.initStackSp + UInt64.ofNat (d * 4096) := by rw [hSp, mul_4096_u64]
  have hFrEq : fr.1 = x.initStackSp + UInt64.ofNat (d' * 4096) := by rw [hFrSp, mul_4096_u64]
  rw [hCurEq] at haCur
  rw [hFrEq] at haSaved
  have hMax64 : d < 64 := Nat.lt_of_le_of_lt hd (Nat.lt_of_lt_of_le hMaxD (Nat.sub_le _ _))
  exact inFrameSpill_disjoint_of_distinct_depth x.initStackSp d' d fr.2.1 fr.2.2
    (fcBase fc) (fcTotal fc) hd' hMax64 (by omega) (by omega) a haSaved haCur

/-- The `RuntimeAdmissibility.frame` obligation as a standalone reducible predicate. -/
abbrev FrameSafe (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
    ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d ∧
    d < maxCallDepth ∧ x.initStackSp.toNat + 4096 * d < 2 ^ 64 ∧
    STACK_MEM_LO.toNat + fcTotal fc ≤ ir.stackPtr.toNat ∧
    ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat ∧
    (∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a) ∧
    (∀ fr ∈ saved, ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 a)

/-- Universal static discharge of the `RuntimeAdmissibility.frame` obligation from a checked
    `FrameLayoutCert` and `FuncCert` frame bounds. -/
theorem frame_of_layout {cert p ec hs x}
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hPriv : ∀ a, backendPrivate a → x.privateRegion a) :
    FrameSafe p ec hs x := by
  intro f fc d saved loc ir env hr
  have hMaxD : cert.maxDepth < maxCallDepth - 1 := (checkFrameLayout_parts hLay).1
  have hd : d ≤ cert.maxDepth := reach_depth_bound hLay hr
  obtain ⟨hNW, hLo, hHi, hBP, hDisj⟩ := reach_frame_disjoint hLay hCert hSpLo hSpHi hr
  exact ⟨reach_stackPtr hr, Nat.lt_of_le_of_lt hd (Nat.lt_of_lt_of_le hMaxD (Nat.sub_le _ _)), hNW, hLo, hHi,
    fun a ha => hPriv a (hBP a ha), hDisj⟩

/-! ### 3b. Exact M9 ↔ M10 Bridge (`ExecutionContract` → `frame_of_layout`) -/

/-- Zero-gap bridge from M9's `ExecutionContract.RuntimeInputContract` to M10's `FrameSafe`:
    transfers `s.stackSp` bounds across `InputRep` directly into `frame_of_layout`. -/
theorem frameSafe_of_runtimeInputContract {cert : FrameLayoutCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {x : Input} {s : SvmState}
    (hContract : ExecutionContract.RuntimeInputContract x s)
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hPriv : ∀ a, backendPrivate a → x.privateRegion a) :
    FrameSafe p ec hs x := by
  have hSpEq : x.initStackSp = s.stackSp := hContract.inputRep.2.1
  rw [← hSpEq] at hSpLo hSpHi
  exact frame_of_layout hLay hCert hSpLo hSpHi hPriv

/-- End-to-end M9 + M10 bridge for any Agave-serialized transaction initialized at sBPF v3's
    base stack pointer `sbpfInitStackSp = STACK_MEM_LO + 4096`: simultaneously discharges
    `RuntimeInputContract` and `FrameSafe` with zero stack-pointer gap. -/
theorem contract_and_frameSafe_of_serializeTxWithCpiSp
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey)
    (cpi : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8))
    (rodataBase : UInt64)
    {cert : FrameLayoutCert} {p : Program} {ec : FuncCert} {hs : List FuncCert}
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas,
      (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap :
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 <
        2 ^ 64)
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true) :
    let s := ExecutionContract.serializeTxWithCpiSp c metas signers ix progId cpi
      ExecutionContract.sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp rodataBase backendPrivate
    ExecutionContract.RuntimeInputContract x s ∧ FrameSafe p ec hs x := by
  intro s x
  have hPrivAcc : ∀ addr : UInt64, backendPrivate addr → addr.toNat < ACC_MEM_LO.toNat := by
    intro addr hBP
    have hGap : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    exact Nat.lt_trans hBP.2 hGap
  have hContract : ExecutionContract.RuntimeInputContract x s :=
    ExecutionContract.RuntimeInputContract.of_serializeTxWithCpiSp c metas signers ix progId cpi
      ExecutionContract.sbpfInitStackSp rodataBase backendPrivate
      ExecutionContract.sbpfInitStackSp_geometry hMaxAccs hDataSmall hNoWrap hPrivAcc
  obtain ⟨hMaxD, hMaxF, _, _⟩ := checkFrameLayout_parts hLay
  have hBounds := ExecutionContract.sbpfInitStackSp_frame_bounds hMaxF hMaxD
  exact ⟨hContract, frameSafe_of_runtimeInputContract hContract hLay hCert hBounds.1 hBounds.2
    (fun _ h => h)⟩

/-! ### 4. Concrete Multi-Function Witness (Depth 2) & Cyclic Rejection -/

private def mkWitnessCert (f : Func) (totalBytes : Nat) : FuncCert :=
  let alloc : AllocResult :=
    { locs := ∅, orderedBlocks := f.blocks, totalStackBytes := totalBytes,
      spillCount := 0, usesScratch := false }
  { func := f, alloc := alloc, inCert := [], outCert := [] }

def witnessHelper2 : Func :=
  { name := "helper2", labelPrefix := "helper2", isEntry := false, params := #[],
    stackAllocBytes := 16, nextVReg := 1,
    blocks := #[{ id := 0, stmts := #[.constImm 0 42], term := .ret 0 }] }
def witnessHelper1 : Func :=
  { name := "helper1", labelPrefix := "helper1", isEntry := false, params := #[],
    stackAllocBytes := 24, nextVReg := 1,
    blocks := #[{ id := 0, stmts := #[.call (some 0) "helper2" #[]], term := .ret 0 }] }
def witnessEntry : Func :=
  { name := "entry", labelPrefix := "", isEntry := true, params := #[0],
    stackAllocBytes := 32, nextVReg := 2,
    blocks := #[{ id := 0, stmts := #[.call (some 1) "helper1" #[]], term := .ret 1 }] }
/-- Depth-2 multi-function call-graph program: `entry → helper1 → helper2`. -/
def witnessProg : Program :=
  { entry := witnessEntry, helpers := #[witnessHelper1, witnessHelper2], rodata := ByteArray.empty }
def witnessEntryCert : FuncCert := mkWitnessCert witnessEntry 48
def witnessHelper1Cert : FuncCert := mkWitnessCert witnessHelper1 40
def witnessHelper2Cert : FuncCert := mkWitnessCert witnessHelper2 32
def witnessCert : FrameLayoutCert :=
  { maxDepth := 2, maxFrameBytes := 64, entryRank := 2,
    helperRanks := [("helper1", 1), ("helper2", 0)] }
def witnessInput (mem : UInt64 → UInt8) (host : Host) : Input :=
  { ptr := ACC_MEM_LO, initMem := mem, initStackSp := STACK_MEM_LO + 4096,
    hostState := host, rodataBase := 0, privateRegion := backendPrivate }

/-- 1-line universal discharge of `RuntimeAdmissibility.frame` for `entry → helper1 → helper2`. -/
theorem witnessProg_frame (mem : UInt64 → UInt8) (host : Host) :
    FrameSafe witnessProg witnessEntryCert [witnessHelper1Cert, witnessHelper2Cert]
      (witnessInput mem host) :=
  frame_of_layout (cert := witnessCert) (by decide) (by decide)
    (show STACK_MEM_LO.toNat + 64 ≤ (STACK_MEM_LO + 4096).toNat from by decide)
    (show (STACK_MEM_LO + 4096).toNat + 4096 * 2 ≤ STACK_MEM_HI.toNat from by decide)
    (fun _ h => h)

/-- Cyclic call-graph fixture: `cycA → cycB → cycA`. -/
def cyclicHelperA : Func :=
  { name := "cycA", labelPrefix := "cycA", isEntry := false, params := #[],
    blocks := #[{ id := 0, stmts := #[.call (some 0) "cycB" #[]], term := .ret 0 }] }
def cyclicHelperB : Func :=
  { name := "cycB", labelPrefix := "cycB", isEntry := false, params := #[],
    blocks := #[{ id := 0, stmts := #[.call (some 0) "cycA" #[]], term := .ret 0 }] }
def cyclicProg : Program :=
  { entry := { name := "entry", params := #[0],
               blocks := #[{ id := 0, stmts := #[.call (some 1) "cycA" #[]], term := .ret 1 }] },
    helpers := #[cyclicHelperA, cyclicHelperB], rodata := ByteArray.empty }

/-- Concrete rejection of a cyclic call graph by `checkFrameLayout`. -/
theorem cyclicProg_rejected_concrete :
    checkFrameLayout
      { maxDepth := 4, maxFrameBytes := 64, entryRank := 3,
        helperRanks := [("cycA", 2), ("cycB", 1)] } cyclicProg = false := by
  decide

/-- A helper that calls itself by `callTagWord` is refused too: no rank fits. -/
theorem selfTagWordCall_rejected :
    checkFrameLayout
      { maxDepth := 4, maxFrameBytes := 64, entryRank := 3, helperRanks := [("cycA", 2)] }
      { cyclicProg with helpers := #[{ cyclicHelperA with
          blocks := #[{ id := 0, stmts := #[.callTagWord 0 1 "cycA" #[]], term := .retTagWord 0 1 }] }] }
      = false := by
  decide

/-- The same certificate passes where the helper calls nothing, so the self-call is what is refused. -/
theorem noSelfCall_accepted :
    checkFrameLayout
      { maxDepth := 4, maxFrameBytes := 64, entryRank := 3, helperRanks := [("cycA", 2)] }
      { cyclicProg with helpers := #[{ cyclicHelperA with
          blocks := #[{ id := 0, stmts := #[], term := .retTagWord 0 1 }] }] }
      = true := by
  decide

/-- Universal rejection: no `FrameLayoutCert` can pass `checkFrameLayout` on `cyclicProg`. -/
theorem cyclicProg_rejected_all (cert : FrameLayoutCert) :
    checkFrameLayout cert cyclicProg = false := by
  cases h : checkFrameLayout cert cyclicProg with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, _, _, hHelpers⟩ := checkFrameLayout_parts h
    obtain ⟨rA, hLookA, hFuncA⟩ := hHelpers cyclicHelperA (List.mem_cons_self ..)
    obtain ⟨rB, hLookB, hFuncB⟩ :=
      hHelpers cyclicHelperB (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨rB', hLookB', hLt1⟩ := checkFuncLayout_call hFuncA
      (b := { id := 0, stmts := #[.call (some 0) "cycB" #[]], term := .ret 0 })
      (List.mem_cons_self ..) (List.mem_cons_self ..)
    obtain ⟨rA', hLookA', hLt2⟩ := checkFuncLayout_call hFuncB
      (b := { id := 0, stmts := #[.call (some 0) "cycA" #[]], term := .ret 0 })
      (List.mem_cons_self ..) (List.mem_cons_self ..)
    have hEqA : rA' = rA := Option.some.inj (hLookA'.symm.trans hLookA)
    have hEqB : rB' = rB := Option.some.inj (hLookB'.symm.trans hLookB)
    omega

end LeanSVM.Compiler.RuntimeFrameSafety

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.RuntimeFrameSafety."
