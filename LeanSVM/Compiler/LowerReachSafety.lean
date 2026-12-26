/-
  LeanSVM.Compiler.LowerReachSafety
  Milestone M13a (`#169` / `lean-svm#73`): ABI scratch reachability and lower-private observation
  safety (`lowerPrivate_sub_observation`, `reachable_abiScratch`) backed by M10 `FrameLayoutCert`.
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Compiler.RuntimeFrameSafety
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerReachSafety

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open Proofs LowerObservation LowerProofs LowerSource LowerSemantics LowerCertificate
open LowerHelperABI LowerScratchObs LowerABIEndToEnd
open ProgramRefinement ProgramMachine ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility RuntimeFrameSafety

/-! ### 1. Frame-Slot Geometry, `frameSlotRegion` & Compiler-Scratch `lowerPrivate` -/
/-- Exact byte-level IR stack-slot region `[sp - allocBytes, sp)` for a single sBPF frame. -/
def inFrameSlot (sp : Ptr) (allocBytes : Nat) (a : Ptr) : Prop :=
  ∃ (off : Int16) (k : Nat),
    -(allocBytes : Int) ≤ off.toInt ∧ off.toInt ≤ -8 ∧ k < 8 ∧ a = sp + signExt16 off + UInt64.ofNat k
/-- Coarse frame-slot stack region covering all frame slots up to `cert.maxDepth`. -/
def frameSlotRegion (cert : FrameLayoutCert) (x : Input) (a : Ptr) : Prop :=
  ∃ d ≤ cert.maxDepth, inFrameSlot (x.initStackSp + UInt64.ofNat (4096 * d)) cert.maxFrameBytes a
theorem sp_negOff_toNat {sp : Ptr} {off : Int16} {bound : Nat}
    (hLo : STACK_MEM_LO.toNat + bound ≤ sp.toNat) (hB : bound ≤ 4096)
    (hoLo : -(bound : Int) ≤ off.toInt) (hoHi : off.toInt ≤ -8) :
    (sp + signExt16 off).toNat = sp.toNat - (-off.toInt).toNat := by
  have hSE : (signExt16 off).toNat = 2 ^ 64 - (-off.toInt).toNat := by
    rw [signExt16_ofInt]
    change (off.toInt % (2 ^ 64 : Int)).toNat % 2 ^ 64 = 2 ^ 64 - (-off.toInt).toNat
    rw [show off.toInt % (2 ^ 64 : Int) = off.toInt + (2 ^ 64 : Int) from by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]]
    omega
  let d := (-off.toInt).toNat
  have : sp.toNat < 2 ^ 64 := sp.toNat_lt
  rw [UInt64.toNat_add, hSE]
  change (sp.toNat + (2 ^ 64 - d)) % 2 ^ 64 = sp.toNat - d
  rw [show sp.toNat + (2 ^ 64 - d) = (sp.toNat - d) + 2 ^ 64 from by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
private theorem sp_negOff_byte_toNat {sp : Ptr} {off : Int16} {k bound : Nat}
    (hLo : STACK_MEM_LO.toNat + bound ≤ sp.toNat) (hB : bound ≤ 4096)
    (hoLo : -(bound : Int) ≤ off.toInt) (hoHi : off.toInt ≤ -8) (hk : k < 8) :
    (sp + signExt16 off + UInt64.ofNat k).toNat = sp.toNat - (-off.toInt).toNat + k := by
  have hMid := sp_negOff_toNat hLo hB hoLo hoHi
  have hSpLt : sp.toNat < 2 ^ 64 := sp.toNat_lt
  have hkMod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hMid, UInt64.toNat_ofNat', hkMod]
  exact Nat.mod_eq_of_lt (by omega)
theorem mul_4096_eq (d : Nat) :
    (4096 : UInt64) * UInt64.ofNat d = UInt64.ofNat (4096 * d) := by
  rw [mul_4096_u64, Nat.mul_comm]
private theorem sp_step_4096 (sp0 : Ptr) (d : Nat) :
    sp0 + UInt64.ofNat (4096 * d) + 4096 = sp0 + UInt64.ofNat (4096 * (d + 1)) :=
  UInt64.toNat_inj.mp (by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    change ((sp0.toNat + 4096 * d % 2 ^ 64) % 2 ^ 64 + 4096) % 2 ^ 64 =
      (sp0.toNat + 4096 * (d + 1) % 2 ^ 64) % 2 ^ 64
    omega)
theorem frame_sp_toNat {x : Input} {cert : FrameLayoutCert} {d : Nat}
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat) (hd : d ≤ cert.maxDepth) :
    (x.initStackSp + UInt64.ofNat (4096 * d)).toNat = x.initStackSp.toNat + 4096 * d := by
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hmMod : (4096 * d) % 2 ^ 64 = 4096 * d := Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', hmMod]
  exact Nat.mod_eq_of_lt (by omega)
/-- Any byte in `[sp - allocBytes, sp)` belongs to `inFrameSlot sp allocBytes`. -/
theorem inFrameSlot_bounds {sp : Ptr} {allocBytes : Nat} {a : Ptr}
    (hLo : STACK_MEM_LO.toNat + allocBytes ≤ sp.toNat) (hMax : allocBytes ≤ 4096)
    (hSlot : inFrameSlot sp allocBytes a) : sp.toNat - allocBytes ≤ a.toNat ∧ a.toNat < sp.toNat := by
  obtain ⟨off, k, hoLo, hoHi, hk, rfl⟩ := hSlot
  have := sp_negOff_byte_toNat hLo hMax hoLo hoHi hk
  omega
theorem inFrameSlot_of_bounds {sp : Ptr} {allocBytes : Nat} {p : Ptr}
    (hGe8 : 8 ≤ allocBytes) (hMax : allocBytes ≤ 4096) (hLo : STACK_MEM_LO.toNat + allocBytes ≤ sp.toNat)
    (hpLo : sp.toNat - allocBytes ≤ p.toNat) (hpHi : p.toNat < sp.toNat) : inFrameSlot sp allocBytes p := by
  let dist := sp.toNat - p.toNat
  by_cases hDist : 8 ≤ dist
  · let off : Int16 := Int16.ofInt (-(dist : Int))
    have : off.toInt = -(dist : Int) := by
      rw [Int16.toInt_ofInt]
      have : (Int16.size : Int) = 65536 := by decide
      exact Int.bmod_eq_of_le (by omega) (by omega)
    refine ⟨off, 0, by omega, by omega, by decide, UInt64.toNat_inj.mp ?_⟩
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, sp_negOff_toNat hLo hMax (by omega) (by omega)]
    omega
  · let k := 8 - dist
    have : ((-8 : Int16)).toInt = -8 := by decide
    refine ⟨(-8 : Int16), k, by omega, by omega, by omega, UInt64.toNat_inj.mp ?_⟩
    have : sp.toNat < 2 ^ 64 := sp.toNat_lt
    rw [UInt64.toNat_add, sp_negOff_toNat (off := (-8 : Int16)) hLo hMax (by omega) (by omega),
      UInt64.toNat_ofNat', show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
/-- Every byte in `inFrameSpill sp base total` lies in `[sp - total, sp - base)`. -/
theorem inFrameSpill_bounds {sp : Ptr} {base total : Nat} {a : Ptr}
    (hLo : STACK_MEM_LO.toNat + total ≤ sp.toNat) (hTot : total ≤ 4096)
    (hSpill : inFrameSpill sp base total a) :
    sp.toNat - total ≤ a.toNat ∧ a.toNat < sp.toNat - base := by
  obtain ⟨off, k, hoLo, hoHi, hk, rfl⟩ := hSpill
  have := sp_negOff_byte_toNat hLo hTot hoLo (by omega) hk
  omega
/-- Frame slots `[sp - allocBytes, sp)` are disjoint from own-frame backend spills. -/
theorem inFrameSlot_disjoint_own_spill {sp : Ptr} {allocBytes base total : Nat} {a : Ptr}
    (hLo : STACK_MEM_LO.toNat + total ≤ sp.toNat) (hAlloc : allocBytes ≤ base)
    (hBase : base ≤ total) (hTot : total ≤ 4096) (hSlot : inFrameSlot sp allocBytes a) :
    ¬ inFrameSpill sp base total a := fun hSpill => by
  have := inFrameSlot_bounds (by omega) (by omega) hSlot
  have := inFrameSpill_bounds hLo hTot hSpill
  omega
/-- M13a core theorem 1 (`frameSlotRegion_sub_observation`):
    Frame-slot stack regions lie strictly inside M10's `backendPrivate` stack region,
    disjoint from observable account/input memory (`ACC_MEM_LO`), preserve exact account-memory
    observations under `ObsEqOutside`, and never alias active caller frames. -/
theorem frameSlotRegion_sub_observation {cert : FrameLayoutCert} {x : Input}
    (hMaxF : cert.maxFrameBytes ≤ 4096)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat) :
    (∀ a, frameSlotRegion cert x a → backendPrivate a) ∧
    (∀ a, frameSlotRegion cert x a → a.toNat < ACC_MEM_LO.toNat) ∧
    (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ frameSlotRegion cert x a) ∧
    (∀ {y z : Output}, ObsEqOutside (frameSlotRegion cert) x y z →
      ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → y.finalMem a = z.finalMem a) ∧
    (∀ {d' d alloc alloc' base' total'}, d' < d → d ≤ cert.maxDepth →
      alloc ≤ cert.maxFrameBytes → alloc' ≤ cert.maxFrameBytes → total' ≤ cert.maxFrameBytes →
      ∀ a, inFrameSlot (x.initStackSp + UInt64.ofNat (4096 * d)) alloc a →
        ¬ inFrameSlot (x.initStackSp + UInt64.ofNat (4096 * d')) alloc' a ∧
        ¬ inFrameSpill (x.initStackSp + UInt64.ofNat (4096 * d')) base' total' a) := by
  have hSub : ∀ a, frameSlotRegion cert x a → backendPrivate a := fun a ⟨d, hd, hSlot⟩ => by
    have := frame_sp_toNat hSpHi hd
    have := inFrameSlot_bounds (by omega) hMaxF hSlot
    exact ⟨by omega, by omega⟩
  have hAcc : ∀ a, frameSlotRegion cert x a → a.toNat < ACC_MEM_LO.toNat := fun a ha => by
    have := (hSub a ha).2
    have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    omega
  have hVis : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ frameSlotRegion cert x a :=
    fun a hGe ha => backendPrivate_account_visible a hGe (hSub a ha)
  refine ⟨hSub, hAcc, hVis, fun hObs a hGe => hObs.2.2 a (hVis a hGe), ?_⟩
  intro d' d alloc alloc' base' total' hd' hd hA hA' hT' a hSlot
  have := frame_sp_toNat hSpHi hd
  have := frame_sp_toNat hSpHi (Nat.le_of_lt (Nat.lt_of_lt_of_le hd' hd))
  have := inFrameSlot_bounds (by omega) (by omega) hSlot
  exact ⟨fun h => by have := inFrameSlot_bounds (by omega) (by omega) h
                     omega,
         fun h => by have := inFrameSpill_bounds (by omega) (by omega) h
                     omega⟩

/-! ### 2. Static Layout & `reachable_abiScratch` (IR Reachability + Mono `ABIScratch`) -/

private theorem checkFuncLayout_bounds {cert : FrameLayoutCert} {r : Nat} {f : Func}
    (h : checkFuncLayout cert r f = true) :
    r ≤ cert.maxDepth ∧ f.stackAllocBytes ≤ cert.maxFrameBytes := by
  simp only [checkFuncLayout, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1
private theorem signExt16_shift_4096 (off0 : Int16) (hLo : -(4096 : Int) ≤ off0.toInt)
    (hHi : off0.toInt ≤ -8) :
    signExt16 (Int16.ofInt (4096 + off0.toInt)) = (4096 : UInt64) + signExt16 off0 := by
  rw [signExt16_ofInt, signExt16_ofInt]
  have hSz : (Int16.size : Int) = 65536 := by decide
  have hExact : (Int16.ofInt (4096 + off0.toInt)).toInt = 4096 + off0.toInt := by
    rw [Int16.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hExact, UInt64.ofInt_add]
  rfl
private theorem bufferOffsets_bounds {cert : FrameLayoutCert} {ctx : LowerCtx} {n : LowerNode}
    {call : CallSyntax} {off : Int16} (hLay : checkFrameLayout cert ctx.target = true)
    (hb : bufferSafe ctx n call = true) (hoff : off ∈ bufferOffsets call) :
    -(cert.maxFrameBytes : Int) ≤ off.toInt ∧ off.toInt ≤ -8 := by
  obtain ⟨_, _, hEntry, hHelpers⟩ := checkFrameLayout_parts hLay
  unfold bufferSafe at hb
  cases hf : n.irLoc.func? ctx.target with
  | none => simp [hf] at hb
  | some f =>
    cases hp : call.pack with
    | none => simp [bufferOffsets, hp] at hoff
    | some pk =>
      simp only [hf, hp, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
      have hSlot := hb.2 off hoff
      unfold slotInFrame at hSlot
      have hAlloc : f.stackAllocBytes ≤ cert.maxFrameBytes := by
        unfold IRLoc.func? at hf
        cases hLbl : n.irLoc.helperLabel? with
        | none =>
          simp only [hLbl, Option.some.injEq] at hf
          exact hf ▸ (checkFuncLayout_bounds hEntry).2
        | some lbl =>
          rw [hLbl] at hf
          unfold findHelper? at hf
          exact (checkFuncLayout_bounds (hHelpers f (List.mem_of_find?_eq_some hf)).choose_spec.2).2
      have : -(f.stackAllocBytes : Int) ≤ off.toInt := hSlot.2.1
      exact ⟨by omega, by omega⟩
private theorem bufferOffsets_inFrameSlot {cert : FrameLayoutCert} {ctx : LowerCtx} {n : LowerNode}
    {call : CallSyntax} {off : Int16} (hLay : checkFrameLayout cert ctx.target = true)
    (hb : bufferSafe ctx n call = true) (hoff : off ∈ bufferOffsets call)
    (sp : Ptr) (i : Nat) (hi : i < 8) :
    inFrameSlot sp cert.maxFrameBytes (sp + signExt16 off + UInt64.ofNat i) :=
  let ⟨h1, h2⟩ := bufferOffsets_bounds hLay hb hoff
  ⟨off, i, h1, h2, hi, rfl⟩
private theorem zeroReservations_inFrameSlot {cert : FrameLayoutCert} {ctx : LowerCtx}
    {lbl : String} {off : Int16} (hLay : checkFrameLayout cert ctx.target = true)
    (hoff : off ∈ zeroReservations ctx lbl) (sp : Ptr) (i : Nat) (hi : i < 8) :
    inFrameSlot (sp + 4096) cert.maxFrameBytes (sp + signExt16 off + UInt64.ofNat i) := by
  obtain ⟨_, _, _, hHelpers⟩ := checkFrameLayout_parts hLay
  unfold zeroReservations at hoff
  cases hf : findHelper? ctx.target.helpers.toList lbl with
  | none => simp [hf] at hoff
  | some hfFunc =>
    cases hb : findBlock? hfFunc.blocks.toList 0 with
    | none => simp [hf, hb] at hoff
    | some blk =>
      cases hz : zeroPrefix? hfFunc blk.stmts.toList with
      | none => simp [hf, hb, hz] at hoff
      | some offsets =>
        simp only [hf, hb, hz, Bind.bind, Option.bind, Option.getD_some, List.mem_map] at hoff
        obtain ⟨off0, hMem0, rfl⟩ := hoff
        have hZero := (zeroPrefix_shape hz).2 off0 hMem0
        unfold zeroSlot at hZero
        unfold findHelper? at hf
        have := (checkFuncLayout_bounds (hHelpers hfFunc (List.mem_of_find?_eq_some hf)).choose_spec.2).2
        have : -(hfFunc.stackAllocBytes : Int) ≤ off0.toInt := hZero.2.1
        have hShift := signExt16_shift_4096 off0 hZero.2.2.1 (by omega)
        exact ⟨off0, i, by omega, by omega, hi, by simp only [hShift, UInt64.add_assoc]⟩
private theorem callSyntax_has_call_stmt {ctx : LowerCtx} {n : LowerNode} {call : CallSyntax}
    (hc : callSyntax? ctx n = some call) :
    ∃ f b, n.irLoc.func? ctx.target = some f ∧ b ∈ f.blocks.toList ∧
      call.stmt ∈ b.stmts.toList := by
  unfold callSyntax? at hc
  cases hf : n.irLoc.func? ctx.target with
  | none => simp [hf] at hc
  | some f =>
    cases hb : findBlock? f.blocks.toList n.irLoc.blockId with
    | none => simp [hf, hb] at hc
    | some b =>
      simp only [hf, hb, Bind.bind, Option.bind] at hc
      have hbMem := List.mem_of_find?_eq_some hb
      split at hc
      next dst lbl args rest hDrop =>
        cases hc
        exact ⟨f, b, rfl, hbMem, List.mem_of_mem_drop (hDrop.symm ▸ List.mem_cons_self)⟩
      next t w lbl args rest hDrop =>
        cases hc
        exact ⟨f, b, rfl, hbMem, List.mem_of_mem_drop (hDrop.symm ▸ List.mem_cons_self)⟩
      next ptr base rest hDrop =>
        cases hs : storesCall? rest with
        | none => simp [hs] at hc
        | some pair =>
          simp only [hs, Pure.pure, Option.some.injEq] at hc
          subst call
          obtain ⟨_, _, hRest⟩ := storesCall_shape hs
          exact ⟨f, b, rfl, hbMem, List.mem_of_mem_drop (hDrop.symm ▸
            List.mem_cons_of_mem _ (hRest.symm ▸ List.mem_append_right _ List.mem_cons_self))⟩
      next => contradiction
private def LocInFunc (f : Func) : Location → Prop
  | .block _ => True
  | .stmts ss => ∀ s ∈ ss, ∃ b ∈ f.blocks.toList, s ∈ b.stmts.toList
private theorem reach_rank_and_saved {cert : FrameLayoutCert} {p : Program} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} {f : Func} {fc : FuncCert} {d : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location} {ir : IRState} {env : Host}
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true)
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    (∃ r, d + r ≤ cert.maxDepth ∧ checkFuncLayout cert r f = true) ∧ LocInFunc f loc ∧
    fcTotal fc ≤ cert.maxFrameBytes ∧ (∀ fr ∈ saved, ∃ d' < d,
      fr.1 = x.initStackSp + UInt64.ofNat (4096 * d') ∧ fr.2.2 ≤ cert.maxFrameBytes) := by
  obtain ⟨_, _, hEntry, hHelpers⟩ := checkFrameLayout_parts hLay
  have hER := (checkFuncLayout_bounds hEntry).1
  simp only [checkCertFrames, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCert
  induction hr with
  | entry => exact ⟨⟨cert.entryRank, by omega, hEntry⟩, trivial, hCert.1, fun _ hM => nomatch hM⟩
  | body _ hb ih => exact ⟨ih.1, fun _ hs => ⟨_, List.mem_of_find?_eq_some hb, hs⟩, ih.2.2⟩
  | plain _ _ ih => exact ⟨ih.1, fun s hs => ih.2.1 s (List.mem_cons_of_mem _ hs), ih.2.2⟩
  | syscall _ _ ih => exact ⟨ih.1, fun s hs => ih.2.1 s (List.mem_cons_of_mem _ hs), ih.2.2⟩
  | callee hrCaller hFind _ hcMem _ ih =>
    obtain ⟨⟨r, hDepth, hFunc⟩, hLoc, hFcTot, hSaved⟩ := ih
    obtain ⟨b, hbMem, hsMem⟩ := hLoc _ List.mem_cons_self
    obtain ⟨r', hLook, hLt⟩ := checkFuncLayout_call hFunc hbMem hsMem
    unfold findHelper? at hFind
    have hBeq := List.find?_some hFind
    obtain ⟨rH, hLookH, hFuncH⟩ := hHelpers _ (List.mem_of_find?_eq_some hFind)
    rw [beq_iff_eq.mp hBeq, hLook] at hLookH
    cases hLookH
    refine ⟨⟨r', by omega, hFuncH⟩, trivial, hCert.2 _ hcMem, fun fr hMem => ?_⟩
    cases hMem with
    | head => exact ⟨_, Nat.lt_succ_self _, by rw [reach_stackPtr hrCaller, mul_4096_eq], hFcTot⟩
    | tail _ hTail =>
      obtain ⟨d', hd', hSp, hTot⟩ := hSaved fr hTail
      exact ⟨d', Nat.lt_succ_of_lt hd', hSp, hTot⟩
  | calleeTagWord hrCaller hFind _ hcMem _ ih =>
    obtain ⟨⟨r, hDepth, hFunc⟩, hLoc, hFcTot, hSaved⟩ := ih
    obtain ⟨b, hbMem, hsMem⟩ := hLoc _ List.mem_cons_self
    obtain ⟨r', hLook, hLt⟩ := checkFuncLayout_callTagWord hFunc hbMem hsMem
    unfold findHelper? at hFind
    have hBeq := List.find?_some hFind
    obtain ⟨rH, hLookH, hFuncH⟩ := hHelpers _ (List.mem_of_find?_eq_some hFind)
    rw [beq_iff_eq.mp hBeq, hLook] at hLookH
    cases hLookH
    refine ⟨⟨r', by omega, hFuncH⟩, trivial, hCert.2 _ hcMem, fun fr hMem => ?_⟩
    cases hMem with
    | head => exact ⟨_, Nat.lt_succ_self _, by rw [reach_stackPtr hrCaller, mul_4096_eq], hFcTot⟩
    | tail _ hTail =>
      obtain ⟨d', hd', hSp, hTot⟩ := hSaved fr hTail
      exact ⟨d', Nat.lt_succ_of_lt hd', hSp, hTot⟩
  | resume _ _ _ _ ih | resumeTagWord _ _ _ _ ih =>
    exact ⟨ih.1, fun s hs => ih.2.1 s (List.mem_cons_of_mem _ hs), ih.2.2⟩
  | jump _ _ _ _ _ _ ih => exact ⟨ih.1, trivial, ih.2.2⟩

/-- Compiler-reserved ABI call-packing and callee-zero scratch slots across certificate nodes. -/
def abiScratchPrivate (ctx : LowerCtx) (x : Input) (a : Ptr) : Prop :=
  ∃ n ∈ ctx.cert.nodes.toList, ∃ d call m off,
    callSyntax? ctx n = some call ∧ siteMode? ctx n = some m ∧
    bufferSafe ctx n call = true ∧ n.callDepth? = some d ∧
    off ∈ reservedOffsets call ∧
    ∃ i < 8, a = (x.initStackSp + UInt64.ofNat (4096 * d)) + signExt16 off + UInt64.ofNat i
/-- Statically assigned IR displaced 40-byte clock buffers across certificate nodes. -/
def irClockPrivate (ctx : LowerCtx) (x : Input) (a : Ptr) : Prop :=
  ∃ n ∈ ctx.cert.nodes.toList, ∃ d off,
    n.callDepth? = some d ∧ LowerCursorDisplaced.displacedClockOff? ctx n = some off ∧
    inSpan ((x.initStackSp + UInt64.ofNat (4096 * d)) + signExt16 off) 40 a
/-- Source-level bump-allocated 40-byte clock buffers at reachable displaced-clock nodes. -/
def srcClockPrivate (ctx : LowerCtx) (x : Input) (a : Ptr) : Prop :=
  ∃ code env k mc n off,
    MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) (.running code env k mc) ∧
    n ∈ ctx.cert.nodes.toList ∧ n.srcCode = code ∧
    LowerCursorDisplaced.displacedClockOff? ctx n = some off ∧
    inSpan (mc.host.stackSp - 40) 40 a
/-- Compiler-owned scratch privacy region (ABI scratch + displaced clock buffers ONLY,
    excluding user `rawStackAlloc` buffers). -/
def lowerPrivate (ctx : LowerCtx) (x : Input) (a : Ptr) : Prop :=
  abiScratchPrivate ctx x a ∨ irClockPrivate ctx x a ∨ srcClockPrivate ctx x a
/-- M13a core theorem 2 (`reachable_abiScratch`):
    For any reachable IR state under a statically checked `FrameLayoutCert` and `FuncCert` bounds,
    every reserved ABI scratch word at a call site in the active function is private in both
    compiler-scratch `lowerPrivate ctx x` and `x.privateRegion`, lies strictly below `ACC_MEM_LO`,
    and never aliases any active caller frame's spill or slot region. -/
theorem reachable_abiScratch {cert : FrameLayoutCert} {ctx : LowerCtx} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} {f : Func} {fc : FuncCert} {d : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location} {ir : IRState} {env : Host}
    (hLay : checkFrameLayout cert ctx.target = true) (hCert : checkCertFrames cert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hPriv : ∀ a, backendPrivate a → x.privateRegion a)
    (hr : Reach ctx.target ec hs x f fc d saved loc ir env)
    {n : LowerNode} {call : CallSyntax} {m : Mode} {off : Int16}
    (hn : n ∈ ctx.cert.nodes.toList) (hd : n.callDepth? = some d)
    (hFn : n.irLoc.func? ctx.target = some f) (hc : callSyntax? ctx n = some call)
    (hm : siteMode? ctx n = some m) (hb : bufferSafe ctx n call = true)
    (hoff : off ∈ reservedOffsets call) :
    PrivateWord { x with privateRegion := lowerPrivate ctx x } ir.stackPtr off ∧
    PrivateWord x ir.stackPtr off ∧
    (∀ i < 8, (ir.stackPtr + signExt16 off + UInt64.ofNat i).toNat < ACC_MEM_LO.toNat) ∧
    (∀ fr ∈ saved, ∀ i < 8,
      ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 (ir.stackPtr + signExt16 off + UInt64.ofNat i) ∧
      ¬ inFrameSlot fr.1 cert.maxFrameBytes (ir.stackPtr + signExt16 off + UInt64.ofNat i)) := by
  have hMaxF : cert.maxFrameBytes ≤ 4096 := (checkFrameLayout_parts hLay).2.1
  obtain ⟨⟨r, hDR, hFunc⟩, _, _, hSaved⟩ := reach_rank_and_saved hLay hCert hr
  have hSp : ir.stackPtr = x.initStackSp + UInt64.ofNat (4096 * d) := by rw [reach_stackPtr hr, mul_4096_eq]
  have hObs := frameSlotRegion_sub_observation hMaxF hSpLo hSpHi
  obtain ⟨f', b, hFn', hbMem, hCallStmt⟩ := callSyntax_has_call_stmt hc
  rw [hFn] at hFn'
  cases hFn'
  obtain ⟨_, _, hLt⟩ : ∃ r', lookupRank cert.helperRanks call.label = some r' ∧ r' < r := by
    cases hres : call.result with
    | word dst => exact checkFuncLayout_call hFunc hbMem (by simpa only [CallSyntax.stmt, hres] using hCallStmt)
    | tagWord t w =>
      exact checkFuncLayout_callTagWord hFunc hbMem (by simpa only [CallSyntax.stmt, hres] using hCallStmt)
  have hSlotAt : ∃ dSlot, d ≤ dSlot ∧ dSlot ≤ cert.maxDepth ∧ ∀ i < 8,
      inFrameSlot (x.initStackSp + UInt64.ofNat (4096 * dSlot)) cert.maxFrameBytes
        (ir.stackPtr + signExt16 off + UInt64.ofNat i) := by
    rcases List.mem_append.mp hoff with hBuf | hZero
    · exact ⟨d, Nat.le_refl d, by omega, fun i hi => hSp ▸ bufferOffsets_inFrameSlot hLay hb hBuf _ i hi⟩
    · rw [callSyntax_zeros hc] at hZero
      exact ⟨d + 1, Nat.le_succ d, by omega, fun i hi => by
        rw [hSp, ← sp_step_4096]
        exact zeroReservations_inFrameSlot hLay hZero _ i hi⟩
  obtain ⟨dSlot, hLeSlot, hSlotMax, hInSlot⟩ := hSlotAt
  have hLP : PrivateWord { x with privateRegion := lowerPrivate ctx x } ir.stackPtr off :=
    fun i hi => Or.inl ⟨n, hn, d, call, m, off, hc, hm, hb, hd, hoff, i, hi, by rw [hSp]⟩
  refine ⟨hLP, fun i hi => hPriv _ (hObs.1 _ ⟨dSlot, hSlotMax, hInSlot i hi⟩),
    fun i hi => hObs.2.1 _ ⟨dSlot, hSlotMax, hInSlot i hi⟩, fun fr hFr i hi => ?_⟩
  obtain ⟨d', hd', hFrSp, hFrTot⟩ := hSaved fr hFr
  rw [hFrSp]
  have hDisj := hObs.2.2.2.2 (base' := fr.2.1) (Nat.lt_of_lt_of_le hd' hLeSlot) hSlotMax
    (Nat.le_refl _) (Nat.le_refl _) hFrTot _ (hInSlot i hi)
  exact ⟨hDisj.2, hDisj.1⟩

/-- Computable checker verifying that call sites with ABI scratch carry static `callDepth?`. -/
def checkCertCallDepths (cert : FrameLayoutCert) (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n =>
    match callSyntax? ctx n, siteMode? ctx n with
    | some call, some _ =>
      if (reservedOffsets call).isEmpty then true
      else match n.callDepth? with
        | some d => decide (if call.zeros.isEmpty then d ≤ cert.maxDepth else d + 1 ≤ cert.maxDepth)
        | none => false
    | _, _ => true

/-- Every ABI call-packing or callee-zero byte lies in `frameSlotRegion cert x`. -/
theorem abiScratchPrivate_sub_frameSlotRegion {cert : FrameLayoutCert} {ctx : LowerCtx} {x : Input}
    (hLay : checkFrameLayout cert ctx.target = true) (hD : checkCertCallDepths cert ctx = true) :
    ∀ a, abiScratchPrivate ctx x a → frameSlotRegion cert x a := by
  intro a ⟨n, hn, depth, call, m, off, hc, hm, hb, hCD, hoff, i, hi, hEq⟩
  subst hEq
  have hNode := List.all_eq_true.mp hD n hn
  have hNE : (reservedOffsets call).isEmpty = false := by
    cases hEq : reservedOffsets call with
    | nil => simp [hEq] at hoff
    | cons _ _ => rfl
  simp only [hc, hm, hNE, hCD, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hNode
  rcases List.mem_append.mp hoff with hBuf | hZero
  · cases hZ : call.zeros.isEmpty with
    | true => exact ⟨depth, by simpa [hZ] using hNode, bufferOffsets_inFrameSlot hLay hb hBuf _ i hi⟩
    | false =>
      have : depth + 1 ≤ cert.maxDepth := by simpa [hZ] using hNode
      exact ⟨depth, by omega, bufferOffsets_inFrameSlot hLay hb hBuf _ i hi⟩
  · have hZNE : call.zeros.isEmpty = false := by
      cases hZ : call.zeros with
      | nil => simp [hZ] at hZero
      | cons _ _ => rfl
    simp only [hZNE, Bool.false_eq_true, ↓reduceIte] at hNode
    rw [callSyntax_zeros hc] at hZero
    exact ⟨depth + 1, hNode, by
      rw [← sp_step_4096]
      exact zeroReservations_inFrameSlot hLay hZero _ i hi⟩

/-- Frame-0 byte-interval classification for `abiScratchPrivate`: every byte either lies at
    `≥ x.initStackSp.toNat` (frames `d ≥ 1` or callee zeros) or inside a node's frame-0 `bufferOffsets` span. -/
theorem abiScratchPrivate_cases {cert : FrameLayoutCert} {ctx : LowerCtx} {x : Input}
    (hLay : checkFrameLayout cert ctx.target = true) (hD : checkCertCallDepths cert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    {a : Ptr} (ha : abiScratchPrivate ctx x a) :
    x.initStackSp.toNat ≤ a.toNat ∨
    ∃ n ∈ ctx.cert.nodes.toList, ∃ call m off,
      n.callDepth? = some 0 ∧ callSyntax? ctx n = some call ∧ siteMode? ctx n = some m ∧
      bufferSafe ctx n call = true ∧ off ∈ bufferOffsets call ∧
      let sLo := (-off.toInt).toNat
      8 ≤ sLo ∧ sLo ≤ cert.maxFrameBytes ∧
      x.initStackSp.toNat - sLo ≤ a.toNat ∧ a.toNat < x.initStackSp.toNat - (sLo - 8) := by
  have hMaxF : cert.maxFrameBytes ≤ 4096 := (checkFrameLayout_parts hLay).2.1
  obtain ⟨n, hn, depth, call, m, off, hc, hm, hb, hCD, hoff, i, hi, hEq⟩ := ha
  subst hEq
  have hNode := List.all_eq_true.mp hD n hn
  have hNE : (reservedOffsets call).isEmpty = false := by
    cases hEq : reservedOffsets call with
    | nil => simp [hEq] at hoff
    | cons _ _ => rfl
  simp only [hc, hm, hNE, hCD, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hNode
  rcases List.mem_append.mp hoff with hBuf | hZero
  · obtain ⟨hoLo, hoHi⟩ := bufferOffsets_bounds hLay hb hBuf
    cases depth with
    | zero =>
      have hZeroSp : x.initStackSp + UInt64.ofNat (4096 * 0) = x.initStackSp := by
        simp [UInt64.add_zero]
      rw [hZeroSp]
      have hBnd := sp_negOff_byte_toNat hSpLo hMaxF hoLo hoHi hi
      exact Or.inr ⟨n, hn, call, m, off, hCD, hc, hm, hb, hBuf, by omega, by omega,
        by omega, by omega⟩
    | succ d' =>
      have hDLe : d' + 1 ≤ cert.maxDepth := by
        cases hZ : call.zeros.isEmpty
        · simp only [hZ, ↓reduceIte, Bool.false_eq_true] at hNode
          omega
        · simp only [hZ, ↓reduceIte] at hNode
          exact hNode
      have hR10 := frame_sp_toNat hSpHi hDLe
      have hSlot := inFrameSlot_bounds (sp := x.initStackSp + UInt64.ofNat (4096 * (d' + 1)))
        (by omega) hMaxF (bufferOffsets_inFrameSlot hLay hb hBuf _ i hi)
      exact Or.inl (by omega)
  · have hZNE : call.zeros.isEmpty = false := by
      cases hZ : call.zeros with
      | nil => simp [hZ] at hZero
      | cons _ _ => rfl
    simp only [hZNE, Bool.false_eq_true, ↓reduceIte] at hNode
    rw [callSyntax_zeros hc] at hZero
    have hR10 := frame_sp_toNat hSpHi hNode
    have hIn : inFrameSlot (x.initStackSp + UInt64.ofNat (4096 * (depth + 1))) cert.maxFrameBytes
        (x.initStackSp + UInt64.ofNat (4096 * depth) + signExt16 off + UInt64.ofNat i) := by
      rw [← sp_step_4096]
      exact zeroReservations_inFrameSlot hLay hZero _ i hi
    have hSlot := inFrameSlot_bounds (by omega) hMaxF hIn
    exact Or.inl (by omega)

/-- Every static IR displaced-clock byte lies in `frameSlotRegion cert x`. -/
theorem irClockPrivate_sub_frameSlotRegion {cert : FrameLayoutCert} {ctx : LowerCtx} {x : Input}
    (hMax8 : 8 ≤ cert.maxFrameBytes) (hMaxF : cert.maxFrameBytes ≤ 4096)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hNodes : ∀ n ∈ ctx.cert.nodes.toList, ∀ off,
      LowerCursorDisplaced.displacedClockOff? ctx n = some off →
      ∃ d, n.callDepth? = some d ∧ d ≤ cert.maxDepth ∧
        -(cert.maxFrameBytes : Int) ≤ off.toInt ∧ off.toInt + 40 ≤ 0) :
    ∀ a, irClockPrivate ctx x a → frameSlotRegion cert x a := by
  intro a ⟨n, hn, d, off, hd, hoff, haLo, haHi⟩
  obtain ⟨d', hd', hdLe, hOffLo, hOffHi⟩ := hNodes n hn off hoff
  cases Option.some.inj (hd.symm.trans hd')
  have hR10 := frame_sp_toNat hSpHi hdLe
  have hB := sp_negOff_toNat (sp := x.initStackSp + UInt64.ofNat (4096 * d)) (bound := cert.maxFrameBytes)
    (by omega) hMaxF hOffLo (by omega)
  have h40 : (40 : UInt64).toNat = 40 := by decide
  exact ⟨d, hdLe, inFrameSlot_of_bounds hMax8 hMaxF (by omega) (by omega) (by omega)⟩

/-- Frame-0 byte-interval classification for `irClockPrivate`: every byte either lies at
    `≥ x.initStackSp.toNat` (`d ≥ 1`) or inside a node's frame-0 displaced clock span. -/
theorem irClockPrivate_cases {cert : FrameLayoutCert} {ctx : LowerCtx} {x : Input}
    (hMaxF : cert.maxFrameBytes ≤ 4096)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hNodes : ∀ n ∈ ctx.cert.nodes.toList, ∀ off,
      LowerCursorDisplaced.displacedClockOff? ctx n = some off →
      ∃ d, n.callDepth? = some d ∧ d ≤ cert.maxDepth ∧
        -(cert.maxFrameBytes : Int) ≤ off.toInt ∧ off.toInt + 40 ≤ 0)
    {a : Ptr} (ha : irClockPrivate ctx x a) :
    x.initStackSp.toNat ≤ a.toNat ∨
    ∃ n ∈ ctx.cert.nodes.toList, ∃ off,
      n.callDepth? = some 0 ∧ LowerCursorDisplaced.displacedClockOff? ctx n = some off ∧
      let cLo := (-off.toInt).toNat
      40 ≤ cLo ∧ cLo ≤ cert.maxFrameBytes ∧
      x.initStackSp.toNat - cLo ≤ a.toNat ∧ a.toNat < x.initStackSp.toNat - (cLo - 40) := by
  obtain ⟨n, hn, d, off, hd, hoff, haLo, haHi⟩ := ha
  obtain ⟨d', hd', hdLe, hOffLo, hOffHi⟩ := hNodes n hn off hoff
  cases Option.some.inj (hd.symm.trans hd')
  have hR10 := frame_sp_toNat hSpHi hdLe
  have hB := sp_negOff_toNat (sp := x.initStackSp + UInt64.ofNat (4096 * d)) (bound := cert.maxFrameBytes)
    (by omega) hMaxF hOffLo (by omega)
  have h40 : (40 : UInt64).toNat = 40 := by decide
  cases d with
  | zero =>
    rw [show UInt64.ofNat (4096 * 0) = 0 from rfl, UInt64.add_zero] at hR10 hB haLo haHi
    exact Or.inr ⟨n, hn, off, hd, hoff, by omega, by omega, by omega, by omega⟩
  | succ d' => exact Or.inl (by omega)

/-- Combining compiler-scratch containment lemmas yields `lowerPrivate ctx x a → frameSlotRegion cert x a`
    and `lowerPrivate_sub_observation`. -/
theorem lowerPrivate_sub_observation {cert : FrameLayoutCert} {ctx : LowerCtx} {x : Input}
    (hLay : checkFrameLayout cert ctx.target = true) (hD : checkCertCallDepths cert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hIrClk : ∀ a, irClockPrivate ctx x a → frameSlotRegion cert x a)
    (hSrcClk : ∀ a, srcClockPrivate ctx x a → frameSlotRegion cert x a) :
    (∀ a, lowerPrivate ctx x a → frameSlotRegion cert x a) ∧
    (∀ a, lowerPrivate ctx x a → backendPrivate a) ∧
    (∀ a, lowerPrivate ctx x a → a.toNat < ACC_MEM_LO.toNat) ∧
    (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ lowerPrivate ctx x a) := by
  have hMaxF : cert.maxFrameBytes ≤ 4096 := (checkFrameLayout_parts hLay).2.1
  have hObs := frameSlotRegion_sub_observation hMaxF hSpLo hSpHi
  have hSub : ∀ a, lowerPrivate ctx x a → frameSlotRegion cert x a := fun a h => match h with
    | .inl ha => abiScratchPrivate_sub_frameSlotRegion hLay hD a ha
    | .inr (.inl hi) => hIrClk a hi
    | .inr (.inr hs) => hSrcClk a hs
  exact ⟨hSub, fun a ha => hObs.1 a (hSub a ha), fun a ha => hObs.2.1 a (hSub a ha),
    fun a hGe ha => hObs.2.2.1 a hGe (hSub a ha)⟩

/-- The ABI obligation needs only the reserved offsets. Other scratch buffers
    may be treated separately by consumers that check the executed path. -/
theorem reachableScratchAt_of_cover {cert : FrameLayoutCert} {ctx : LowerCtx}
    {priv : Input → Ptr → Prop} {x : Input} (hD : checkCertCallDepths cert ctx = true)
    (cover : ∀ a, abiScratchPrivate ctx x a → priv x a) : ReachableScratchAt priv ctx x := by
  intro _ _ code env k mc _ n hn _ depth hdepth _ call m hc hm hb off hoff
  have hNode := List.all_eq_true.mp hD n hn
  have hNE : (reservedOffsets call).isEmpty = false := by
    cases hEq : reservedOffsets call with
    | nil => simp [hEq] at hoff
    | cons _ _ => rfl
  simp only [hc, hm, hNE, Bool.false_eq_true, ↓reduceIte] at hNode
  cases hCD : n.callDepth? with
  | none => simp [hCD] at hNode
  | some d =>
    have hEqD := hdepth d hCD
    subst hEqD
    intro i hi
    exact cover _ ⟨n, hn, depth, call, m, off, hc, hm, hb, hCD, hoff, i, hi, rfl⟩

/-- Universal discharge of `LowerHelperABI.ABIScratch` and `ReachableScratchAt`. -/
theorem reachableScratchAt_of_layout {cert : FrameLayoutCert} {ctx : LowerCtx}
    (_hLay : checkFrameLayout cert ctx.target = true) (hD : checkCertCallDepths cert ctx = true)
    (x : Input) : ReachableScratchAt (lowerPrivate ctx) ctx x :=
  reachableScratchAt_of_cover hD (fun _ h => Or.inl h)

/-! ### 3. Concrete Non-Vacuous Depth-2 Regression Witness (Helper Depth 1 → Depth 2) -/
private def mkWCert (f : Func) (tot : Nat) : FuncCert :=
  { func := f, alloc := (⟨∅, f.blocks, tot, 0, false⟩ : AllocResult), inCert := [], outCert := [] }
def witnessHelper2 : Func :=
  { name := "helper2", labelPrefix := "helper2", isEntry := false, params := #[0], stackAllocBytes := 16,
    nextVReg := 2, blocks := #[{ id := 0, stmts := #[.storeStackImm .b8 (-8) 0, .constImm 1 42], term := .ret 1 }] }
def witnessHelper1 : Func :=
  { name := "helper1", labelPrefix := "helper1", isEntry := false, params := #[], stackAllocBytes := 24,
    nextVReg := 3, blocks := #[{ id := 0, stmts := #[.stackAddr 0 (-16), .storeStack .b8 (-16) 1,
      .call (some 2) "helper2" #[0]], term := .ret 2 }] }
def witnessEntry : Func :=
  { name := "entry", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 32,
    nextVReg := 2, blocks := #[{ id := 0, stmts := #[.call (some 1) "helper1" #[]], term := .ret 1 }] }
def witnessProg : Program :=
  { entry := witnessEntry, helpers := #[witnessHelper1, witnessHelper2], rodata := ByteArray.empty }
def witnessLayout : FrameLayoutCert :=
  { maxDepth := 2, maxFrameBytes := 64, entryRank := 2, helperRanks := [("helper1", 1), ("helper2", 0)] }
def witnessCallNode : LowerNode :=
  { id := 0, srcCode := .ret 0, irLoc := { helperLabel? := some "helper1", blockId := 0, stmtIdx := 0 },
    varMap := [], jpMap := [], rule := .argPack, succs := [0, 0], callDepth? := some 1 }
def witnessCtx : LowerCtx :=
  { source := { entry := `entry, decls := [] }, rodata := [], target := witnessProg,
    cert := { nodes := #[witnessCallNode], entry := 0, helpers := #[] } }
def witnessInput (mem : UInt64 → UInt8) (host : Host) : Input :=
  { ptr := ACC_MEM_LO, initMem := mem, initStackSp := STACK_MEM_LO + 4096,
    hostState := { host with stackSp := STACK_MEM_LO + 4096 }, rodataBase := 0, privateRegion := backendPrivate }
/-- Non-vacuous depth-1 witness (`entry → helper1 → helper2`): proves `Reach` at depth 1,
    `lowerPrivate_sub_observation`, `reachable_abiScratch` on BOTH caller buffer (`-16`) and
    callee zero (`4088`) non-aliasing with `entry`, and `ReachableScratchAt`. -/
theorem witness_m13a_depth1 (mem : UInt64 → UInt8) (host : Host)
    (off : Int16) (hoff : off = -16 ∨ off = 4088) :
    let x := witnessInput mem host
    let sp1 := (STACK_MEM_LO + 4096 : UInt64) + 4096
    let ec := mkWCert witnessEntry 48
    (∀ a, lowerPrivate witnessCtx x a → backendPrivate a ∧ a.toNat < ACC_MEM_LO.toNat) ∧
    PrivateWord { x with privateRegion := lowerPrivate witnessCtx x } sp1 off ∧
    PrivateWord x sp1 off ∧
    (∀ i < 8, (sp1 + signExt16 off + UInt64.ofNat i).toNat < ACC_MEM_LO.toNat) ∧
    (∀ i < 8,
      ¬ inFrameSpill (STACK_MEM_LO + 4096) (fcBase ec) (fcTotal ec) (sp1 + signExt16 off + UInt64.ofNat i) ∧
      ¬ inFrameSlot (STACK_MEM_LO + 4096) witnessLayout.maxFrameBytes (sp1 + signExt16 off + UInt64.ofNat i)) ∧
    ReachableScratchAt (lowerPrivate witnessCtx) witnessCtx x := by
  let ec := mkWCert witnessEntry 48
  let hc1 := mkWCert witnessHelper1 40
  let hc2 := mkWCert witnessHelper2 32
  let ir0 := initFuncIRState witnessEntry [ACC_MEM_LO] mem (STACK_MEM_LO + 4096) 0 ByteArray.empty
  let ir1 := initFuncIRState witnessHelper1 [] ir0.mem (ir0.stackPtr + 4096) ir0.rodataBase ir0.rodataBytes
  let call : CallSyntax := ⟨.word (some 2), "helper2", #[0], some ⟨0, -16, [(-16, 1)]⟩, [4088]⟩
  have hReach : Reach witnessProg ec [hc1, hc2] (witnessInput mem host) witnessHelper1 hc1 1
      [(STACK_MEM_LO + 4096, fcBase ec, fcTotal ec)] (.stmts witnessHelper1.blocks[0]!.stmts.toList) ir1
        (witnessInput mem host).hostState :=
    Reach.body (Reach.callee (Reach.body Reach.entry (b := witnessEntry.blocks[0]!) rfl)
      (hf := witnessHelper1) (hc := hc1) rfl rfl List.mem_cons_self rfl) (b := witnessHelper1.blocks[0]!) rfl
  have hLo : STACK_MEM_LO.toNat + 64 ≤ (STACK_MEM_LO + 4096).toNat := by decide
  have hHi : (STACK_MEM_LO + 4096).toNat + 4096 * 2 ≤ STACK_MEM_HI.toNat := by decide
  have hNoClk : ∀ n ∈ witnessCtx.cert.nodes.toList, ∀ off0,
      LowerCursorDisplaced.displacedClockOff? witnessCtx n = some off0 → False := fun n hn _ h => by
    simp only [witnessCtx, List.mem_cons, List.not_mem_nil, or_false] at hn
    subst hn
    cases h
  have hObs := lowerPrivate_sub_observation (cert := witnessLayout) (ctx := witnessCtx)
    (x := witnessInput mem host) (by decide) (by decide) hLo hHi
    (fun _ ⟨n, hn, _, _, _, hc, _⟩ => absurd hc (hNoClk n hn _))
    (fun _ ⟨_, _, _, _, n, _, _, hn, _, hc, _⟩ => absurd hc (hNoClk n hn _))
  have hOff : off ∈ reservedOffsets call := by
    rcases hoff with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hRes := reachable_abiScratch (cert := witnessLayout) (ctx := witnessCtx) (ec := ec) (hs := [hc1, hc2])
    (x := witnessInput mem host) (by decide) (by decide) hLo hHi (fun _ h => h) hReach
    List.mem_cons_self rfl rfl
    (show callSyntax? witnessCtx witnessCallNode = some call from rfl)
    (show siteMode? witnessCtx witnessCallNode = some none from rfl)
    (show bufferSafe witnessCtx witnessCallNode call = true from rfl) hOff
  exact ⟨fun a ha => ⟨hObs.2.1 a ha, hObs.2.2.1 a ha⟩, hRes.1, hRes.2.1, hRes.2.2.1,
    hRes.2.2.2 _ List.mem_cons_self,
    reachableScratchAt_of_layout (cert := witnessLayout) (by decide) (by decide) (witnessInput mem host)⟩
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReachSafety."
end LeanSVM.Compiler.LowerReachSafety
