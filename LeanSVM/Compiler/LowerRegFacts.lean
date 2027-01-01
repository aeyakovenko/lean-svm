import LeanSVM.Compiler.LowerCertificate
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerRegFacts

open LeanSVM SBPF Compiler Proofs LowerProofs LowerIRBridge LowerCertificate

/-- Finite register and intra-block stack-slot mask assertions. -/
inductive RegFact where
  | eqImm (r : VReg) (w : UInt64)
  | neZero (r : VReg)
  | isBit (r : VReg)
  | masked (r : VReg) (mask : UInt64)
  | stackPtrOff (r : VReg) (off : Int16)
  | stackSlotMask (off : Int16) (mask : UInt64)
  | packMask (ptr : VReg) (off : Int16) (mask : UInt64)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

def RegFact.reg : RegFact → VReg
  | .eqImm r _ | .neZero r | .isBit r | .masked r _ | .stackPtrOff r _ | .packMask r _ _ => r
  | .stackSlotMask _ _ => 0

def RegFact.reg? : RegFact → Option VReg
  | .eqImm r _ | .neZero r | .isBit r | .masked r _ | .stackPtrOff r _ | .packMask r _ _ => some r
  | .stackSlotMask _ _ => none

def RegFact.isMem : RegFact → Bool
  | .stackSlotMask _ _ | .packMask _ _ _ => true
  | _ => false

def RegFact.isBlockLocal : RegFact → Bool
  | .stackPtrOff _ _ | .stackSlotMask _ _ | .packMask _ _ _ => true
  | _ => false

def RegFact.atReg : RegFact → VReg → RegFact
  | .eqImm _ w, r => .eqImm r w
  | .neZero _, r => .neZero r
  | .isBit _, r => .isBit r
  | .masked _ m, r => .masked r m
  | .stackPtrOff _ off, r => .stackPtrOff r off
  | .stackSlotMask off m, _ => .stackSlotMask off m
  | .packMask _ off m, r => .packMask r off m

def RegFact.Holds (f : RegFact) (st : IRState) : Prop :=
  match f with
  | .eqImm r w => st.vregs r = w
  | .neZero r => st.vregs r ≠ 0
  | .isBit r => st.vregs r = 0 ∨ st.vregs r = 1
  | .masked r m => st.vregs r &&& m = st.vregs r
  | .stackPtrOff r off => st.vregs r = st.stackPtr + signExt16 off
  | .stackSlotMask off m =>
      loadBytes st.mem (st.stackPtr + signExt16 off) .b8 &&& m =
        loadBytes st.mem (st.stackPtr + signExt16 off) .b8
  | .packMask ptr off m =>
      loadBytes st.mem (st.vregs ptr + signExt16 off) .b8 &&& m =
        loadBytes st.mem (st.vregs ptr + signExt16 off) .b8

def FactsHold (fs : List RegFact) (st : IRState) : Prop :=
  ∀ f ∈ fs, f.Holds st

def kill (d : Option VReg) (fs : List RegFact) : List RegFact :=
  fs.filter fun f =>
    match d, f.reg? with
    | some r, some r' => r != r'
    | _, _ => true

/-- `kill` for every register a statement writes. -/
def killDefs (ds : List VReg) (fs : List RegFact) : List RegFact :=
  fs.filter fun f =>
    match f.reg? with
    | some r => !ds.contains r
    | none => true

def killMem (fs : List RegFact) : List RegFact :=
  fs.filter (!·.isMem)

def killHost (d : Option VReg) (fs : List RegFact) : List RegFact :=
  killMem (kill d fs)

def known (r : VReg) (w : UInt64) : List RegFact :=
  .eqImm r w :: if w == 0 || w == 1 then [.isBit r] else []

def copyFacts (fs : List RegFact) (d s : VReg) : List RegFact :=
  (fs.filter (fun f => f.reg? == some s)).map (fun f => f.atReg d)

/-- Widen checked masks, also reusing the existing constant and bit assertions. -/
def hasMask (fs : List RegFact) (r : VReg) (m : UInt64) : Bool :=
  fs.any fun
    | .masked r' m' => r' == r && (m' &&& m == m')
    | .eqImm r' w => r' == r && (w &&& m == w)
    | .isBit r' => r' == r && (1 &&& m == 1)
    | _ => false

/-- Check whether `fact` is semantically implied by `fs` (widening `.masked` via `hasMask`). -/
def factImplied (fs : List RegFact) : RegFact → Bool
  | .masked r m => hasMask fs r m
  | f => decide (f ∈ fs)

theorem mask_widen {v small big : UInt64} (hv : v &&& small = v)
    (hm : small &&& big = small) : v &&& big = v := by
  calc
    v &&& big = (v &&& small) &&& big := by rw [hv]
    _ = v := by rw [UInt64.and_assoc, hm, hv]

theorem hasMask_sound {fs r m st} (hf : FactsHold fs st)
    (hm : hasMask fs r m = true) : st.vregs r &&& m = st.vregs r := by
  obtain ⟨f, hmem, hm⟩ := List.any_eq_true.mp hm
  have hh := hf f hmem
  cases f with
  | masked a w =>
    obtain ⟨rfl, hw⟩ : a = r ∧ w &&& m = w := by simpa [hasMask] using hm
    exact mask_widen hh hw
  | eqImm a w =>
    obtain ⟨rfl, hw⟩ : a = r ∧ w &&& m = w := by simpa using hm
    change st.vregs a = w at hh
    simpa [hh] using hw
  | isBit a =>
    obtain ⟨rfl, hw⟩ : a = r ∧ (1 : UInt64) &&& m = 1 := by simpa using hm
    rcases hh with hh | hh
    · simp [hh]
    · simpa [hh] using hw
  | neZero _ | stackPtrOff _ _ | stackSlotMask _ _ | packMask _ _ _ => simp at hm

theorem factImplied_sound {fs : List RegFact} {f : RegFact} {st : IRState}
    (h : FactsHold fs st) (hi : factImplied fs f = true) : f.Holds st := by
  cases f with
  | masked r m => exact hasMask_sound h hi
  | eqImm _ _ | neZero _ | isBit _ | stackPtrOff _ _ | stackSlotMask _ _ | packMask _ _ _ =>
    exact h _ (of_decide_eq_true hi)

/-- Only one, strongest canonical mask is emitted for an AND result. -/
def andFacts (d : VReg) (p : UInt64 → Bool) : List RegFact :=
  (([1, 0xff, 0xffff, 0xffffffff] : List UInt64).find? p).toList.map (.masked d)

def loadMask : MemSize → Option UInt64
  | .b1 => some 0xff
  | .b2 => some 0xffff
  | .b4 => some 0xffffffff
  | .b8 => none

theorem load_mask {sz m} (hm : loadMask sz = some m) (mem : UInt64 → UInt8) (addr : UInt64) :
    loadBytes mem addr sz &&& m = loadBytes mem addr sz := by
  have hb := (VRange.forMemSize_sound mem addr sz).2
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  cases sz with
  | b1 =>
    cases hm
    change (loadBytes mem addr .b1).toNat &&& (2 ^ 8 - 1) = _
    apply Nat.and_two_pow_sub_one_of_lt_two_pow
    change (loadBytes mem addr .b1).toNat ≤ 255 at hb
    omega
  | b2 =>
    cases hm
    change (loadBytes mem addr .b2).toNat &&& (2 ^ 16 - 1) = _
    apply Nat.and_two_pow_sub_one_of_lt_two_pow
    change (loadBytes mem addr .b2).toNat ≤ 65535 at hb
    omega
  | b4 =>
    cases hm
    change (loadBytes mem addr .b4).toNat &&& (2 ^ 32 - 1) = _
    apply Nat.and_two_pow_sub_one_of_lt_two_pow
    change (loadBytes mem addr .b4).toNat ≤ 4294967295 at hb
    omega
  | b8 => cases hm

theorem andFacts_sound {d p st} (h : ∀ m, p m = true → st.vregs d &&& m = st.vregs d) :
    FactsHold (andFacts d p) st := by
  intro f hf
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
  exact h m (List.find?_some (Option.mem_toList.mp hm))

private theorem u32_mask (x : UInt32) : x.toUInt64 &&& 0xffffffff = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  have h : x.toNat < 2 ^ 32 := by
    have := x.toNat_lt
    omega
  have h2 : UInt64.toNat (0xffffffff : UInt64) = 2 ^ 32 - 1 := rfl
  rw [h2]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow h

theorem evalAlu32_masked (op : AluOp) (a b : UInt64) :
    evalAlu32 op a b &&& 0xffffffff = evalAlu32 op a b := by
  unfold evalAlu32
  dsimp only
  cases op with
  | add => exact u32_mask _
  | sub => exact u32_mask _
  | mul => exact u32_mask _
  | div =>
    by_cases h : b.toUInt32 = 0
    · simp [h]
    · exact u32_mask _
  | or => exact u32_mask _
  | and => exact u32_mask _
  | lsh => exact u32_mask _
  | rsh => exact u32_mask _
  | mod =>
    by_cases h : b.toUInt32 = 0
    · simp [h]
    · exact u32_mask _
  | xor => exact u32_mask _
  | mov => exact u32_mask _
  | arsh => exact u32_mask _

theorem masked_or {a b m : UInt64} (ha : a &&& m = a) (hb : b &&& m = b) :
    (a ||| b) &&& m = a ||| b := by
  apply UInt64.eq_of_toBitVec_eq
  have ha' := congrArg UInt64.toBitVec ha
  have hb' := congrArg UInt64.toBitVec hb
  rw [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.and_or_distrib_right]
  rw [← UInt64.toBitVec_and, ha', ← UInt64.toBitVec_and, hb']

theorem masked_xor {a b m : UInt64} (ha : a &&& m = a) (hb : b &&& m = b) :
    (a ^^^ b) &&& m = a ^^^ b := by
  apply UInt64.eq_of_toBitVec_eq
  ext i
  have ha' := congrArg (fun x => x.toBitVec.getLsbD i) ha
  have hb' := congrArg (fun x => x.toBitVec.getLsbD i) hb
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and] at ha' hb' ⊢
  cases hm : m.toBitVec.getLsbD i
  all_goals simp_all

def transferStmt (fs : List RegFact) (s : Stmt) : List RegFact :=
  let kept := killDefs s.defRegs fs
  match s with
  | .constImm d w => kept ++ known d w
  | .mov d r => kept ++ copyFacts fs d r
  | .cmp _ d _ _ => kept ++ [.isBit d]
  | .stackAddr d off => kept ++ [.stackPtrOff d off]
  | .load .b8 d ptr off =>
    kept ++ fs.filterMap fun
      | .packMask p o m => if p == ptr && o == off then some (.masked d m) else none
      | _ => none
  | .load sz d _ _ | .loadStack sz d _ => kept ++ (loadMask sz).toList.map (.masked d)
  | .storeStack .b8 off src =>
    let surv := fs.filter fun
      | .stackSlotMask o _ => decide (Int.natAbs (o.toInt - off.toInt) ≥ 8)
      | .packMask _ _ _ => false
      | _ => true
    surv ++ (([0xff, 0xffff, 0xffffffff] : List UInt64).find? (hasMask fs src)).toList.map
      (.stackSlotMask off)
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. | .alloc .. => killMem kept
  | .call d _ _ | .syscall d _ _ => killHost d fs
  | .callTagWord .. => killMem kept
  | .binImm .and64 d _ imm => kept ++ andFacts d (fun m => signExt32 imm == m)
  | .binImm op d _ _ => if op.is32 then kept ++ [.masked d 0xffffffff] else kept
  | .binOp .and64 d l r => kept ++ andFacts d (fun m => hasMask fs l m || hasMask fs r m)
  | .binOp .or64 d l r => kept ++ andFacts d (fun m => hasMask fs l m && hasMask fs r m)
  | .binOp .xor64 d l r => kept ++ andFacts d (fun m => hasMask fs l m && hasMask fs r m)
  | .binOp op d _ _ => if op.is32 then kept ++ [.masked d 0xffffffff] else kept
  | _ => kept

def transferBlock (fs : List RegFact) (ss : List Stmt) : List RegFact :=
  ss.foldl transferStmt fs

theorem holds_congr {f : RegFact} {a b : IRState}
    (he : ∀ r, f.reg? = some r → a.vregs r = b.vregs r)
    (hmem : f.isMem = true → a.mem = b.mem)
    (hsp : a.stackPtr = b.stackPtr) :
    f.Holds a ↔ f.Holds b := by
  cases f with
  | eqImm r w =>
    have hr := he r rfl
    simp [RegFact.Holds, hr]
  | neZero r =>
    have hr := he r rfl
    simp [RegFact.Holds, hr]
  | isBit r =>
    have hr := he r rfl
    simp [RegFact.Holds, hr]
  | masked r m =>
    have hr := he r rfl
    simp [RegFact.Holds, hr]
  | stackPtrOff r off =>
    have hr := he r rfl
    simp [RegFact.Holds, hr, hsp]
  | stackSlotMask off m =>
    have hm := hmem rfl
    simp [RegFact.Holds, hm, hsp]
  | packMask ptr off m =>
    have hr := he ptr rfl
    have hm := hmem rfl
    simp [RegFact.Holds, hr, hm]

theorem kill_sound {fs : List RegFact} {a b : IRState} {d : Option VReg}
    (h : FactsHold fs a) (he : ∀ r, d ≠ some r → b.vregs r = a.vregs r)
    (hmem : b.mem = a.mem) (hsp : b.stackPtr = a.stackPtr) :
    FactsHold (kill d fs) b := by
  intro f hf
  obtain ⟨hf, hd⟩ := List.mem_filter.mp hf
  refine (holds_congr ?_ (fun _ => hmem.symm) hsp.symm).mp (h f hf)
  intro r hr
  have hne : d ≠ some r := by
    cases d with
    | none => simp
    | some dr =>
      simp only [hr, bne_iff_ne] at hd
      intro heq
      exact hd (Option.some.inj heq)
  exact (he r hne).symm

theorem killHost_sound {fs : List RegFact} {a b : IRState} {d : Option VReg}
    (h : FactsHold fs a) (he : ∀ r, d ≠ some r → b.vregs r = a.vregs r)
    (hsp : b.stackPtr = a.stackPtr) :
    FactsHold (killHost d fs) b := by
  intro f hf
  obtain ⟨hfk, hnm⟩ := List.mem_filter.mp hf
  obtain ⟨hfm, hd⟩ := List.mem_filter.mp hfk
  have hnm' : f.isMem = false := by simpa using hnm
  refine (holds_congr ?_ (fun hm => by
    rw [hnm'] at hm
    cases hm) hsp.symm).mp (h f hfm)
  intro r hr
  have hne : d ≠ some r := by
    cases d with
    | none => simp
    | some dr =>
      simp only [hr, bne_iff_ne] at hd
      intro heq
      exact hd (Option.some.inj heq)
  exact (he r hne).symm

theorem killDefs_sound {fs : List RegFact} {a b : IRState} {ds : List VReg}
    (h : FactsHold fs a) (he : ∀ r, r ∉ ds → b.vregs r = a.vregs r)
    (hmem : b.mem = a.mem) (hsp : b.stackPtr = a.stackPtr) :
    FactsHold (killDefs ds fs) b := by
  intro f hf
  obtain ⟨hf, hd⟩ := List.mem_filter.mp hf
  refine (holds_congr ?_ (fun _ => hmem.symm) hsp.symm).mp (h f hf)
  intro r hr
  rw [hr] at hd
  exact (he r (by simpa using hd)).symm

theorem killMem_killDefs_sound {fs : List RegFact} {a b : IRState} {ds : List VReg}
    (h : FactsHold fs a) (he : ∀ r, r ∉ ds → b.vregs r = a.vregs r)
    (hsp : b.stackPtr = a.stackPtr) :
    FactsHold (killMem (killDefs ds fs)) b := by
  intro f hf
  obtain ⟨hfk, hnm⟩ := List.mem_filter.mp hf
  obtain ⟨hfm, hd⟩ := List.mem_filter.mp hfk
  have hnm' : f.isMem = false := by simpa using hnm
  refine (holds_congr ?_ (fun hm => by
    rw [hnm'] at hm
    cases hm) hsp.symm).mp (h f hfm)
  intro r hr
  rw [hr] at hd
  exact (he r (by simpa using hd)).symm

theorem known_sound {r w st} (h : st.vregs r = w) : FactsHold (known r w) st := by
  intro f hf
  simp only [known, List.mem_cons] at hf
  rcases hf with rfl | hf
  · exact h
  · split at hf
    next hw =>
      simp only [List.mem_singleton] at hf
      subst f
      have hw : w = 0 ∨ w = 1 := by simpa using hw
      simpa [RegFact.Holds, h] using hw
    next => cases hf

theorem copy_sound {fs : List RegFact} {a b : IRState} {d s : VReg}
    (h : FactsHold fs a) (he : b.vregs d = a.vregs s)
    (hmem : b.mem = a.mem) (hsp : b.stackPtr = a.stackPtr) :
    FactsHold (copyFacts fs d s) b := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  obtain ⟨hg, hs⟩ := List.mem_filter.mp hg
  have hv := h g hg
  cases g with
  | stackSlotMask _ _ => simp [RegFact.reg?] at hs
  | eqImm r w =>
    have hs : r = s := by simpa [RegFact.reg?] using hs
    subst hs
    simpa [RegFact.Holds, RegFact.atReg, he] using hv
  | neZero r =>
    have hs : r = s := by simpa [RegFact.reg?] using hs
    subst hs
    simpa [RegFact.Holds, RegFact.atReg, he] using hv
  | isBit r =>
    have hs : r = s := by simpa [RegFact.reg?] using hs
    subst hs
    simpa [RegFact.Holds, RegFact.atReg, he] using hv
  | masked r m =>
    have hs : r = s := by simpa [RegFact.reg?] using hs
    subst hs
    simpa [RegFact.Holds, RegFact.atReg, he] using hv
  | stackPtrOff r off =>
    have hs : r = s := by simpa [RegFact.reg?] using hs
    subst hs
    simpa [RegFact.Holds, RegFact.atReg, he, hsp] using hv
  | packMask ptr off m =>
    have hs : ptr = s := by simpa [RegFact.reg?] using hs
    subst hs
    simpa [RegFact.Holds, RegFact.atReg, he, hmem] using hv

theorem append_sound {xs ys : List RegFact} {st : IRState}
    (hx : FactsHold xs st) (hy : FactsHold ys st) : FactsHold (xs ++ ys) st := by
  intro f hf
  exact (List.mem_append.mp hf).elim (hx f) (hy f)

private theorem evalIRStmt_stackPtr {s : Stmt} {st st' : IRState}
    (he : evalIRStmt s st = some st') : st'.stackPtr = st.stackPtr := by
  cases s with
  | binOp op _ _ _ | binImm op _ _ _ =>
    cases op
    all_goals simp only [evalIRStmt] at he
    all_goals try
      (cases he
       rfl)
    all_goals (
      split at he
      · cases he
      · split at he
        · cases he
        · cases he
          rfl)
  | call _ _ _ | syscall _ _ _ | callTagWord _ _ _ _ => simp [evalIRStmt] at he
  | _ =>
    cases he
    rfl

private theorem evalIRStmt_mem_nonstore {s : Stmt} {st st' : IRState}
    (he : evalIRStmt s st = some st')
    (hns : match s with
      | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. | .alloc .. => False
      | _ => True) : st'.mem = st.mem := by
  cases s with
  | binOp op _ _ _ | binImm op _ _ _ =>
    cases op
    all_goals simp only [evalIRStmt] at he
    all_goals try
      (cases he
       rfl)
    all_goals (
      split at he
      · cases he
      · split at he
        · cases he
        · cases he
          rfl)
  | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ | alloc _ _ =>
    exact False.elim hns
  | call _ _ _ | syscall _ _ _ | callTagWord _ _ _ _ => simp [evalIRStmt] at he
  | _ =>
    cases he
    rfl

theorem transfer_sound {fs : List RegFact} {s : Stmt} {st st' : IRState}
    (h : FactsHold fs st) (he : evalIRStmt s st = some st') :
    FactsHold (transferStmt fs s) st' := by
  have hsp : st'.stackPtr = st.stackPtr := evalIRStmt_stackPtr he
  have hvreg : ∀ r, r ∉ s.defRegs → st'.vregs r = st.vregs r :=
    fun r hn => evalIRStmt_vreg_of_defReg_ne s st st' r hn he
  cases s with
  | constImm d w =>
    cases he
    exact append_sound (killDefs_sound h hvreg rfl rfl) (known_sound (IRState.setVReg_same ..))
  | mov d r =>
    cases he
    exact append_sound (killDefs_sound h hvreg rfl rfl) (copy_sound h (IRState.setVReg_same ..) rfl rfl)
  | cmp op d l r =>
    cases he
    apply append_sound (killDefs_sound h hvreg rfl rfl)
    intro f hf
    have hf : f = .isBit d := List.mem_singleton.mp hf
    subst f
    simp only [RegFact.Holds, IRState.setVReg_same]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  | stackAddr d off =>
    cases he
    apply append_sound (killDefs_sound h hvreg rfl rfl)
    intro f hf
    have hf : f = .stackPtrOff d off := List.mem_singleton.mp hf
    subst f
    simp [RegFact.Holds, IRState.setVReg_same]
  | load sz d ptr off =>
    cases he
    cases sz with
    | b8 =>
      apply append_sound (killDefs_sound h hvreg rfl rfl)
      intro f hf
      obtain ⟨g, hg, hfg⟩ := List.mem_filterMap.mp hf
      cases g with
      | packMask p o m =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hfg
        split at hfg
        · next heq =>
          obtain ⟨rfl, rfl⟩ := heq
          cases hfg
          simpa only [RegFact.Holds, IRState.setVReg_same] using h (.packMask p o m) hg
        · cases hfg
      | _ => simp at hfg
    | b1 | b2 | b4 =>
      apply append_sound (killDefs_sound h hvreg rfl rfl)
      intro f hf
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
      simpa only [RegFact.Holds, IRState.setVReg_same] using
        load_mask (Option.mem_toList.mp hm) _ _
  | loadStack sz d off =>
    cases he
    apply append_sound (killDefs_sound h hvreg rfl rfl)
    intro f hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
    simpa only [RegFact.Holds, IRState.setVReg_same] using
      load_mask (Option.mem_toList.mp hm) _ _
  | storeStack sz off src =>
    cases he
    cases sz with
    | b8 =>
      apply append_sound
      · intro f hf
        obtain ⟨hfm, hcond⟩ := List.mem_filter.mp hf
        have hv := h f hfm
        cases f with
        | stackSlotMask o m =>
          have hdisj : Int.natAbs (o.toInt - off.toInt) ≥ 8 := of_decide_eq_true hcond
          have hld := loadBytes_storeBytes_b8_nonOverlapping_stack st.mem st.stackPtr o off
            (st.vregs src) hdisj
          simpa [RegFact.Holds, IRState.setMem, hld] using hv
        | packMask _ _ _ => simp at hcond
        | eqImm _ _ | neZero _ | isBit _ | masked _ _ | stackPtrOff _ _ =>
          simpa [RegFact.Holds, IRState.setMem] using hv
      · intro f hf
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
        have hms : hasMask fs src m = true := List.find?_some (Option.mem_toList.mp hm)
        have hld := loadBytes_storeBytes_b8_same st.mem (st.stackPtr + signExt16 off) (st.vregs src)
        simpa [RegFact.Holds, IRState.setMem, hld] using hasMask_sound h hms
    | b1 | b2 | b4 =>
      exact killMem_killDefs_sound h hvreg rfl
  | store _ _ _ _ | storeImm _ _ _ _ | storeStackImm _ _ _ =>
    cases he
    exact killMem_killDefs_sound h hvreg rfl
  | call _ _ _ | syscall _ _ _ | callTagWord _ _ _ _ => simp [evalIRStmt] at he
  | binImm op d a imm =>
    have hmem := evalIRStmt_mem_nonstore he trivial
    have hk := killDefs_sound h hvreg hmem hsp
    cases op
    all_goals first
      | (cases he
         apply append_sound hk
         apply andFacts_sound
         intro m hm
         have hm : signExt32 imm = m := by simpa using hm
         simp [IRState.setVReg_same, evalBinImm, BinOp.is32, BinOp.toAluOp,
           evalAlu64, hm, UInt64.and_assoc])
      | (cases he
         apply append_sound hk
         intro f hf
         have hf : f = .masked d 0xffffffff := by simpa using hf
         subst hf
         simpa only [RegFact.Holds, IRState.setVReg_same, evalBinImm, BinOp.is32, ↓reduceIte] using
           evalAlu32_masked _ _ _)
      | (simp only [evalIRStmt] at he
         split at he
         · cases he
         · split at he
           · cases he
           · cases he
             apply append_sound hk
             intro f hf
             have hf : f = .masked d 0xffffffff := by simpa using hf
             subst hf
             simpa only [RegFact.Holds, IRState.setVReg_same, evalBinImm, BinOp.is32, ↓reduceIte] using
               evalAlu32_masked _ _ _)
      | exact hk
  | binOp op d l r =>
    have hmem := evalIRStmt_mem_nonstore he trivial
    have hk := killDefs_sound h hvreg hmem hsp
    cases op
    all_goals first
      | (cases he
         apply append_sound hk
         apply andFacts_sound
         intro m hm
         simp only [IRState.setVReg_same]
         change (st.vregs l &&& st.vregs r) &&& m = st.vregs l &&& st.vregs r
         rcases Bool.or_eq_true_iff.mp hm with hl | hr
         · rw [UInt64.and_comm (st.vregs l), UInt64.and_assoc, hasMask_sound h hl]
         · rw [UInt64.and_assoc, hasMask_sound h hr])
      | (cases he
         apply append_sound hk
         apply andFacts_sound
         intro m hm
         simp only [IRState.setVReg_same]
         change (st.vregs l ||| st.vregs r) &&& m = st.vregs l ||| st.vregs r
         rcases Bool.and_eq_true_iff.mp hm with ⟨hl, hr⟩
         exact masked_or (hasMask_sound h hl) (hasMask_sound h hr))
      | (cases he
         apply append_sound hk
         apply andFacts_sound
         intro m hm
         simp only [IRState.setVReg_same]
         change (st.vregs l ^^^ st.vregs r) &&& m = st.vregs l ^^^ st.vregs r
         rcases Bool.and_eq_true_iff.mp hm with ⟨hl, hr⟩
         exact masked_xor (hasMask_sound h hl) (hasMask_sound h hr))
      | (cases he
         apply append_sound hk
         intro f hf
         have hf : f = .masked d 0xffffffff := by simpa using hf
         subst hf
         simpa only [RegFact.Holds, IRState.setVReg_same, evalBinOp, BinOp.is32, ↓reduceIte] using
           evalAlu32_masked _ _ _)
      | (simp only [evalIRStmt] at he
         split at he
         · cases he
         · split at he
           · cases he
           · cases he
             apply append_sound hk
             intro f hf
             have hf : f = .masked d 0xffffffff := by simpa using hf
             subst hf
             simpa only [RegFact.Holds, IRState.setVReg_same, evalBinOp, BinOp.is32, ↓reduceIte] using
               evalAlu32_masked _ _ _)
      | exact hk
  | alloc _ _ => exact killMem_killDefs_sound h hvreg hsp
  | neg64 _ _ | constRodata _ _ | rodataLoad _ _ _ =>
    exact killDefs_sound h hvreg (evalIRStmt_mem_nonstore he trivial) hsp

theorem callTagWord_sound {fs : List RegFact} {st : IRState} {t w mem a b}
    (h : FactsHold fs st) :
    FactsHold (killMem (killDefs [t, w] fs)) (((st.setMem mem).setVReg t a).setVReg w b) := by
  refine killMem_killDefs_sound h (fun r hr => ?_) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [IRState.setVReg_ne _ _ _ _ hr.2, IRState.setVReg_ne _ _ _ _ hr.1]
  rfl

theorem host_sound {fs : List RegFact} {st : IRState} {d rv mem}
    (h : FactsHold fs st) : FactsHold (killHost d fs) (hostResult st d rv mem) := by
  apply killHost_sound h
  · intro r hn
    cases d with
    | none => rfl
    | some d =>
      have hd : r ≠ d := by simpa [eq_comm] using hn
      simp [hostResult, IRState.setVReg, hd, IRState.setMem]
  · cases d with
    | none => rfl
    | some _ => rfl

/-- Read all source facts before applying any destination write. Repeated destinations
are handled in the same order as `bindParallelVals`. -/
def bindFacts (original : List RegFact) (fs : List RegFact) : List (VReg × VReg) → List RegFact
  | [] => fs
  | (d, s) :: rest => bindFacts original (kill (some d) fs ++ copyFacts original d s) rest

/-! `bindFacts` scans both fact lists once per parameter, and a join of Core has many of both: the kernel
pays that for every edge. `paramFacts` looks the sources up by register and the destinations in the bits
of a number instead. -/

/-- What `bindFacts` appends: the copies for each destination's last binding. -/
private def bindCopies (original : List RegFact) : List (VReg × VReg) → List RegFact
  | [] => []
  | (d, s) :: rest =>
    (if (rest.map (·.1)).contains d then [] else copyFacts original d s) ++ bindCopies original rest

private def survives (ds : List VReg) (f : RegFact) : Bool :=
  match f.reg? with
  | some r => !ds.contains r
  | none => true

private theorem atReg_reg? {f : RegFact} {s d : VReg} (h : f.reg? = some s) :
    (f.atReg d).reg? = some d := by
  cases f <;> simp_all [RegFact.reg?, RegFact.atReg]

private theorem filter_copyFacts (original : List RegFact) (d s : VReg) (ds : List VReg) :
    (copyFacts original d s).filter (survives ds) =
      if ds.contains d then [] else copyFacts original d s := by
  have h : ∀ g ∈ copyFacts original d s, survives ds g = !ds.contains d := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    have hr : f.reg? = some s := by simpa using (List.mem_filter.mp hf).2
    simp [survives, atReg_reg? hr]
  split
  next hd => exact List.filter_eq_nil_iff.mpr fun g hg => by rw [h g hg, hd]; decide
  next hd => exact List.filter_eq_self.mpr fun g hg => by rw [h g hg]; simpa using hd

private theorem bindFacts_split (original fs : List RegFact) (bs : List (VReg × VReg)) :
    bindFacts original fs bs =
      fs.filter (survives (bs.map (·.1))) ++ bindCopies original bs := by
  induction bs generalizing fs with
  | nil =>
    have : fs.filter (survives []) = fs :=
      List.filter_eq_self.mpr fun f _ => by unfold survives; split <;> simp
    simp [bindFacts, bindCopies, this]
  | cons b rest ih =>
    obtain ⟨d, s⟩ := b
    have hk : (kill (some d) fs).filter (survives (rest.map (·.1))) =
        fs.filter (survives (d :: rest.map (·.1))) := by
      unfold kill
      rw [List.filter_filter]
      apply List.filter_congr
      intro f _
      unfold survives
      cases f.reg? with
      | none => simp
      | some r =>
        by_cases h : r = d
        · subst h; simp
        · have h' : ¬ d = r := fun e => h e.symm
          simp [bne, beq_false_of_ne h, beq_false_of_ne h']
    simp only [bindFacts, ih, List.filter_append, filter_copyFacts, hk, List.map_cons,
      bindCopies, List.append_assoc]

/-! A join of a long function has thousands of parameters. The kernel is lazy, so a fold leaves a chain as
long as the list and overflows its stack: the two loops below are tail recursive and match on what they have
built at each step. -/

private def addFact (f : RegFact) (t : OptimizeProofs.NatTrie (List RegFact)) :
    OptimizeProofs.NatTrie (List RegFact) :=
  match f.reg? with
  | some r => t.insert (f :: (t.get r).getD []) (r + 1) r
  | none => t

private def addFacts : List RegFact → OptimizeProofs.NatTrie (List RegFact) →
    OptimizeProofs.NatTrie (List RegFact)
  | [], t => t
  | f :: fs, t =>
    match addFact f t with
    | .leaf => addFacts fs .leaf
    | .node h e o => addFacts fs (.node h e o)

private theorem addFacts_eq (fs : List RegFact) (t : OptimizeProofs.NatTrie (List RegFact)) :
    addFacts fs t = fs.foldl (fun t f => addFact f t) t := by
  induction fs generalizing t with
  | nil => rfl
  | cons f fs ih =>
    simp only [addFacts, List.foldl_cons]
    split <;> rename_i h <;> rw [ih, h]

private def factsByReg (fs : List RegFact) : OptimizeProofs.NatTrie (List RegFact) :=
  addFacts fs.reverse .leaf

private theorem factsByReg_eq (fs : List RegFact) : factsByReg fs = fs.foldr addFact .leaf := by
  rw [factsByReg, addFacts_eq, List.foldl_reverse]

private theorem factsByReg_getD (fs : List RegFact) (s : VReg) :
    ((factsByReg fs).get s).getD [] = fs.filter (fun f => f.reg? == some s) := by
  induction fs generalizing s with
  | nil => simp [factsByReg_eq, OptimizeProofs.NatTrie.get]
  | cons f fs ih =>
    have hstep : factsByReg (f :: fs) = match f.reg? with
        | some r => (factsByReg fs).insert (f :: ((factsByReg fs).get r).getD []) (r + 1) r
        | none => factsByReg fs := by
      simp only [factsByReg_eq]
      rfl
    rw [hstep]
    cases hf : f.reg? with
    | none => simp [ih, hf]
    | some r =>
      dsimp only
      rw [OptimizeProofs.NatTrie.get_insert _ (r + 1) r _ s (Nat.lt_succ_self r)]
      by_cases h : s = r
      · subst h; simp [ih, hf]
      · have h' : ¬ r = s := fun e => h e.symm
        simp [h, h', ih, hf]

/-- Whether register `r` is in the set `m`. -/
private def inSet (m r : Nat) : Bool := m.testBit r

private theorem inSet_add (m d r : Nat) : inSet (m ||| (1 <<< d)) r = (r == d || inSet m r) := by
  unfold inSet
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : r = d
  · subst h; simp
  · have h' : ¬ d = r := fun e => h e.symm
    simp [h, h']

private def bindStep (byReg : OptimizeProofs.NatTrie (List RegFact)) (b : VReg × VReg)
    (acc : List RegFact × Nat) : List RegFact × Nat :=
  if inSet acc.2 b.1 then acc
  else (((byReg.get b.2).getD []).map (fun f => f.atReg b.1) ++ acc.1, acc.2 ||| (1 <<< b.1))

private theorem bindStep_spec (original : List RegFact) (bs : List (VReg × VReg)) :
    (bs.foldr (bindStep (factsByReg original)) ([], 0)).1 = bindCopies original bs ∧
      ∀ r, inSet (bs.foldr (bindStep (factsByReg original)) ([], 0)).2 r = (bs.map (·.1)).contains r := by
  induction bs with
  | nil => simp [bindCopies, inSet]
  | cons b rest ih =>
    obtain ⟨d, s⟩ := b
    obtain ⟨h1, h2⟩ := ih
    rw [List.foldr_cons]
    generalize hacc : rest.foldr (bindStep (factsByReg original)) ([], 0) = acc at h1 h2 ⊢
    unfold bindStep
    simp only [h2 d]
    by_cases hd : (rest.map (·.1)).contains d
    · refine ⟨by simp only [hd, ↓reduceIte, bindCopies, List.nil_append, h1], fun r => ?_⟩
      simp only [hd, ↓reduceIte, h2 r, List.map_cons, List.contains_cons]
      by_cases h : r = d
      · subst h; simpa using hd
      · simp [beq_false_of_ne h]
    · refine ⟨?_, fun r => ?_⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, bindCopies, factsByReg_getD, h1, copyFacts]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, inSet_add, h2 r, List.map_cons,
          List.contains_cons]

/-- `bindStep` from the last binding to the first. -/
private def bindGo (byReg : OptimizeProofs.NatTrie (List RegFact)) :
    List (VReg × VReg) → List RegFact → Nat → List RegFact × Nat
  | [], copies, seen => (copies, seen)
  | (d, s) :: rest, copies, seen =>
    if inSet seen d then bindGo byReg rest copies seen
    else
      match (byReg.get s).getD [] with
      | [] => bindGo byReg rest copies (seen ||| (1 <<< d))
      | f :: fs => bindGo byReg rest ((f :: fs).map (·.atReg d) ++ copies) (seen ||| (1 <<< d))

private theorem bindGo_eq (byReg : OptimizeProofs.NatTrie (List RegFact)) (bs : List (VReg × VReg))
    (copies : List RegFact) (seen : Nat) :
    bindGo byReg bs copies seen = bs.foldl (fun acc b => bindStep byReg b acc) (copies, seen) := by
  induction bs generalizing copies seen with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨d, s⟩ := b
    have hstep : bindStep byReg (d, s) (copies, seen) =
        if inSet seen d then (copies, seen)
        else (((byReg.get s).getD []).map (fun f => f.atReg d) ++ copies, seen ||| (1 <<< d)) := rfl
    rw [List.foldl_cons, hstep]
    unfold bindGo
    by_cases h : inSet seen d
    · simp only [h, ↓reduceIte, ih]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      split <;> rename_i hb <;> rw [ih, hb] <;> rfl

/-- `bindFacts` of the list with itself or another, with the lookups in tables. -/
private def bindFactsTable (original fs : List RegFact) (bs : List (VReg × VReg)) : List RegFact :=
  let acc := bindGo (factsByReg original) bs.reverse [] 0
  fs.filter (fun f => match f.reg? with | some r => !inSet acc.2 r | none => true) ++ acc.1

private theorem bindFactsTable_eq (original fs : List RegFact) (bs : List (VReg × VReg)) :
    bindFactsTable original fs bs = bindFacts original fs bs := by
  obtain ⟨h1, h2⟩ := bindStep_spec original bs
  rw [bindFacts_split]
  unfold bindFactsTable
  rw [bindGo_eq, List.foldl_reverse]
  dsimp only
  rw [h1]
  congr 1
  apply List.filter_congr
  intro f _
  unfold survives
  cases f.reg? with
  | none => rfl
  | some r => simp only [h2 r]

/-! A join of Core brings thousands of facts and names few of them as sources. The compiled form keeps a table of
those only, and the registers written so far in a hash set. The definition above stays: the kernel reduces it. -/

/-- The facts about each register of `want`, in the order of the list. -/
private def factsOfSources (want : Std.HashSet VReg) (fs : List RegFact) : Std.HashMap VReg (List RegFact) :=
  fs.foldr (fun f m =>
    match f.reg? with
    | some r => if want.contains r then m.insert r (f :: m.getD r []) else m
    | none => m) ∅

private theorem factsOfSources_getD (want : Std.HashSet VReg) (fs : List RegFact) (s : VReg)
    (hs : want.contains s = true) :
    (factsOfSources want fs).getD s [] = fs.filter (fun f => f.reg? == some s) := by
  induction fs with
  | nil => simp [factsOfSources]
  | cons f fs ih =>
    have hstep : factsOfSources want (f :: fs) = match f.reg? with
        | some r => if want.contains r then
            (factsOfSources want fs).insert r (f :: (factsOfSources want fs).getD r [])
          else factsOfSources want fs
        | none => factsOfSources want fs := rfl
    rw [hstep]
    cases hf : f.reg? with
    | none => simp [ih, hf]
    | some r =>
      dsimp only
      by_cases h : r = s
      · subst h; rw [ite_eq_left hs]; simp [ih, hf]
      · by_cases hr : want.contains r = true
        · rw [ite_eq_left hr]; simp [Std.HashMap.getD_insert, ih, hf, h]
        · rw [ite_eq_right hr]; simp [ih, hf, h]

private def bindHash (byReg : Std.HashMap VReg (List RegFact)) (b : VReg × VReg)
    (acc : List RegFact × Std.HashSet VReg) : List RegFact × Std.HashSet VReg :=
  if acc.2.contains b.1 then acc
  else ((byReg.getD b.2 []).map (fun f => f.atReg b.1) ++ acc.1, acc.2.insert b.1)

private theorem bindHash_spec (original : List RegFact) (byReg : Std.HashMap VReg (List RegFact))
    (bs : List (VReg × VReg))
    (hb : ∀ b ∈ bs, byReg.getD b.2 [] = original.filter (fun f => f.reg? == some b.2)) :
    (bs.foldr (bindHash byReg) ([], ∅)).1 = bindCopies original bs ∧
      ∀ r, (bs.foldr (bindHash byReg) ([], ∅)).2.contains r = (bs.map (·.1)).contains r := by
  induction bs with
  | nil => simp [bindCopies]
  | cons b rest ih =>
    obtain ⟨d, s⟩ := b
    obtain ⟨h1, h2⟩ := ih fun b hm => hb b (List.mem_cons_of_mem _ hm)
    have hs := hb (d, s) List.mem_cons_self
    rw [List.foldr_cons]
    generalize hacc : rest.foldr (bindHash byReg) ([], ∅) = acc at h1 h2 ⊢
    unfold bindHash
    simp only [h2 d]
    by_cases hd : (rest.map (·.1)).contains d
    · refine ⟨by simp only [hd, ↓reduceIte, bindCopies, List.nil_append, h1], fun r => ?_⟩
      simp only [hd, ↓reduceIte, h2 r, List.map_cons, List.contains_cons]
      by_cases h : r = d
      · subst h; simpa using hd
      · simp [beq_false_of_ne h]
    · refine ⟨?_, fun r => ?_⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, bindCopies, hs, h1, copyFacts]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, Std.HashSet.contains_insert, h2 r, List.map_cons,
          List.contains_cons]
        rw [BEq.comm]

private def bindFactsHash (original fs : List RegFact) (bs : List (VReg × VReg)) : List RegFact :=
  match bs with
  | [] => fs
  | _ :: _ =>
    let byReg := factsOfSources (Std.HashSet.ofList (bs.map (·.2))) original
    let acc := bs.foldr (bindHash byReg) ([], ∅)
    fs.filter (fun f => match f.reg? with | some r => !acc.2.contains r | none => true) ++ acc.1

@[csimp] private theorem bindFactsTable_eq_hash : @bindFactsTable = @bindFactsHash := by
  funext original fs bs
  rw [bindFactsTable_eq]
  cases bs with
  | nil => rfl
  | cons b rest =>
    obtain ⟨h1, h2⟩ := bindHash_spec original
      (factsOfSources (Std.HashSet.ofList ((b :: rest).map (·.2))) original) (b :: rest) fun x hx =>
        factsOfSources_getD _ _ _ (by
          rw [Std.HashSet.contains_ofList, List.contains_iff_mem]
          exact List.mem_map_of_mem hx)
    rw [bindFacts_split]
    unfold bindFactsHash
    dsimp only
    rw [h1]
    congr 1
    apply List.filter_congr
    intro f _
    unfold survives
    cases f.reg? with
    | none => rfl
    | some r => simp only [h2 r]

def paramFacts (fs : List RegFact) (ps args : Array VReg) : List RegFact :=
  let base := fs.filter (!·.isBlockLocal)
  bindFactsTable base base (ps.toList.zip args.toList)

theorem paramFacts_eq (fs : List RegFact) (ps args : Array VReg) :
    paramFacts fs ps args = bindFacts (fs.filter (!·.isBlockLocal)) (fs.filter (!·.isBlockLocal))
      (ps.toList.zip args.toList) :=
  bindFactsTable_eq ..

theorem bindFacts_sound {original fs : List RegFact} {st a : IRState}
    (ho : FactsHold original st) (h : FactsHold fs a)
    (hmem : a.mem = st.mem) (hsp : a.stackPtr = st.stackPtr)
    (bs : List (VReg × VReg)) :
    FactsHold (bindFacts original fs bs)
      (bindParallelVals a (bs.map (fun (d, s) => (d, st.vregs s)))) := by
  induction bs generalizing fs a with
  | nil => exact h
  | cons b bs ih =>
    obtain ⟨d, s⟩ := b
    apply ih
    · apply append_sound
      · apply kill_sound h
        · intro r hn
          have hd : r ≠ d := by simpa [eq_comm] using hn
          simp [IRState.setVReg, hd]
        · rfl
        · rfl
      · exact copy_sound ho (IRState.setVReg_same ..) hmem hsp
    · exact hmem
    · exact hsp

theorem param_sound {fs : List RegFact} {st : IRState} (h : FactsHold fs st) (ps args : Array VReg) :
    FactsHold (paramFacts fs ps args) (bindBlockParams ps args st) := by
  have hbase : FactsHold (fs.filter (!·.isBlockLocal)) st :=
    fun f hf => h f (List.mem_filter.mp hf).1
  have he : (ps.toList.zip args.toList).map (fun (d, s) => (d, st.vregs s)) =
      ps.toList.zip (args.toList.map st.vregs) := by
    induction ps.toList generalizing args with
    | nil => simp
    | cons p ps ih =>
      cases ha : args.toList with
      | nil => simp
      | cons a rest =>
        simp only [List.zip_cons_cons, List.map_cons]
        congr 1
        exact ih rest.toArray
  simpa [paramFacts_eq, LowerProofs.bindBlockParams, he] using
    bindFacts_sound hbase hbase rfl rfl (ps.toList.zip args.toList)

structure Edge where
  target : BlockId
  args : Array VReg
  extra : List RegFact := []
  deriving Repr

private def cmpTrueExtra (op : CmpOp) (r : VReg) (k : Int32) : List RegFact :=
  match op with
  | .eq => known r (signExt32 k)
  | .ne => if k == 0 then [.neZero r] else []
  | _ => []

private def cmpFalseExtra (op : CmpOp) (r : VReg) (k : Int32) : List RegFact :=
  match op with
  | .ne => known r (signExt32 k)
  | .eq => if k == 0 then [.neZero r] else []
  | _ => []

def edges : Term → List Edge
  | .jmp b a => [⟨b, a, []⟩]
  | .br r t ta e ea => [⟨t, ta, [.neZero r]⟩, ⟨e, ea, known r 0⟩]
  | .brCmp _ _ _ t ta e ea => [⟨t, ta, []⟩, ⟨e, ea, []⟩]
  | .brCmpImm op r k t ta e ea =>
    [⟨t, ta, cmpTrueExtra op r k⟩, ⟨e, ea, cmpFalseExtra op r k⟩]
  | _ => []

theorem edge_sound {t : Term} {st : IRState} {b args}
    (h : evalIRTerm t st = .jump b args) :
    ∃ edge ∈ edges t, edge.target = b ∧ edge.args = args ∧ FactsHold edge.extra st := by
  have hn : FactsHold [] st := by simp [FactsHold]
  cases t with
  | retTagWord _ _ => simp [evalIRTerm] at h
  | jmp b a =>
    cases h
    exact ⟨⟨b, args, []⟩, by simp [edges], rfl, rfl, hn⟩
  | br r t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    next hne =>
      cases h
      refine ⟨_, List.mem_cons_self, rfl, rfl, ?_⟩
      intro f hf
      have hf : f = .neZero r := List.mem_singleton.mp hf
      subst hf
      simpa [RegFact.Holds] using hne
    next hz =>
      cases h
      refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, ?_⟩
      exact known_sound (by simpa using hz)
  | brCmp op l r t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    all_goals cases h
    · exact ⟨_, List.mem_cons_self, rfl, rfl, hn⟩
    · exact ⟨⟨b, args, []⟩, by simp [edges], rfl, rfl, hn⟩
  | brCmpImm op r k t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    next hc =>
      cases h
      refine ⟨_, List.mem_cons_self, rfl, rfl, ?_⟩
      cases op with
      | eq => exact known_sound (by simpa [CmpOp.evalU64] using hc)
      | ne =>
        dsimp only [cmpTrueExtra]
        split
        next hk0 =>
          have hk0 : k = 0 := eq_of_beq hk0
          subst hk0
          have h0 : signExt32 (0 : Int32) = 0 := by decide
          intro f hf
          have hf : f = .neZero r := List.mem_singleton.mp hf
          subst hf
          simpa [RegFact.Holds, CmpOp.evalU64, h0] using hc
        next => exact hn
      | _ => exact hn
    next hc =>
      cases h
      refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, ?_⟩
      cases op with
      | ne => exact known_sound (by simpa [CmpOp.evalU64] using hc)
      | eq =>
        dsimp only [cmpFalseExtra]
        split
        next hk0 =>
          have hk0 : k = 0 := eq_of_beq hk0
          subst hk0
          have h0 : signExt32 (0 : Int32) = 0 := by decide
          intro f hf
          have hf : f = .neZero r := List.mem_singleton.mp hf
          subst hf
          simpa [RegFact.Holds, CmpOp.evalU64, h0] using hc
        next => exact hn
      | _ => exact hn
  | ret r => cases h
  | unreach => cases h

/-- Only block-entry facts are stored. Statement facts are deterministic folds of final IR. -/
abbrev RegFactsCert := List ((String × BlockId) × List RegFact)

/-- `cert.lookup (name, bid)`, comparing the block number first: most keys share the name, and the
kernel compares strings slowly. -/
def lookupBlock {α : Type} (cert : List ((String × BlockId) × α)) (name : String) (bid : BlockId) : Option α :=
  (cert.find? fun entry => Nat.beq bid entry.1.2 && name == entry.1.1).map (·.2)

def entryFacts (cert : RegFactsCert) (f : Func) (bid : BlockId) : List RegFact :=
  (lookupBlock cert f.name bid).getD []

def atLoc (p : Program) (cert : RegFactsCert) (loc : IRLoc) : List RegFact :=
  match loc.func? p with
  | none => []
  | some f =>
    match findBlock? f.blocks.toList loc.blockId with
    | none => []
    | some b => transferBlock (entryFacts cert f loc.blockId) (b.stmts.toList.take loc.stmtIdx)

abbrev CallSite := String × Array VReg × List RegFact

def scanCalls (fs : List RegFact) : List Stmt → List CallSite
  | [] => []
  | s :: ss =>
    let tail := scanCalls (transferStmt fs s) ss
    match callee? s with
    | some (l, a) => (l, a, fs) :: tail
    | none => tail

private def indexBlocks (f : Func) : Array (Option Block) :=
  let maxId := f.blocks.toList.foldl (fun sz b => max sz b.id) 0
  let size := maxId + 1
  f.blocks.toList.reverse.foldl (fun arr b => arr.set! b.id (some b)) (Array.replicate size none)

/-- The visited set is one natural number: in the kernel an `Array` is a list, and reading and
writing one entry per block made this the largest part of the fact checks. -/
private def reachableBFS (blocks : List Block) (size : Nat) : Nat → List BlockId → Nat → Nat
  | 0, _, vis => vis
  | _, [], vis => vis
  | fuel + 1, bid :: rest, vis =>
    let succs := match findBlock? blocks bid with
      | none => []
      | some b => (edges b.term).map Edge.target
    let (vis', rest') := succs.foldl (fun (v, q) tgt =>
      if tgt < size && !v.testBit tgt then (v ||| (1 <<< tgt), tgt :: q) else (v, q)) (vis, rest)
    reachableBFS blocks size fuel rest' vis'

def reachableSet (f : Func) : Array Bool :=
  let blocks := f.blocks.toList
  let size := blocks.foldl (fun sz b => max sz b.id) 0 + 1
  let vis := reachableBFS blocks size (f.blocks.size + size + 1) [0] 1
  ((List.range size).map vis.testBit).toArray

def useReachFor (nonEmpty : Bool) (f : Func) : Bool :=
  let reach := reachableSet f
  nonEmpty && reach[0]?.getD false &&
    f.blocks.toList.all fun b =>
      !(reach[b.id]?.getD false) ||
      (edges b.term).all fun e =>
        match findBlock? f.blocks.toList e.target with
        | none => true
        | some _ => reach[e.target]?.getD false

def useReach (cert : RegFactsCert) (f : Func) : Bool :=
  useReachFor (!cert.isEmpty) f

theorem useReachFor_zero {nonEmpty : Bool} {f : Func} (h : useReachFor nonEmpty f = true) :
    (reachableSet f)[0]?.getD false = true := by
  unfold useReachFor at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem useReachFor_step {nonEmpty : Bool} {f : Func} {b tb : Block} {e : Edge}
    (h : useReachFor nonEmpty f = true) (hb : b ∈ f.blocks.toList)
    (hr : (reachableSet f)[b.id]?.getD false = true) (he : e ∈ edges b.term)
    (htb : findBlock? f.blocks.toList e.target = some tb) :
    (reachableSet f)[e.target]?.getD false = true := by
  unfold useReachFor at h
  simp only [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2 b hb
  rcases Bool.or_eq_true_iff.mp h1 with hnot | hedges
  · rw [hr] at hnot
    cases hnot
  · have h2 := List.all_eq_true.mp hedges e he
    simpa [htb] using h2

def sites (p : Program) (C : RegFactsCert) : List CallSite :=
  (p.entry :: p.helpers.toList).flatMap fun f =>
    let reach := reachableSet f
    let ur := useReach C f
    f.blocks.toList.flatMap fun b =>
      if ur && !(reach[b.id]?.getD false) then []
      else scanCalls (entryFacts C f b.id) b.stmts.toList

def callsTo (S : List CallSite) (f : Func) : List CallSite :=
  S.filter (·.1 == f.labelPrefix)

def argOK (i : Nat) (m : UInt64) (a : Array VReg) (fs : List RegFact) : Bool :=
  a.toList[i]?.any fun r => hasMask fs r m

def packArgOK (i : Nat) (off : Int16) (m : UInt64) (a : Array VReg) (fs : List RegFact) : Bool :=
  a.toList[i]?.any fun ptr =>
    fs.any fun
      | .packMask p o m' => p == ptr && o == off && (m' &&& m == m')
      | .stackPtrOff p base =>
        p == ptr &&
          fs.any fun
            | .stackSlotMask so m' =>
              decide (so.toInt = base.toInt + off.toInt) && (m' &&& m == m')
            | _ => false
      | _ => false

def supportsMask (ss : List CallSite) (f : Func) (r : VReg) (m : UInt64) : Bool :=
  !ss.isEmpty && listNoDup f.params.toList && decide (r ∈ f.params.toList) &&
    ss.all fun (_, a, fs) =>
      a.size == f.params.size && argOK (f.params.toList.idxOf r) m a fs

def supportsPackMask (ss : List CallSite) (f : Func) (r : VReg) (off : Int16) (m : UInt64) : Bool :=
  !ss.isEmpty && listNoDup f.params.toList && decide (r ∈ f.params.toList) &&
    ss.all fun (_, a, fs) =>
      a.size == f.params.size && packArgOK (f.params.toList.idxOf r) off m a fs

def checkHelperEntry (S : List CallSite) (C : RegFactsCert) (f : Func) : Bool :=
  (entryFacts C f 0).all fun
    | .masked r m => supportsMask (callsTo S f) f r m
    | .packMask r off m => supportsPackMask (callsTo S f) f r off m
    | _ => false

private def unpackLoadPairs (f : Func) : List (VReg × Int16) :=
  match findBlock? f.blocks.toList 0 with
  | none => []
  | some b0 =>
    (b0.stmts.toList.filterMap fun
      | .load .b8 _ ptr off => if f.params.toList.contains ptr then some (ptr, off) else none
      | _ => none).eraseDups

def computeHelperEntryFacts (p : Program) (S : List CallSite) (f : Func)
    (ins : List (List RegFact)) : List RegFact :=
  if f.name == p.entry.name then [] else
    let ss := callsTo S f
    let regFs := f.params.toList.flatMap fun r => andFacts r fun m =>
      supportsMask ss f r m && ins.all fun xs => factImplied xs (.masked r m)
    let packFs := (unpackLoadPairs f).flatMap fun (ptr, off) =>
      (([0xff, 0xffff, 0xffffffff] : List UInt64).find? fun m =>
        supportsPackMask ss f ptr off m && ins.all fun xs => factImplied xs (.packMask ptr off m))
        |>.toList.map (.packMask ptr off)
    regFs ++ packFs

def checkFunc (cert : RegFactsCert) (f : Func) : Bool :=
  let reach := reachableSet f
  let ur := useReach cert f
  f.blocks.toList.all fun b =>
    (ur && !(reach[b.id]?.getD false)) ||
    (edges b.term).all fun e =>
      match findBlock? f.blocks.toList e.target with
      | none => true
      | some tb =>
        let out := paramFacts (transferBlock (entryFacts cert f b.id) b.stmts.toList ++ e.extra)
          tb.params e.args
        (entryFacts cert f e.target).all (factImplied out)

/-! The facts at the end of a block and those at the start of the next one are both long in Core, and `checkFunc`
looks each of the second up in the first. The compiled form asks a hash set and a table by register. -/

private def factsAbout (fs : List RegFact) : Std.HashMap VReg (List RegFact) :=
  fs.foldr (fun f m =>
    match f.reg? with
    | some r => m.insert r (f :: m.getD r [])
    | none => m) ∅

private theorem factsAbout_getD (fs : List RegFact) (r : VReg) :
    (factsAbout fs).getD r [] = fs.filter (fun f => f.reg? == some r) := by
  induction fs with
  | nil => simp [factsAbout]
  | cons f fs ih =>
    have hstep : factsAbout (f :: fs) = match f.reg? with
        | some r => (factsAbout fs).insert r (f :: (factsAbout fs).getD r [])
        | none => factsAbout fs := rfl
    rw [hstep]
    cases hf : f.reg? with
    | none => simp [ih, hf]
    | some q =>
      by_cases h : q = r
      · subst h; simp [ih, hf]
      · simp [Std.HashMap.getD_insert, ih, hf, h]

private theorem hasMask_about (fs : List RegFact) (r : VReg) (m : UInt64) :
    hasMask ((factsAbout fs).getD r []) r m = hasMask fs r m := by
  unfold hasMask
  rw [factsAbout_getD, List.any_filter]
  congr 1
  funext f
  cases f <;> simp [RegFact.reg?]

/-- Whether `fs` implies each fact of `gs`. -/
private def allImplied (fs gs : List RegFact) : Bool := gs.all (factImplied fs)

private def allImpliedFast (fs gs : List RegFact) : Bool :=
  gs.isEmpty ||
    let all := Std.HashSet.ofList fs
    let regs := factsAbout fs
    gs.all fun
      | .masked r m => hasMask (regs.getD r []) r m
      | f => all.contains f

@[csimp] private theorem allImplied_eq_fast : @allImplied = @allImpliedFast := by
  funext fs gs
  unfold allImplied allImpliedFast
  cases gs with
  | nil => rfl
  | cons g gs =>
    rw [List.isEmpty_cons, Bool.false_or]
    dsimp only
    congr 1
    funext f
    cases f <;> simp [factImplied, hasMask_about, Std.HashSet.contains_ofList]

private def checkFuncFast (cert : RegFactsCert) (f : Func) : Bool :=
  let reach := reachableSet f
  let ur := useReach cert f
  f.blocks.toList.all fun b =>
    (ur && !(reach[b.id]?.getD false)) ||
    let after := transferBlock (entryFacts cert f b.id) b.stmts.toList
    (edges b.term).all fun e =>
      match findBlock? f.blocks.toList e.target with
      | none => true
      | some tb =>
        allImplied (paramFacts (after ++ e.extra) tb.params e.args) (entryFacts cert f e.target)

@[csimp] private theorem checkFunc_eq_fast : @checkFunc = @checkFuncFast := rfl

def checkRegFacts (p : Program) (cert : RegFactsCert) : Bool :=
  let S := sites p cert
  ((entryFacts cert p.entry 0).isEmpty && checkFunc cert p.entry) &&
    p.helpers.toList.all fun f => checkFunc cert f && checkHelperEntry S cert f

private def uniqueFactsFast (fs : List RegFact) : List RegFact :=
  let size := fs.foldl (fun sz fact => max sz (fact.reg + 1)) 0
  let step (st : Array (List RegFact) × List RegFact) (fact : RegFact) :
      Array (List RegFact) × List RegFact :=
    let values := st.1[fact.reg]?.getD []
    if values.contains fact then st
    else (st.1.set! fact.reg (fact :: values), fact :: st.2)
  (fs.foldl step (Array.replicate size [], [])).2.reverse

private def scanAndTransferAux (fs : List RegFact) (acc : List CallSite) :
    List Stmt → List RegFact × List CallSite
  | [] => (fs, acc.reverse)
  | s :: rest =>
    let acc' := match callee? s with
      | some (l, a) => (l, a, fs) :: acc
      | none => acc
    scanAndTransferAux (transferStmt fs s) acc' rest

private def scanAndTransfer (fs0 : List RegFact) (ss : List Stmt) :
    List RegFact × List CallSite :=
  scanAndTransferAux fs0 [] ss

private def bytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then bytesLt as bs else a < b

private def strLt (a b : String) : Bool :=
  bytesLt a.toUTF8.data.toList b.toUTF8.data.toList

private def mergeLabelsAux : Nat → List (String × Nat) → List (String × Nat) →
    List (String × Nat)
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if strLt x.1 y.1 then x :: mergeLabelsAux n xs (y :: ys)
    else if strLt y.1 x.1 then y :: mergeLabelsAux n (x :: xs) ys
    else (if x.2 ≤ y.2 then x else y) :: mergeLabelsAux n xs ys

private def mergePass : List (List (String × Nat)) → List (List (String × Nat))
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    mergeLabelsAux (x.length + y.length) x y :: mergePass rest

private def sortLabelsAux : Nat → List (List (String × Nat)) → List (String × Nat)
  | _, [] => []
  | _, [xs] => xs
  | 0, xss => xss.flatten
  | n + 1, xss => sortLabelsAux n (mergePass xss)

private def sortLabels (xs : List (String × Nat)) : Array (String × Nat) :=
  (sortLabelsAux (xs.length + 1) (xs.map fun x => [x])).toArray

private def bsearchLabelAux (tbl : Array (String × Nat)) (lbl : String) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := (lo + hi) / 2
      match tbl[mid]? with
      | none => none
      | some (k, v) =>
        if lbl == k then some v
        else if strLt lbl k then bsearchLabelAux tbl lbl fuel lo mid
        else bsearchLabelAux tbl lbl fuel (mid + 1) hi

private def lookupLabel (tbl : Array (String × Nat)) (lbl : String) : Option Nat :=
  bsearchLabelAux tbl lbl (tbl.size + 1) 0 tbl.size

private def mergeNatAux {α : Type} :
    Nat → List (Nat × α) → List (Nat × α) → List (Nat × α)
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: mergeNatAux n xs (y :: ys)
    else y :: mergeNatAux n (x :: xs) ys

private def mergeNatPass {α : Type} : List (List (Nat × α)) → List (List (Nat × α))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeNatAux (x.length + y.length) x y :: mergeNatPass rest

private def sortNatAux {α : Type} : Nat → List (List (Nat × α)) → List (Nat × α)
  | _, [] => []
  | _, [xs] => xs
  | 0, xss => xss.flatten
  | n + 1, xss => sortNatAux n (mergeNatPass xss)

private def groupByNatAux {α : Type} :
    List (Nat × α) → List (Nat × List α) → Array (Nat × List α)
  | [], [] => #[]
  | [], (k0, vs) :: acc => ((k0, vs.reverse) :: acc).reverse.toArray
  | (k, v) :: rest, (k0, vs) :: acc =>
    if k == k0 then groupByNatAux rest ((k0, v :: vs) :: acc)
    else groupByNatAux rest ((k, [v]) :: (k0, vs.reverse) :: acc)
  | (k, v) :: rest, [] => groupByNatAux rest [(k, [v])]

private def groupByNat {α : Type} (xs : List (Nat × α)) : Array (Nat × List α) :=
  let sorted := sortNatAux (xs.length + 1) (xs.map fun x => [x])
  groupByNatAux sorted []

private def lookupNatAux {α : Type} (tbl : Array (Nat × List α)) (key : Nat) :
    Nat → Nat → Nat → List α
  | 0, _, _ => []
  | fuel + 1, lo, hi =>
    if lo ≥ hi then []
    else
      let mid := (lo + hi) / 2
      match tbl[mid]? with
      | none => []
      | some (k, v) =>
        if key == k then v
        else if key < k then lookupNatAux tbl key fuel lo mid
        else lookupNatAux tbl key fuel (mid + 1) hi

private def lookupNat {α : Type} (tbl : Array (Nat × List α)) (key : Nat) : List α :=
  lookupNatAux tbl key (tbl.size + 1) 0 tbl.size

private def stmtUseRegs : Stmt → List VReg
  | .constImm _ _ | .constRodata _ _ | .loadStack _ _ _ | .storeStackImm _ _ _
  | .stackAddr _ _ | .alloc _ _ => []
  | .mov _ s | .binImm _ _ s _ | .neg64 _ s | .load _ _ s _
  | .storeImm _ s _ _ | .storeStack _ _ s | .rodataLoad _ _ s _ _ => [s]
  | .binOp _ _ l r | .cmp _ _ l r | .store _ l _ r => [l, r]
  | .syscall _ _ args | .call _ _ args | .callTagWord _ _ _ args => args.toList

private def termUseRegs : Term → List VReg
  | .jmp _ args => args.toList
  | .br c _ tArgs _ eArgs => c :: (tArgs.toList ++ eArgs.toList)
  | .brCmp _ l r _ tArgs _ eArgs => l :: r :: (tArgs.toList ++ eArgs.toList)
  | .brCmpImm _ l _ _ tArgs _ eArgs => l :: (tArgs.toList ++ eArgs.toList)
  | .ret v => [v]
  | .unreach => []
  | .retTagWord t w => [t, w]

/-- The sizes of the stack buffers `f` allocates. The statement holds the size as an immediate, so the register with
    the source's size is read by no statement and only this list keeps its fact. -/
private def candidateAllocSizes (f : Func) : List Nat :=
  f.blocks.toList.flatMap fun b => b.stmts.toList.filterMap fun
    | .alloc _ size => some size.toInt.toNat
    | _ => none

/-- Registers that can be read across a basic-block boundary in `f`: function params, block
    params, any register read in a block before being defined in that block, and stack-allocation
    size constants matching candidate allocation sizes in `f`. Dropping facts for strictly
    block-local dead temporaries at block entries shrinks fixpoint sets dramatically without
    losing any cross-block fact, and `checkRegFacts` independently validates the result. -/
private def crossBlockKeepRegs (f : Func) : Option (Array Bool) :=
  if f.blocks.size ≤ 8 then none
  else
    let maxReg := f.blocks.toList.foldl (fun mx b =>
      let mx1 := b.params.toList.foldl max mx
      let mx2 := b.stmts.toList.foldl (fun m s =>
        let m' := s.defRegs.foldl max m
        (stmtUseRegs s).foldl max m') mx1
      (termUseRegs b.term).foldl max mx2) (f.params.toList.foldl max 0)
    let init := Array.replicate (maxReg + 1) false
    let withFParams := f.params.toList.foldl (fun arr r => arr.set! r true) init
    let allocSizes := candidateAllocSizes f
    some (f.blocks.toList.foldl (fun keep b =>
      let keep1 := b.params.toList.foldl (fun arr r => arr.set! r true) keep
      let (keep2, defs) := b.stmts.toList.foldl (fun (kp, defs) s =>
        let kp0 := match s with
          | .constImm d w =>
            if 0 < w.toNat && allocSizes.contains (((w.toNat + 7) / 8) * 8) then kp.set! d true else kp
          | _ => kp
        let kp' := (stmtUseRegs s).foldl (fun a u =>
          if defs.contains u then a else a.set! u true) kp0
        let defs' := s.defRegs ++ defs
        (kp', defs')) (keep1, b.params.toList)
      (termUseRegs b.term).foldl (fun a u =>
        if defs.contains u then a else a.set! u true) keep2) withFParams)

private def intersectFactsFast (first : List RegFact) (rest : List (List RegFact)) : List RegFact :=
  match rest with
  | [] => first
  | _ =>
    let maxReg := first.foldl (fun sz fact => max sz (fact.reg + 1)) 0
    let firstBuckets := first.foldl (fun arr fact =>
      if fact.reg < maxReg then arr.set! fact.reg (fact :: arr[fact.reg]!) else arr)
      (Array.replicate maxReg [])
    let buckets := rest.map fun xs =>
      xs.foldl (fun arr fact =>
        if fact.reg < maxReg then arr.set! fact.reg (fact :: arr[fact.reg]!) else arr)
        (Array.replicate maxReg [])
    let exact := first.filter fun fact =>
      buckets.all fun arr => factImplied (arr[fact.reg]?.getD []) fact
    let exactHas := exact.foldl (fun arr fact =>
      if fact.reg < maxReg then arr.set! fact.reg true else arr) (Array.replicate maxReg false)
    let widened := first.filterMap fun fact =>
      match fact with
      | .eqImm r _ | .isBit r | .masked r _ =>
        if exactHas[r]?.getD false then none
        else
          let cur := firstBuckets[r]?.getD []
          (([1, 0xff, 0xffff, 0xffffffff] : List UInt64).find? fun m =>
            hasMask cur r m && buckets.all fun arr => hasMask (arr[r]?.getD []) r m)
            |>.map (.masked r)
      | _ => none
    exact ++ widened

/-- The calls of a function by callee, each with the facts at its place. `ent` has the facts at the entry of each
    block. -/
private def callsOfFunc (labelTbl : Array (String × Nat)) (rpo : List Block) (ent : Array (List RegFact)) :
    Array (Nat × List CallSite) :=
  groupByNat <| List.reverse <| rpo.foldl (init := []) fun calls b =>
    if b.stmts.toList.any fun s => (callee? s).isSome then
      (scanAndTransfer (ent[b.id]?.getD []) b.stmts.toList).2.foldl (fun acc site =>
        match lookupLabel labelTbl site.1 with
        | some ci => (ci, site) :: acc
        | none => acc) calls
    else calls

private def upsertEdgeFacts (k : Nat) (v : List RegFact) :
    List (Nat × List RegFact) → List (Nat × List RegFact)
  | [] => [(k, v)]
  | (k0, v0) :: rest =>
    if k0 == k then (k, v) :: rest else (k0, v0) :: upsertEdgeFacts k v rest

private def computeBlockEntry (optimistic : Bool) (fi : Nat) (f : Func)
    (incomingSites : List CallSite) (bid : Nat) (edgeList : List (Nat × List RegFact)) :
    List RegFact :=
  let ins := edgeList.map Prod.snd
  let fs :=
    if bid == 0 then
      if fi == 0 then [] else
        let regFs := f.params.toList.flatMap fun r => andFacts r fun m =>
          supportsMask incomingSites f r m &&
            ins.all fun xs => factImplied xs (.masked r m)
        let packFs := (unpackLoadPairs f).flatMap fun (ptr, off) =>
          (([0xff, 0xffff, 0xffffffff] : List UInt64).find? fun m =>
            supportsPackMask incomingSites f ptr off m &&
              ins.all fun xs => factImplied xs (.packMask ptr off m))
            |>.toList.map (.packMask ptr off)
        regFs ++ packFs
    else if optimistic then ins.flatten
    else match ins with
      | [] => []
      | first :: rest => intersectFactsFast first rest
  uniqueFactsFast fs

private def rpoOrderAux (blocks : Array (Option Block)) :
    Nat → List (Nat × List Nat) → Array Bool → List Nat → List Nat
  | 0, _, _, post => post
  | _ + 1, [], _, post => post
  | fuel + 1, (bid, []) :: stack, visited, post =>
    rpoOrderAux blocks fuel stack visited (bid :: post)
  | fuel + 1, (bid, nxt :: rest) :: stack, visited, post =>
    if visited[nxt]?.getD true then
      rpoOrderAux blocks fuel ((bid, rest) :: stack) visited post
    else
      let succs := match blocks[nxt]? with
        | some (some b) => (edges b.term).map (·.target)
        | _ => []
      rpoOrderAux blocks fuel ((nxt, succs) :: (bid, rest) :: stack) (visited.set! nxt true) post

/-- Compute reverse postorder (RPO) of reachable blocks from block 0.
    Purely structural and untrusted (validated by `checkRegFacts`). -/
private def rpoBlocks (f : Func) (blocks : Array (Option Block)) : List Block :=
  let n := blocks.size
  if n == 0 then f.blocks.toList
  else
    let succs0 := match blocks[0]? with
      | some (some b) => (edges b.term).map (·.target)
      | _ => []
    let vis0 := (Array.replicate n false).set! 0 true
    let rpoIds := rpoOrderAux blocks (n * 4 + 16) [(0, succs0)] vis0 []
    rpoIds.filterMap fun id => (blocks[id]?.getD none)

/-- `inc` has, for each block, the facts that arrive on each edge into it. This replaces the ones on the edges out of
    `pred`, whose entry has the facts `entry`. -/
private def sendFacts (blocks : Array (Option Block)) (keepRegs : Option (Array Bool)) (pred : Block)
    (entry : List RegFact) (inc : Array (List (Nat × List RegFact))) : Array (List (Nat × List RegFact)) :=
  let fs := transferBlock entry pred.stmts.toList
  ((edges pred.term).foldl (fun (acc, idx) edge =>
    match blocks[edge.target]? with
    | some (some target) =>
      let rawOut := paramFacts (fs ++ edge.extra) target.params edge.args
      let out := match keepRegs with
        | none => rawOut
        | some kr => rawOut.filter (fun fact => kr[fact.reg]?.getD false)
      let key := pred.id * 4 + idx
      (acc.set! edge.target (upsertEdgeFacts key out (acc[edge.target]?.getD [])), idx + 1)
    | _ => (acc, idx + 1)) (inc, 0)).1

/-- One pass over the blocks of a function. `dirty` marks the blocks whose incoming facts were sent again since their
    last visit; the others keep their entry. The `Bool` of the result says whether an entry changed. -/
private def gaussSeidelPass (optimistic : Bool) (fi : Nat) (f : Func)
    (blocks : Array (Option Block)) (rpo : List Block) (keepRegs : Option (Array Bool))
    (incomingSites : List CallSite) (ent : Array (List RegFact))
    (inc : Array (List (Nat × List RegFact))) (dirty : Array Bool) :
    Array (List RegFact) × Array (List (Nat × List RegFact)) × Array Bool × Bool :=
  rpo.foldl (fun (ent, inc, dirty, changed) b =>
    if !(dirty[b.id]?.getD false) then (ent, inc, dirty, changed)
    else
      let dirty := dirty.set! b.id false
      let entry := computeBlockEntry optimistic fi f incomingSites b.id (inc[b.id]?.getD [])
      if entry == ent[b.id]?.getD [] then (ent, inc, dirty, changed)
      else (ent.set! b.id entry, sendFacts blocks keepRegs b entry inc,
        (edges b.term).foldl (fun acc edge => acc.set! edge.target true) dirty, true))
    (ent, inc, dirty, false)

/-- Passes until one changes no entry. The `Bool` of the result says whether that happened within the fuel. -/
private def gaussSeidelLoop (optimistic : Bool) (fi : Nat) (f : Func)
    (blocks : Array (Option Block)) (rpo : List Block) (keepRegs : Option (Array Bool))
    (incomingSites : List CallSite) :
    Nat → Array (List RegFact) → Array (List (Nat × List RegFact)) → Array Bool → Array (List RegFact) × Bool
  | 0, ent, _, _ => (ent, false)
  | fuel + 1, ent, inc, dirty =>
    let (ent1, inc1, dirty1, changed) :=
      gaussSeidelPass optimistic fi f blocks rpo keepRegs incomingSites ent inc dirty
    if !changed then (ent1, true)
    else gaussSeidelLoop optimistic fi f blocks rpo keepRegs incomingSites fuel ent1 inc1 dirty1

private def convergeFuncFast (optimistic : Bool) (fi : Nat) (f : Func)
    (blocks : Array (Option Block)) (rpo : List Block) (keepRegs : Option (Array Bool))
    (oldEnt : Array (List RegFact)) (incomingSites : List CallSite) :
    Array (List RegFact) × Bool :=
  let inc0 := rpo.foldl (fun inc b => sendFacts blocks keepRegs b (oldEnt[b.id]?.getD []) inc)
    (Array.replicate blocks.size [])
  gaussSeidelLoop optimistic fi f blocks rpo keepRegs incomingSites (blocks.size + 4) oldEnt inc0
    (Array.replicate blocks.size true)

/-- Whether new facts `incomingSites` from the callers leave the entries `ent` of a function as they are, when `ent`
    is the result of a search that came to its end. The callers' facts are read in one place only, the entry of
    block 0, and every other entry follows from the blocks before it. So if block 0 gets the entry it has, the search
    would compute all others again and change none. A function that jumps back to block 0 is always searched again:
    there the entry also depends on the facts on those edges. -/
private def entriesStay (optimistic : Bool) (fi : Nat) (f : Func) (rpo : List Block)
    (ent : Array (List RegFact)) (incomingSites : List CallSite) : Bool :=
  computeBlockEntry optimistic fi f incomingSites 0 [] == ent[0]?.getD [] &&
    rpo.all fun b => (edges b.term).all fun edge => edge.target != 0

/-- Takes one function after the other from the queue, searches its entries and puts its callees back in the queue
    when the facts at its calls changed. `converged` marks the functions whose search came to its end in this phase;
    `entriesStay` says when such a function needs no second one. -/
private def workLoopFast (funcs : Array (Func × Array (Option Block) × List Block × Option (Array Bool)))
    (labelTbl : Array (String × Nat)) (calleesOf callersOf : Array (List Nat))
    (optimistic : Bool) :
    Nat → List Nat → List Nat → Array Bool → Array (Array (List RegFact)) →
    Array (Array (Nat × List CallSite)) → Array Bool → Array (Array (List RegFact))
  | 0, _, _, _, entries, _, _ => entries
  | fuel + 1, queue, back, inQueue, entries, emitted, converged =>
    let pop? := match queue with
      | x :: xs => some (x, xs, back)
      | [] => match back.reverse with
        | x :: xs => some (x, xs, [])
        | [] => none
    match pop? with
    | none => entries
    | some (fi, q', b') =>
      let inQ0 := inQueue.set! fi false
      match funcs[fi]? with
      | none => workLoopFast funcs labelTbl calleesOf callersOf optimistic fuel q' b' inQ0 entries emitted converged
      | some (f, blocks, rpo, keepRegs) =>
        let oldEnt := entries[fi]?.getD #[]
        let incomingSites : List CallSite :=
          if fi == 0 then [] else
            (callersOf[fi]?.getD []).foldl (fun acc caller =>
              acc ++ lookupNat (emitted[caller]?.getD #[]) fi) []
        if converged[fi]?.getD false && entriesStay optimistic fi f rpo oldEnt incomingSites then
          workLoopFast funcs labelTbl calleesOf callersOf optimistic fuel q' b' inQ0 entries emitted converged
        else
          let (newEnt, done) := convergeFuncFast optimistic fi f blocks rpo keepRegs oldEnt incomingSites
          let finalCalls := callsOfFunc labelTbl rpo newEnt
          let (emitted1, inQ2, b2) :=
            if finalCalls != (emitted[fi]?.getD #[]) then
              let em1 := emitted.set! fi finalCalls
              (calleesOf[fi]?.getD []).foldl (fun (e, iq, bk) ci =>
                if !(iq[ci]?.getD false) then (e, iq.set! ci true, ci :: bk) else (e, iq, bk))
                (em1, inQ0, b')
            else (emitted, inQ0, b')
          workLoopFast funcs labelTbl calleesOf callersOf optimistic fuel q' b2 inQ2 (entries.set! fi newEnt)
            emitted1 (converged.set! fi done)

/-- Dependency-driven worklist inference using O(1) array block/function indexing, O(log H)
callee label lookup, RPO Gauss-Seidel intra-procedural convergence, and per-caller binary-searched
callee buckets (`groupByNat`/`lookupNat`). Purely structural so `decide` and `decide +kernel`
both reduce it cleanly. Untrusted: `computeRegFactsBudget` validates the result via `checkRegFacts`. -/
private def inferRegFactsFast (p : Program) (budget : Option Nat := none) : RegFactsCert :=
  let funcs := ((p.entry :: p.helpers.toList).map fun f =>
    let blocks := indexBlocks f
    (f, blocks, rpoBlocks f blocks, crossBlockKeepRegs f)).toArray
  let nFuncs := funcs.size
  let labelPairs := (List.range (nFuncs - 1)).filterMap fun j =>
    match funcs[j + 1]? with
    | some (f, _, _, _) => some (f.labelPrefix, j + 1)
    | none => none
  let labelTbl := sortLabels labelPairs
  let (calleesOf, callersOf) := (List.range nFuncs).foldl (fun (ce, cr) fi =>
    match funcs[fi]? with
    | none => (ce, cr)
    | some (_, _, rpo, _) =>
      let rawCallees := rpo.foldl (fun acc b =>
        b.stmts.toList.foldl (fun acc2 s =>
          match s with
          | .call _ l _ | .callTagWord _ _ l _ =>
            match lookupLabel labelTbl l with
            | some ci => (ci, ()) :: acc2
            | none => acc2
          | _ => acc2) acc) []
      let uniqueCallees := (groupByNat rawCallees).toList.map Prod.fst
      let cr' := uniqueCallees.foldl (fun crAcc ci =>
        crAcc.set! ci (fi :: crAcc[ci]?.getD [])) cr
      (ce.set! fi uniqueCallees, cr')) (Array.replicate nFuncs [], Array.replicate nFuncs [])
  let totalBlocks := funcs.toList.foldl (fun n q => n + q.1.blocks.size) 1
  let maxPops := (budget.getD totalBlocks) * (nFuncs + 1)
  let runPhase (optimistic : Bool) (initEntries : Array (Array (List RegFact))) :
      Array (Array (List RegFact)) :=
    let initEmitted := (List.range nFuncs).foldl (fun em fi =>
      match funcs[fi]? with
      | some (_, _, rpo, _) => em.set! fi (callsOfFunc labelTbl rpo (initEntries[fi]?.getD #[]))
      | none => em) (Array.replicate nFuncs #[])
    workLoopFast funcs labelTbl calleesOf callersOf optimistic maxPops
      (List.range nFuncs) [] (Array.replicate nFuncs true) initEntries initEmitted
      (Array.replicate nFuncs false)
  let emptyEntries := (funcs.toList.map fun (_, blocks, _, _) => Array.replicate blocks.size []).toArray
  let opt := runPhase true emptyEntries
  let cons := runPhase false opt
  ((List.range nFuncs).flatMap fun fi =>
    match funcs[fi]? with
    | none => []
    | some (f, _, _, _) =>
      let ent := cons[fi]?.getD #[]
      f.blocks.toList.map fun b => ((f.name, b.id), ent[b.id]?.getD []))

private def inferRegFactsFuel (p : Program) : Nat → RegFactsCert
  | 0 => []
  | fuel + 1 => inferRegFactsFast p (some (fuel + 1))

/-- Bounded inference is untrusted. Independent validation checks its post-fixpoint.
If the bound is insufficient, the empty entry table remains a conservative certificate. -/
def computeRegFactsBudget (p : Program) (budget : Option Nat := none) : RegFactsCert :=
  let fuel := budget.getD ((p.entry :: p.helpers.toList).foldl (fun n f => n + f.blocks.size) 1)
  let proposed := inferRegFactsFuel p fuel
  if checkRegFacts p proposed then proposed else []

def computeRegFacts (p : Program) : RegFactsCert :=
  computeRegFactsBudget p none

theorem findBlock_mem {bs : List Block} {bid b} (h : findBlock? bs bid = some b) :
    b ∈ bs ∧ b.id = bid := by
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem findHelper_mem {fs : List Func} {lbl f}
    (h : ProgramRefinement.findHelper? fs lbl = some f) : f ∈ fs := by
  exact List.mem_of_find?_eq_some h

theorem scan_mem {xs : List Stmt} {i : Nat} {s l a rest} (fs : List RegFact)
    (hc : callee? s = some (l, a)) (hd : xs.drop i = s :: rest) :
    (l, a, transferBlock fs (xs.take i)) ∈ scanCalls fs xs := by
  induction i generalizing xs fs with
  | zero =>
    simp only [List.drop_zero] at hd
    simp [hd, scanCalls, transferBlock, hc]
  | succ i ih =>
    cases xs with
    | nil => simp at hd
    | cons s xs =>
      have ht := ih (transferStmt fs s) (xs := xs) hd
      simp only [transferBlock, scanCalls, List.take_succ_cons, List.foldl_cons]
      split
      · exact List.mem_cons_of_mem _ ht
      · exact ht

theorem callArg_mask_sound {c : IRCursor} {fs : List RegFact} {a : Array VReg} {i m}
    (hh : FactsHold fs c.st) (ha : argOK i m a fs = true) (hi : i < a.toList.length) :
    let v := (a.toList.map c.st.vregs)[i]'(by simpa using hi)
    v &&& m = v := by
  simp only [argOK, List.getElem?_eq_getElem hi, Option.any_some] at ha
  simpa only [List.getElem_map] using hasMask_sound hh ha

theorem calleeInit_param_mask {c : IRCursor} {f : Func} {b : Block} {a : Array VReg} {r m fs}
    (hh : FactsHold fs c.st) (hn : listNoDup f.params.toList = true)
    (hr : r ∈ f.params.toList) (hz : (a.size == f.params.size) = true)
    (ha : argOK (f.params.toList.idxOf r) m a fs = true) :
    (RegFact.masked r m).Holds (calleeInit c f b a).st := by
  have hi := List.idxOf_lt_length_iff.mpr hr
  have he : f.params.toList.length = (a.toList.map c.st.vregs).length := by
    simp [eq_of_beq hz]
  have hj := hi
  rw [he, List.length_map] at hj
  have hv := callArg_mask_sound (c := c) hh ha hj
  simp only [RegFact.Holds, calleeInit, ProgramRefinement.initFuncIRState]
  rw [← List.getElem_idxOf hi, bindParallelVals_vregs_mem_nodup _ _ _ he hn _ hi]
  exact hv

private theorem int16_bounds_local (o : Int16) : -32768 ≤ o.toInt ∧ o.toInt ≤ 32767 := by
  have hlo := Int16.le_toInt o
  have hhi := Int16.toInt_lt o
  have hmin : (Int16.minValue.toInt : Int) = -32768 := by decide
  have hsz : (Int16.size : Int) = 65536 := by decide
  omega

private theorem signExt16_toInt64_local (o : Int16) :
    (signExt16 o).toInt64.toInt = o.toInt := by
  have ⟨hlo, hhi⟩ := int16_bounds_local o
  unfold signExt16
  rw [Int64.toInt64_toUInt64, Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 18446744073709551616 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem signExt16_add_eq {base off so : Int16}
    (h : so.toInt = base.toInt + off.toInt) :
    signExt16 base + signExt16 off = signExt16 so := by
  have ⟨hblo, hbhi⟩ := int16_bounds_local base
  have ⟨holo, hohi⟩ := int16_bounds_local off
  have hsz : (Int64.size : Int) = 18446744073709551616 := by decide
  have hsum : (signExt16 base + signExt16 off).toInt64.toInt = (signExt16 so).toInt64.toInt := by
    have h1 : (signExt16 base + signExt16 off).toInt64 =
        (signExt16 base).toInt64 + (signExt16 off).toInt64 := rfl
    rw [h1, Int64.toInt_add, signExt16_toInt64_local, signExt16_toInt64_local,
      signExt16_toInt64_local, Int.bmod_eq_of_le (by omega) (by omega), h]
  have hi64 : (signExt16 base + signExt16 off).toInt64 = (signExt16 so).toInt64 :=
    Int64.toInt_inj.mp hsum
  have hbv : (signExt16 base + signExt16 off).toBitVec = (signExt16 so).toBitVec :=
    congrArg Int64.toBitVec hi64
  exact UInt64.eq_of_toBitVec_eq hbv

theorem callArg_pack_mask_sound {c : IRCursor} {fs : List RegFact} {a : Array VReg} {i off m}
    (hh : FactsHold fs c.st) (ha : packArgOK i off m a fs = true) (hi : i < a.toList.length) :
    let v := (a.toList.map c.st.vregs)[i]'(by simpa using hi)
    loadBytes c.st.mem (v + signExt16 off) .b8 &&& m =
      loadBytes c.st.mem (v + signExt16 off) .b8 := by
  simp only [packArgOK, List.getElem?_eq_getElem hi, Option.any_some, List.any_eq_true] at ha
  obtain ⟨g, hg, hok⟩ := ha
  have hgv := hh g hg
  cases g with
  | packMask p o m' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨rfl, rfl⟩, hm⟩ := hok
    simpa only [List.getElem_map] using mask_widen hgv hm
  | stackPtrOff p base =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hok
    obtain ⟨hp, g2, hg2, hok2⟩ := hok
    have hgv2 := hh g2 hg2
    cases g2 with
    | stackSlotMask so m' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok2
      obtain ⟨hsum, hm⟩ := hok2
      have hptr : c.st.vregs a.toList[i] + signExt16 off = c.st.stackPtr + signExt16 so := by
        rw [← hp, hgv, UInt64.add_assoc, signExt16_add_eq hsum]
      simpa only [List.getElem_map, hptr] using mask_widen hgv2 hm
    | _ => simp at hok2
  | _ => simp at hok

theorem calleeInit_pack_mask {c : IRCursor} {f : Func} {b : Block} {a : Array VReg} {r off m fs}
    (hh : FactsHold fs c.st) (hn : listNoDup f.params.toList = true)
    (hr : r ∈ f.params.toList) (hz : (a.size == f.params.size) = true)
    (ha : packArgOK (f.params.toList.idxOf r) off m a fs = true) :
    (RegFact.packMask r off m).Holds (calleeInit c f b a).st := by
  have hi := List.idxOf_lt_length_iff.mpr hr
  have he : f.params.toList.length = (a.toList.map c.st.vregs).length := by
    simp [eq_of_beq hz]
  have hj := hi
  rw [he, List.length_map] at hj
  have hv := callArg_pack_mask_sound (c := c) hh ha hj
  simp only [RegFact.Holds, calleeInit, ProgramRefinement.initFuncIRState]
  rw [← List.getElem_idxOf hi, bindParallelVals_vregs_mem_nodup _ _ _ he hn _ hi]
  simpa [bindParallelVals_mem] using hv

/-- Cursor facts include program membership, a checked function, and the exact statement prefix. -/
def CursorFactsOk (p : Program) (cert : RegFactsCert) (c : IRCursor) : Prop :=
  (c.func ∈ p.entry :: p.helpers.toList ∧ checkFunc cert c.func = true ∧
    (useReach cert c.func = true → (reachableSet c.func)[c.bid]?.getD false = true)) ∧
  ∃ b i,
    findBlock? c.func.blocks.toList c.bid = some b ∧
    c.stmts = b.stmts.toList.drop i ∧ i ≤ b.stmts.size ∧
    FactsHold (transferBlock (entryFacts cert c.func c.bid) (b.stmts.toList.take i)) c.st

def StackFactsOk (p : Program) (cert : RegFactsCert) (cs : List IRCursor) : Prop :=
  ∀ c ∈ cs, CursorFactsOk p cert c

theorem cursor_atLoc {p cert loc c} (h : CursorFactsOk p cert c)
    (hf : loc.func? p = some c.func) (hb : c.bid = loc.blockId)
    {blk : Block} (hblk : findBlock? c.func.blocks.toList c.bid = some blk)
    (hs : c.stmts = blk.stmts.toList.drop loc.stmtIdx) : FactsHold (atLoc p cert loc) c.st := by
  obtain ⟨_, b, i, hfind, hdrop, hi, hh⟩ := h
  have he : b = blk := Option.some.inj (hfind.symm.trans hblk)
  subst b
  have hd := List.drop_eq_drop_iff.mp (hdrop.symm.trans hs)
  have ht : blk.stmts.toList.take i = blk.stmts.toList.take loc.stmtIdx :=
    List.take_eq_take_iff.mpr hd
  simpa [atLoc, hf, ← hb, hblk, ht] using hh

theorem prefix_step {xs : List Stmt} {i : Nat} {s rest} (h : xs.drop i = s :: rest)
    (fs : List RegFact) :
    transferBlock fs (xs.take (i + 1)) = transferStmt (transferBlock fs (xs.take i)) s := by
  simp [List.take_add, h, transferBlock, List.foldl_append]

theorem cursor_stmt {p cert c s rest st'} (h : CursorFactsOk p cert c)
    (hs : c.stmts = s :: rest)
    (htransfer : ∀ fs, FactsHold fs c.st → FactsHold (transferStmt fs s) st') :
    CursorFactsOk p cert { c with stmts := rest, st := st' } := by
  obtain ⟨hc, b, i, hb, hdrop, hi, hh⟩ := h
  have hd : b.stmts.toList.drop i = s :: rest := hdrop.symm.trans hs
  have hlen := congrArg List.length hd
  simp only [List.length_drop, Array.length_toList, List.length_cons] at hlen
  refine ⟨hc, b, i + 1, hb, ?_, by omega, ?_⟩
  · simp [List.drop_add_one_eq_tail_drop, hd]
  · rw [prefix_step hd]
    exact htransfer _ hh

theorem cursor_jump {p cert c blk tb tgt args} (h : CursorFactsOk p cert c)
    (hs : c.stmts = []) (hb : findBlock? c.func.blocks.toList c.bid = some blk)
    (he : evalIRTerm blk.term c.st = .jump tgt args)
    (ht : findBlock? c.func.blocks.toList tgt = some tb) :
    CursorFactsOk p cert { c with
      bid := tgt
      stmts := tb.stmts.toList
      st := LowerProofs.bindBlockParams tb.params args c.st } := by
  obtain ⟨hc, b, i, hf, hd, hi, hh⟩ := h
  have hbb : b = blk := Option.some.inj (hf.symm.trans hb)
  subst b
  have hlen : blk.stmts.toList.length ≤ i := List.drop_eq_nil_iff.mp (hd.symm.trans hs)
  rw [List.take_of_length_le hlen] at hh
  obtain ⟨edge, hedge, htarget, hargs, hextra⟩ := edge_sound he
  obtain ⟨hmem, hid⟩ := findBlock_mem hb
  have hchk := List.all_eq_true.mp hc.2.1 blk hmem
  have hv : (edges blk.term).all (fun e => match findBlock? c.func.blocks.toList e.target with
      | none => true
      | some tb =>
        let out := paramFacts (transferBlock (entryFacts cert c.func blk.id) blk.stmts.toList ++ e.extra)
          tb.params e.args
        (entryFacts cert c.func e.target).all (factImplied out)) = true := by
    rcases Bool.or_eq_true_iff.mp hchk with hskip | hedges
    · obtain ⟨hur, hnot⟩ := Bool.and_eq_true_iff.mp hskip
      have hreach := hc.2.2 hur
      rw [hid, hreach] at hnot
      cases hnot
    · exact hedges
  have hv := List.all_eq_true.mp hv edge hedge
  rw [htarget, hargs, ht] at hv
  dsimp only at hv
  have hout := param_sound (append_sound hh hextra) tb.params args
  refine ⟨⟨hc.1, hc.2.1, fun hur => ?_⟩, tb, 0, ht, rfl, Nat.zero_le _, ?_⟩
  · have hr0 : (reachableSet c.func)[blk.id]?.getD false = true := by
      simpa [hid] using hc.2.2 hur
    exact htarget ▸ useReachFor_step hur hmem hr0 hedge (htarget ▸ ht)
  · intro fact hfact
    have hsub := List.all_eq_true.mp hv fact hfact
    exact factImplied_sound hout (by simpa [hid] using hsub)

theorem IRStep_preserves_facts {p cert c c'} (step : IRStep p c c')
    (h : CursorFactsOk p cert c) : CursorFactsOk p cert c' := by
  cases step with
  | plain hs _ he => exact cursor_stmt h hs (fun _ hh => transfer_sound hh he)
  | syscall hs _ =>
    exact cursor_stmt h hs (fun _ hh => host_sound hh)
  | call hs _ _ _ _ _ =>
    exact cursor_stmt h hs (fun _ hh => host_sound hh)
  | callTagWord hs _ _ _ _ _ =>
    exact cursor_stmt h hs (fun _ hh => callTagWord_sound hh)
  | jump hs hb he ht _ => exact cursor_jump h hs hb he ht

theorem checkHelperEntry_sound {p C c s l a rest f} (b : Block)
    (h : CursorFactsOk p C c) (hs : c.stmts = s :: rest) (hc : callee? s = some (l, a))
    (hf : ProgramRefinement.findHelper? p.helpers.toList l = some f)
    (hz : (a.size == f.params.size) = true)
    (hk : checkHelperEntry (sites p C) C f = true) :
    FactsHold (entryFacts C f 0) (calleeInit c f b a).st := by
  obtain ⟨⟨hmem, _, hreach⟩, blk, i, hb, hd, _, hh⟩ := h
  obtain ⟨hm, hid⟩ := findBlock_mem hb
  have hl : f.labelPrefix = l := by simpa using List.find?_some hf
  subst l
  let fs := transferBlock (entryFacts C c.func c.bid) (blk.stmts.toList.take i)
  have ht : (f.labelPrefix, a, fs) ∈ callsTo (sites p C) f := by
    simp only [callsTo, sites]
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, hmem,
      List.mem_flatMap.mpr ⟨_, hm, ?_⟩⟩, by simp⟩
    split
    next hskip =>
      obtain ⟨hur, hnot⟩ := Bool.and_eq_true_iff.mp hskip
      have hrc := hreach hur
      rw [hid, hrc] at hnot
      cases hnot
    next =>
      rw [hid]
      exact scan_mem _ hc (hd.symm.trans hs)
  intro fact hfact
  have ok := List.all_eq_true.mp hk fact hfact
  cases fact with
  | masked r m =>
    change supportsMask _ _ r m = true at ok
    simp only [supportsMask, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    exact calleeInit_param_mask (c := c) hh ok.1.1.2 ok.1.2 hz (ok.2 _ ht).2
  | packMask r off m =>
    change supportsPackMask _ _ r off m = true at ok
    simp only [supportsPackMask, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    exact calleeInit_pack_mask (c := c) hh ok.1.1.2 ok.1.2 hz (ok.2 _ ht).2
  | _ => contradiction

theorem cursor_entry {p cert f blk st env} (hm : f ∈ p.entry :: p.helpers.toList)
    (hc : checkFunc cert f = true) (hb : findBlock? f.blocks.toList 0 = some blk)
    (he : FactsHold (entryFacts cert f 0) st) :
    CursorFactsOk p cert ⟨f, 0, blk.stmts.toList, st, env⟩ :=
  ⟨⟨hm, hc, fun hu => useReachFor_zero hu⟩, blk, 0, hb, rfl, Nat.zero_le _, he⟩

theorem StackStep_preserves_facts {p cert a b} (hc : checkRegFacts p cert = true)
    (step : StackStep p a b) (h : StackFactsOk p cert a) : StackFactsOk p cert b := by
  cases step with
  | «local» step =>
    intro c hc'
    rcases List.mem_cons.mp hc' with rfl | hm
    · exact IRStep_preserves_facts step (h _ List.mem_cons_self)
    · exact h _ (List.mem_cons_of_mem _ hm)
  | @push _ _ _ _ _ _ _ blk0 hs hf hsize hb =>
    intro c hc'
    rcases List.mem_cons.mp hc' with rfl | hm
    · have hfunc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 _ (findHelper_mem hf)
      obtain ⟨hedge, hcheck⟩ := Bool.and_eq_true_iff.mp hfunc
      exact cursor_entry (List.mem_cons_of_mem _ (findHelper_mem hf)) hedge hb
        (checkHelperEntry_sound blk0 (h _ List.mem_cons_self) hs rfl hf hsize hcheck)
    · exact h _ hm
  | @pushTagWord _ _ _ _ _ _ _ _ blk0 hs hf hsize hb =>
    intro c hc'
    rcases List.mem_cons.mp hc' with rfl | hm
    · have hfunc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 _ (findHelper_mem hf)
      obtain ⟨hedge, hcheck⟩ := Bool.and_eq_true_iff.mp hfunc
      exact cursor_entry (List.mem_cons_of_mem _ (findHelper_mem hf)) hedge hb
        (checkHelperEntry_sound blk0 (h _ List.mem_cons_self) hs rfl hf hsize hcheck)
    · exact h _ hm
  | popTagWord hs hret =>
    intro c hc'
    rcases List.mem_cons.mp hc' with rfl | hm
    · exact cursor_stmt (h _ (List.mem_cons_of_mem _ List.mem_cons_self)) hs
        (fun _ hh => callTagWord_sound hh)
    · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  | pop hs hret =>
    intro c hc'
    rcases List.mem_cons.mp hc' with rfl | hm
    · exact cursor_stmt (h _ (List.mem_cons_of_mem _ List.mem_cons_self)) hs
        (fun _ hh => host_sound hh)
    · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))

theorem StackSegs_preserves_facts {p cert a b} (hc : checkRegFacts p cert = true)
    (steps : StackSegs p a b) (h : StackFactsOk p cert a) : StackFactsOk p cert b := by
  induction steps with
  | refl => exact h
  | step hs _ ih => exact ih (StackStep_preserves_facts hc hs h)

theorem empty_checked (p : Program) : checkRegFacts p [] = true := by
  have hf : ∀ f, checkFunc [] f = true := by
    intro f
    simp only [checkFunc, useReach, useReachFor, List.isEmpty_nil, Bool.not_true, Bool.false_and,
      entryFacts, lookupBlock, List.find?_nil, Option.map_none, Option.getD_none, Bool.false_or, List.all_eq_true]
    intro b _ e _
    split
    · rfl
    · simp
  simp [checkRegFacts, checkHelperEntry, entryFacts, lookupBlock, hf]

theorem compute_checked (p : Program) : checkRegFacts p (computeRegFacts p) = true := by
  unfold computeRegFacts computeRegFactsBudget
  dsimp only
  split
  next h => exact h
  next => exact empty_checked p

/-- Add reachable stack facts to any existing continuation protocol. -/
def withFacts (K : KontSpec) : KontSpec := fun ctx n x ic k ks cs =>
  K ctx n x ic k ks cs ∧ StackFactsOk ctx.target (computeRegFacts ctx.target) (ic :: cs)

theorem withFacts_rel {K ctx n ks x ms ic cs} :
    StateRelWith (withFacts K) ctx n ks x ms ic cs ↔
      StateRelWith K ctx n ks x ms ic cs ∧
        StackFactsOk ctx.target (computeRegFacts ctx.target) (ic :: cs) := by
  constructor
  · rintro ⟨code, env, k, mc, hm, hc, ⟨hk, hf⟩, rest⟩
    exact ⟨⟨code, env, k, mc, hm, hc, hk, rest⟩, hf⟩
  · rintro ⟨⟨code, env, k, mc, hm, hc, hk, rest⟩, hf⟩
    exact ⟨code, env, k, mc, hm, hc, ⟨hk, hf⟩, rest⟩

theorem withFacts_empty {K} (h : EmptyOK K) : EmptyOK (withFacts K) := by
  intro ctx n x ic ks cs hk
  exact h hk.1

theorem lift_simulation {K P ctx n}
    (hc : checkRegFacts ctx.target (computeRegFacts ctx.target) = true)
    (h : NodeSimulationWith K P ctx n) : NodeSimulationWith (withFacts K) P ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨hr, hf⟩ := withFacts_rel.mp hr
  obtain ⟨ht, hn⟩ := h ks x ms ic cs hr hp
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts hc hseg hf⟩⟩

theorem lift_entry {K ctx} (hc : checkRegFacts ctx.target (computeRegFacts ctx.target) = true)
    (h : EntryRelWith K ctx) : EntryRelWith (withFacts K) ctx := by
  intro x code env k mc hm
  obtain ⟨blk, hb, n, hn, hr⟩ := h x code env k mc hm
  refine ⟨blk, hb, n, hn, withFacts_rel.mpr ⟨hr, ?_⟩⟩
  intro c hm
  have he : c = initCursor ctx.target x blk := List.mem_singleton.mp hm
  subst c
  obtain ⟨hroot, _⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hempty, hfunc⟩ := Bool.and_eq_true_iff.mp hroot
  have hnil : entryFacts (computeRegFacts ctx.target) ctx.target.entry 0 = [] := by
    simpa using hempty
  exact cursor_entry List.mem_cons_self hfunc hb (by simp [hnil, FactsHold])

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerRegFacts."

end LeanSVM.Compiler.LowerRegFacts

#print axioms LeanSVM.Compiler.LowerRegFacts.transfer_sound
#print axioms LeanSVM.Compiler.LowerRegFacts.edge_sound
#print axioms LeanSVM.Compiler.LowerRegFacts.IRStep_preserves_facts
#print axioms LeanSVM.Compiler.LowerRegFacts.StackSegs_preserves_facts
#print axioms LeanSVM.Compiler.LowerRegFacts.hasMask_sound
#print axioms LeanSVM.Compiler.LowerRegFacts.scan_mem
#print axioms LeanSVM.Compiler.LowerRegFacts.callArg_mask_sound
#print axioms LeanSVM.Compiler.LowerRegFacts.calleeInit_param_mask
#print axioms LeanSVM.Compiler.LowerRegFacts.checkHelperEntry_sound
