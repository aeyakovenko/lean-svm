/- LeanSVM.Compiler.SpillTransfer (M11a, `#169` / `lean-svm#73`): abstract-interpretation transfer,
   join, block-entry, call, and return soundness over `SpillSafe` / `SpillSafeProofs`. -/
import LeanSVM.Compiler.SpillSafeProofs
import LeanSVM.Compiler.LowerProofs
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Compiler.ProgramBlockRefinement
import LeanSVM.Verify.Hygiene
namespace LeanSVM.Compiler.SpillTransfer
open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.SpillSafeProofs
open LeanSVM.Verify (accPtr SerializedAccSpec accOffsetNat_le_total accOffsetNat_add_stride_le_total
  ValidAccSlot accStride_bounds)
/-! ## 1. Abstract Environment and Lattice Ordering -/
structure SpillEnv where
  entries : List (VReg × SpillVal)
  deriving Repr, BEq, Inhabited
def SpillEnv.getList : List (VReg × SpillVal) → VReg → SpillVal
  | [], _ => .unknown
  | (k, v) :: rest, r => if k == r then v else SpillEnv.getList rest r
def SpillEnv.get (env : SpillEnv) (r : VReg) : SpillVal := SpillEnv.getList env.entries r
def SpillEnv.set (env : SpillEnv) (r : VReg) (v : SpillVal) : SpillEnv := ⟨(r, v) :: env.entries⟩
def SpillEnv.hasWalk (env : SpillEnv) : Bool := env.entries.any fun p => (env.get p.1).isWalk
def SpillEnv.scrubWalk (env : SpillEnv) : SpillEnv :=
  ⟨env.entries.map fun p => (p.1, if p.2.isWalk then .unknown else p.2)⟩
/-- Concrete `IRState` models abstract `SpillEnv` at stack frame `(sp, frameLo)`,
    optionally backed by a validated serialized-input walk invariant (`walk?`).
    When `accClean = true`, memory above `ACC_MEM_LO` still equals `ws.initMem`,
    and when `accClean = false` (after account stores or syscalls), walk values are scrubbed. -/
def SpillEnvModels (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (walk? : Option SpillWalkSpec := none) (accClean : Bool := true)
    (k? : Option Nat := none) : Prop :=
  (st.stackPtr.toNat : Int) = sp ∧
  match walk? with
  | none => ∀ r : VReg, (env.get r).Models sp frameLo (st.vregs r)
  | some ws =>
    (accClean = true → ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → st.mem a = ws.initMem a) ∧
    (env.hasWalk = true → accClean = true) ∧
    ∃ k : Nat, (match k? with | none => True | some k0 => k = k0) ∧ k ≤ ws.accs.length ∧
      ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r)
/-- Decidable partial order on `SpillVal`. -/
def SpillVal.le (a b : SpillVal) : Bool :=
  if a == .bot || b == .unknown || a == b then true
  else match a, b with
  | .accWalk false k1, .accWalk false k2 => k1.le k2
  | .accCountGe m1, .accCountGe m2 => decide (m2 ≤ m1)
  | .accCountGe _, .accCount => true
  | .accIdx d1 false b1, .accIdx d2 false b2 => d1 == d2 && (!b2 || b1)
  | .accDupByte, .range x y | .acc0 .dupByte, .range x y => decide (x ≤ 0 ∧ 255 ≤ y)
  | _, _ => match spillAddr a, spillAddr b with
    | .inputPtr l h, .inputPtr x y => decide (x ≤ l ∧ h ≤ y)
    | .stackPtr bl bh l h, .stackPtr cl ch x y => bl == cl && bh == ch && decide (cl ≤ x ∧ x ≤ l ∧ h ≤ y ∧ y ≤ ch)
    | .purePtrBox m, .purePtrBox n => decide (n ≤ m)
    | .numAccs l h, .numAccs x y => decide (x ≤ l ∧ h ≤ y)
    | .const c, .range x y => decide (x ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ y)
    | .range l h, .range x y | .header _ _ l h, .range x y
    | .header _ _ l h, .header _ _ x y | .bits l h _ _, .range x y => decide (x ≤ l ∧ h ≤ y)
    | .bits l h m v, .bits x y n u => decide (x ≤ l ∧ h ≤ y) && m == n && v == u
    | _, _ => false
def SpillEnv.le (a b : SpillEnv) : Bool := b.entries.all (fun p => SpillVal.le (a.get p.1) (b.get p.1))
theorem spillVal_le_sound (sp frameLo : Int) (a b : SpillVal) (w : UInt64)
    (hLe : SpillVal.le a b = true) (hMod : a.Models sp frameLo w) : b.Models sp frameLo w := by
  unfold SpillVal.le at hLe
  split at hLe
  · rename_i hT
    simp only [Bool.or_eq_true, beq_iff_eq] at hT
    rcases hT with (rfl | rfl) | rfl
    · exact False.elim hMod
    · exact trivial
    · exact hMod
  · split at hLe
    · exfalso
      exact hMod
    · exfalso
      exact hMod
    · exfalso
      exact hMod
    · exfalso
      exact hMod
    · exfalso
      exact hMod
    · exfalso
      exact hMod
    · unfold SpillVal.Models at hMod ⊢
      split at hLe
      all_goals try exact Bool.noConfusion hLe
      all_goals rename_i ha hb
      all_goals rw [ha] at hMod
      all_goals rw [hb]
      all_goals simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
      all_goals try omega
      all_goals try (rcases hMod with rfl
                     omega)
      all_goals try (rcases hMod with ⟨_, _, _, _, _⟩
                     rcases hLe with ⟨⟨rfl, rfl⟩, _⟩
                     omega)
      rcases hMod with ⟨_, _, h3⟩
      rcases hLe with ⟨⟨⟨_, _⟩, rfl⟩, rfl⟩
      exact ⟨by omega, by omega, h3⟩
theorem spillVal_le_sound_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (a b : SpillVal) (w : UInt64)
    (hLe : SpillVal.le a b = true) (hMod : a.ModelsWalk ws k sp frameLo w) :
    b.ModelsWalk ws k sp frameLo w := by
  by_cases ha : a.isWalk = false
  · have hb : b.isWalk = false ∨ b = .unknown := by
      unfold SpillVal.le at hLe
      split at hLe
      · rename_i hT
        simp only [Bool.or_eq_true, beq_iff_eq] at hT
        rcases hT with (rfl | rfl) | rfl
        · exact False.elim hMod
        · exact Or.inr rfl
        · exact Or.inl ha
      · split at hLe
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
        · split at hLe
          all_goals try exact Bool.noConfusion hLe
          all_goals exact Or.inl (by
            cases b
            all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, spillAddr])
    rcases hb with hb | rfl
    · have haM : a.Models sp frameLo w := by
        cases a
        all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.ModelsWalk]
      exact modelsWalk_of_models hb (spillVal_le_sound sp frameLo a b w hLe haM)
    · exact trivial
  · unfold SpillVal.le at hLe
    split at hLe
    · rename_i hT
      simp only [Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with (rfl | rfl) | rfl
      · exact False.elim hMod
      · exact trivial
      · exact hMod
    · split at hLe
      · rename_i k1 k2 _
        cases k1 with
        | atEnd =>
          cases k2 with
          | atEnd => exact hMod
          | atEndIx _ | fixed _ _ | any | inBounds | nonDup | dup => simp [WalkKind.le] at hLe
        | atEndIx m1 =>
          cases k2 with
          | atEnd => exact hMod.2
          | atEndIx m2 =>
            simp only [WalkKind.le, decide_eq_true_eq] at hLe
            exact ⟨Nat.le_trans hLe hMod.1, hMod.2⟩
          | fixed _ _ | any | inBounds | nonDup | dup => simp [WalkKind.le] at hLe
        | fixed i1 m1 =>
          cases k2 with
          | fixed i2 m2 =>
            simp only [WalkKind.le, decide_eq_true_eq] at hLe
            exact ⟨hLe.1 ▸ hMod.1, Nat.le_trans hLe.2 hMod.2.1, hLe.1 ▸ hMod.2.2⟩
          | _ => simp [WalkKind.le] at hLe
        | any | inBounds | nonDup | dup =>
          cases k2 with
          | atEnd | atEndIx _ | fixed _ _ => simp [WalkKind.le] at hLe
          | any | inBounds | nonDup | dup =>
            exact ⟨walkKind_le_sound hLe hMod.1, hMod.2⟩
      · simp only [decide_eq_true_eq] at hLe
        exact ⟨Nat.le_trans hLe hMod.1, hMod.2⟩
      · exact hMod.2
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hLe
        rcases hLe with ⟨rfl, hb2⟩
        simp only [SpillVal.ModelsWalk] at hMod ⊢
        refine ⟨⟨hMod.1.1, fun hb => ?_⟩, hMod.2⟩
        cases hb2 with
        | inl h => simp [h] at hb
        | inr h => exact hMod.1.2 h
      · simp only [decide_eq_true_eq] at hLe
        rcases hMod with ⟨_, rfl⟩
        have h8 := UInt8.toNat_lt (ws.initMem (accPtr ACC_MEM_LO ws.accs k))
        have hBd : (UInt64.ofNat (ws.initMem (accPtr ACC_MEM_LO ws.accs k)).toNat).toNat < 256 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h8 (by decide : 256 < 2 ^ 64))]
          exact h8
        simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
        omega
      · simp only [decide_eq_true_eq] at hLe
        rcases hMod with ⟨_, rfl⟩
        have h8 := UInt8.toNat_lt (ws.initMem (accPtr ACC_MEM_LO ws.accs 0))
        have hBd : (UInt64.ofNat (ws.initMem (accPtr ACC_MEM_LO ws.accs 0)).toNat).toNat < 256 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h8 (by decide : 256 < 2 ^ 64))]
          exact h8
        simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
        omega
      · split at hLe
        all_goals try exact Bool.noConfusion hLe
        all_goals rename_i hAddrA _
        all_goals exfalso
        all_goals exact ha (by
          cases a
          all_goals first
            | rfl
            | (simp only [spillAddr] at hAddrA
               contradiction))
private theorem getList_none (r : VReg) :
    ∀ xs : List (VReg × SpillVal), (∀ v, (r, v) ∉ xs) → SpillEnv.getList xs r = .unknown
  | [], _ => rfl
  | (k, v) :: rest, hNot => by
    have hbeq : (k == r) = false := beq_false_of_ne (fun hk => hNot v (hk ▸ List.mem_cons_self))
    simp only [SpillEnv.getList, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact getList_none r rest (fun v' hm => hNot v' (List.mem_cons_of_mem _ hm))
theorem SpillEnv.scrubWalk_get (env : SpillEnv) (r : VReg) :
    env.scrubWalk.get r = if (env.get r).isWalk then .unknown else env.get r := by
  have go : ∀ xs : List (VReg × SpillVal),
      SpillEnv.getList (xs.map fun p => (p.1, if p.2.isWalk then .unknown else p.2)) r =
        if (SpillEnv.getList xs r).isWalk then .unknown else SpillEnv.getList xs r := by
    intro xs
    induction xs with
    | nil => rfl
    | cons kv rest ih =>
      simp only [List.map_cons, SpillEnv.getList]
      by_cases hEq : (kv.1 == r) = true
      · simp [hEq]
      · simp [hEq, ih]
  exact go env.entries
theorem SpillEnv.hasWalk_of_get_isWalk {env : SpillEnv} {r : VReg}
    (h : (env.get r).isWalk = true) : env.hasWalk = true := by
  by_cases hMem : ∃ v, (r, v) ∈ env.entries
  · rcases hMem with ⟨v, hv⟩
    exact List.any_eq_true.mpr ⟨(r, v), hv, h⟩
  · have hUnk : env.get r = .unknown := getList_none r env.entries (fun v hv => hMem ⟨v, hv⟩)
    rw [hUnk] at h
    exact Bool.noConfusion h
theorem SpillEnv.scrubWalk_hasWalk (env : SpillEnv) : env.scrubWalk.hasWalk = false := by
  cases h : env.scrubWalk.hasWalk
  · rfl
  · obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    rw [env.scrubWalk_get p.1] at hp
    cases hw : (env.get p.1).isWalk
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hp
    · simp only [hw, ↓reduceIte] at hp
      exact Bool.noConfusion hp
theorem SpillEnv.hasWalk_set_false {env : SpillEnv} (hEnv : env.hasWalk = false)
    {d : VReg} {av : SpillVal} (hAv : av.isWalk = false) : (env.set d av).hasWalk = false := by
  cases h : (env.set d av).hasWalk
  · rfl
  · obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    by_cases hpd : p.1 = d
    · subst hpd
      simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, hAv] at hp
    · have hGet : (env.set d av).get p.1 = env.get p.1 := by
        simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hpd)]
      rw [hGet] at hp
      exact absurd (SpillEnv.hasWalk_of_get_isWalk hp) (by simp [hEnv])
private theorem spillVal_le_walk_pres {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {a b : SpillVal} {w : UInt64}
    (hLe : SpillVal.le a b = true) (hMod : a.ModelsWalk ws k sp frameLo w)
    (hWb : b.isWalk = true) : a.isWalk = true := by
  by_cases ha : a.isWalk = false
  · unfold SpillVal.le at hLe
    split at hLe
    · rename_i hT
      simp only [Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with (rfl | rfl) | rfl
      · cases hMod
      · exact Bool.noConfusion hWb
      · simp [ha] at hWb
    · split at hLe
      · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
      · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
      · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
      · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
      · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
      · simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha
      · split at hLe
        all_goals try exact Bool.noConfusion hLe
        all_goals cases b
        all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, spillAddr]
  · cases hwa : a.isWalk
    · exact absurd hwa ha
    · rfl
theorem spillEnv_le_sound_walk (sp frameLo : Int) (a b : SpillEnv) (st : IRState)
    (walk? : Option SpillWalkSpec := none) (accClean : Bool := true) (k? : Option Nat := none)
    (hLe : a.le b = true) (hMod : SpillEnvModels sp frameLo a st walk? accClean k?) :
    SpillEnvModels sp frameLo b st walk? accClean k? := by
  cases walk? with
  | none =>
    refine ⟨hMod.1, fun r => ?_⟩
    by_cases hMem : ∃ v, (r, v) ∈ b.entries
    · rcases hMem with ⟨v, hv⟩
      exact spillVal_le_sound sp frameLo (a.get r) (b.get r) (st.vregs r)
        (List.all_eq_true.mp hLe (r, v) hv) (hMod.2 r)
    · simp [SpillEnv.get, getList_none r b.entries (fun v hv => hMem ⟨v, hv⟩), SpillVal.Models, spillAddr]
  | some ws =>
    obtain ⟨hSp, hMem, hNW, k, hKEq, hk, hRegs⟩ := hMod
    refine ⟨hSp, hMem, fun hb => hNW ?_, k, hKEq, hk, fun r => ?_⟩
    · obtain ⟨p, hpMem, hpW⟩ := List.any_eq_true.mp hb
      exact SpillEnv.hasWalk_of_get_isWalk
        (spillVal_le_walk_pres (List.all_eq_true.mp hLe p hpMem) (hRegs p.1) hpW)
    · by_cases hMemB : ∃ v, (r, v) ∈ b.entries
      · rcases hMemB with ⟨v, hv⟩
        exact spillVal_le_sound_walk ws k sp frameLo (a.get r) (b.get r) (st.vregs r)
          (List.all_eq_true.mp hLe (r, v) hv) (hRegs r)
      · simp [SpillEnv.get, getList_none r b.entries (fun v hv => hMemB ⟨v, hv⟩),
          SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
theorem spillEnvModels_scrubWalk (sp frameLo : Int) (env : SpillEnv) (st st' : IRState)
    (dst? : Option VReg) (walk? : Option SpillWalkSpec := none) (accClean : Bool := true)
    (k? : Option Nat := none)
    (hSp : st'.stackPtr = st.stackPtr)
    (hRegsEq : ∀ r, dst? ≠ some r → st'.vregs r = st.vregs r)
    (hMod : SpillEnvModels sp frameLo env st walk? accClean k?) :
    SpillEnvModels sp frameLo
      ((match dst? with | some d => env.set d .unknown | none => env).scrubWalk) st' walk?
      (if walk?.isSome then false else accClean) k? := by
  let baseEnv := match dst? with | some d => env.set d .unknown | none => env
  have hBaseGet : ∀ r, (dst? ≠ some r → baseEnv.get r = env.get r) ∧
      (dst? = some r → baseEnv.get r = .unknown) := fun r => by
    cases dst? with
    | none => exact ⟨fun _ => rfl, fun h => by cases h⟩
    | some d =>
      constructor
      · intro hNe
        have hrd : d ≠ r := fun h => hNe (congrArg some h)
        simp [baseEnv, SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne hrd]
      · intro hEq
        cases hEq
        simp [baseEnv, SpillEnv.set, SpillEnv.get, SpillEnv.getList]
  cases walk? with
  | none =>
    refine ⟨hSp ▸ hMod.1, fun r => ?_⟩
    rw [SpillEnv.scrubWalk_get]
    cases hW : (baseEnv.get r).isWalk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hd : dst? = some r
      · rw [(hBaseGet r).2 hd]
        exact trivial
      · rw [(hBaseGet r).1 hd, hRegsEq r hd]
        exact hMod.2 r
    · simp only [↓reduceIte]
      exact trivial
  | some ws =>
    obtain ⟨hSp0, _, _, k, hKEq, hk, hRegs⟩ := hMod
    refine ⟨hSp ▸ hSp0, fun hF => Bool.noConfusion hF,
      fun hHW => absurd (baseEnv.scrubWalk_hasWalk ▸ hHW) (by decide), k, hKEq, hk, fun r => ?_⟩
    rw [SpillEnv.scrubWalk_get]
    cases hW : (baseEnv.get r).isWalk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hd : dst? = some r
      · rw [(hBaseGet r).2 hd]
        exact trivial
      · rw [(hBaseGet r).1 hd, hRegsEq r hd]
        exact hRegs r
    · simp only [↓reduceIte]
      exact trivial
theorem spillEnv_le_sound (sp frameLo : Int) (a b : SpillEnv) (st : IRState)
    (hLe : a.le b = true) (hMod : SpillEnvModels sp frameLo a st) : SpillEnvModels sp frameLo b st :=
  spillEnv_le_sound_walk sp frameLo a b st none true none hLe hMod
/-! ## 2. Join Soundness (`spillJoin_sound`) -/
def spillValJoin (a b : SpillVal) (widen : Bool := false) : SpillVal :=
  if a == .bot then b else if b == .bot || a == b then a else
  match spillAddr a, spillAddr b with
  | .numAccs l h, .numAccs x y => .numAccs (min l x) (max h y)
  | .inputPtr l h, .inputPtr x y => if !widen || l == h then .inputPtr (min l x) (max h y)
      else if l ≤ x && y ≤ h then .inputPtr l h else .unknown
  | .stackPtr bl bh l h, .stackPtr cl ch x y => if bl == cl && bh == ch && bl ≤ min l x && max h y ≤ bh then
      .stackPtr bl bh (min l x) (max h y) else .unknown
  | .purePtrBox m, .purePtrBox n => .purePtrBox (min m n)
  | .const _, .const _ | .range .., .const _ | .const _, .range .. | .range .., .range .. =>
      .range (if widen && (spillRange b).1 < (spillRange a).1 then 0 else min (spillRange a).1 (spillRange b).1)
        (if widen && (spillRange b).2 > (spillRange a).2 then 2 ^ 64 - 1 else max (spillRange a).2 (spillRange b).2)
  | _, _ => .unknown
def SpillEnv.join (a b : SpillEnv) (widen : Bool := false) : SpillEnv :=
  ⟨a.entries.map (fun p => (p.1, spillValJoin (a.get p.1) (b.get p.1) widen))⟩
theorem spillVal_join_sound (sp frameLo : Int) (a b : SpillVal) (w : UInt64) (widen : Bool := false)
    (hBranch : a.Models sp frameLo w ∨ b.Models sp frameLo w) : (spillValJoin a b widen).Models sp frameLo w := by
  have _ := w.toNat_lt
  unfold spillValJoin
  split
  · rename_i hB
    rw [beq_iff_eq.mp hB] at hBranch
    exact hBranch.elim False.elim id
  · split
    · rename_i hT
      simp only [Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with rfl | rfl
      · exact hBranch.elim id False.elim
      · exact hBranch.elim id id
    · split
      all_goals try exact trivial
      all_goals rename_i ha hb
      all_goals try (split
                     all_goals try exact trivial
                     all_goals try split
                     all_goals try exact trivial)
      all_goals try (simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
                     try rcases ‹(_ ∧ _) ∧ _› with ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩
                     unfold SpillVal.Models at hBranch ⊢
                     rw [ha, hb] at hBranch
                     simp only [spillAddr] at hBranch ⊢
                     omega)
      all_goals (rcases hBranch with hMod | hMod
                 all_goals have _ := spillRange_models sp frameLo _ w hMod
                 all_goals simp only [SpillVal.Models, spillAddr]
                 all_goals try split
                 all_goals try split
                 all_goals omega)
private theorem getList_map_or (f : VReg → SpillVal) (r : VReg) :
    ∀ xs : List (VReg × SpillVal), SpillEnv.getList (xs.map fun p => (p.1, f p.1)) r = f r ∨
      SpillEnv.getList (xs.map fun p => (p.1, f p.1)) r = .unknown
  | [] => Or.inr rfl
  | (k, _) :: rest => by
    simp only [List.map_cons, SpillEnv.getList]
    by_cases hkr : k = r
    · exact Or.inl (by simp [hkr])
    · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte]
      exact getList_map_or f r rest
/-- Pointwise join soundness lifted to `SpillEnv`: both left and right branches model `a.join b`. -/
theorem spillJoin_sound (sp frameLo : Int) (a b : SpillEnv) (st : IRState) (widen : Bool := false)
    (hBranch : SpillEnvModels sp frameLo a st ∨ SpillEnvModels sp frameLo b st) :
    SpillEnvModels sp frameLo (a.join b widen) st := by
  refine ⟨hBranch.elim And.left And.left, fun r => ?_⟩
  rcases getList_map_or (fun k => spillValJoin (a.get k) (b.get k) widen) r a.entries with hEq | hUnk
  · rw [SpillEnv.get, SpillEnv.join, hEq]
    exact spillVal_join_sound sp frameLo (a.get r) (b.get r) (st.vregs r) widen (hBranch.imp (·.2 r) (·.2 r))
  · rw [SpillEnv.get, SpillEnv.join, hUnk]
    exact trivial
/-! ## 3. Statement Transfer and Write Safety (`checkSpillStmt`, `spillTransfer_sound`) -/
private theorem toNat_add_signExt16 (w : UInt64) (off : Int16)
    (hLo : 0 ≤ (w.toNat : Int) + off.toInt) (hHi : (w.toNat : Int) + off.toInt < 2 ^ 64) :
    ((w + signExt16 off).toNat : Int) = (w.toNat : Int) + off.toInt := by
  have hExt : (signExt16 off).toNat = (off.toInt % (2 ^ 64 : Int)).toNat := by
    simp [signExt16, Int64.ofInt, UInt64.toNat]
  have ⟨_, _⟩ := And.intro off.le_toInt off.toInt_lt
  rw [UInt64.toNat_add, hExt]
  by_cases hN : 0 ≤ off.toInt
  · rw [Int.emod_eq_of_lt hN (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hM : off.toInt % (2 ^ 64 : Int) = 2 ^ 64 + off.toInt := by
      rw [← Int.add_emod_right off.toInt (2 ^ 64), Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hS : w.toNat + ((2 ^ 64 : Int) + off.toInt).toNat = 2 ^ 64 + ((w.toNat : Int) + off.toInt).toNat := by omega
    rw [hM, hS, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
def spillShiftAddrRange (spLo spHi : Int) (p : SpillVal) (off : Int16) : SpillVal :=
  match p with
  | .accWalk false kind =>
    let d := off.toInt
    if 0 ≤ d && d < kind.maxOff then .accWalkOff kind d else .unknown
  | _ => match spillAddr p with
    | .inputPtr l h => if 0 ≤ 0x400000000 + l + off.toInt && 0x400000000 + h + off.toInt < 2 ^ 64 then
        .inputPtr (l + off.toInt) (h + off.toInt) else .unknown
    | .stackPtr bl bh l h => if bl ≤ l + off.toInt && h + off.toInt ≤ bh && 0 ≤ spLo + l + off.toInt &&
        spHi + h + off.toInt < 2 ^ 64 then .stackPtr bl bh (l + off.toInt) (h + off.toInt) else .unknown
    | _ => .unknown

def spillShiftAddr (sp : Int) (p : SpillVal) (off : Int16) : SpillVal := spillShiftAddrRange sp sp p off

theorem spillShiftAddrRange_sound (sp spLo spHi frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hMod : p.Models sp frameLo w) :
    (spillShiftAddrRange spLo spHi p off).Models sp frameLo (w + signExt16 off) := by
  dsimp only [spillShiftAddrRange]
  unfold SpillVal.Models at hMod
  split
  · simp [spillAddr] at hMod
  · split
    all_goals try exact trivial
    all_goals rename_i hp
    all_goals rw [hp] at hMod
    all_goals split
    all_goals try exact trivial
    all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    all_goals have _ := toNat_add_signExt16 w off (by omega) (by omega)
    all_goals simp only [SpillVal.Models, spillAddr]
    all_goals omega

private theorem spillShiftAddrRange_isWalk (spLo spHi : Int) (p : SpillVal) (off : Int16)
    (hw : p.isWalk = false) : (spillShiftAddrRange spLo spHi p off).isWalk = false := by
  cases p
  all_goals simp only [SpillVal.isWalk, SpillVal.isWalkStep, Bool.true_or] at hw
  all_goals try exact Bool.noConfusion hw
  all_goals dsimp only [spillShiftAddrRange, spillAddr]
  all_goals try split
  all_goals rfl

private theorem accWalk_add_signExt16 {ws : SpillWalkSpec} {k : Nat} {kind : WalkKind}
    {off : Int16} {n : Nat} (hn : 0 < n) (hSat : kind.Satisfies ws k)
    (h0 : 0 ≤ off.toInt) (hHi : off.toInt + (n : Int) ≤ kind.maxOff) :
    let base := accPtr ACC_MEM_LO ws.accs k
    (base + signExt16 off).toNat + n < 2 ^ 64 ∧ 0x400000000 + 8 ≤ (base + signExt16 off).toNat ∧
    base + signExt16 off = base + UInt64.ofNat off.toInt.toNat := by
  have h0Lim : (0 : Int) < kind.maxOff := by
    cases kind
    all_goals simp only [WalkKind.maxOff]
    all_goals omega
  have hBd := accWalkOff_bounds (ws := ws) (k := k) (sp := 0) (frameLo := 0) (kind := kind)
    (off := 0) (w := accPtr ACC_MEM_LO ws.accs k) (n := off.toInt.toNat + n) (by omega)
    (by
      cases kind
      all_goals simp only [SpillVal.ModelsWalk]
      · exact ⟨hSat, Int.le_refl _, h0Lim, by simp⟩
      · exact ⟨hSat, Int.le_refl _, h0Lim, by simp⟩
      · exact ⟨hSat, Int.le_refl _, h0Lim, by simp⟩
      · exact ⟨hSat, Int.le_refl _, h0Lim, by simp⟩
      · exact ⟨Int.le_refl _, by omega, by
          rw [hSat]
          simp⟩
      · exact ⟨hSat.2, Int.le_refl _, by omega, by
          rw [hSat.1]
          simp⟩
      · exact ⟨hSat.2.1, hSat.2.2, Int.le_refl _, by omega, by
          rw [hSat.1]
          simp⟩) ⟨Int.le_refl _, by omega⟩
  have hOffNat : (off.toInt.toNat : Int) = off.toInt := Int.toNat_of_nonneg h0
  have hSE : ((accPtr ACC_MEM_LO ws.accs k + signExt16 off).toNat : Int) =
      ((accPtr ACC_MEM_LO ws.accs k).toNat : Int) + off.toInt :=
    toNat_add_signExt16 _ off (by omega) (by omega)
  have hOfN : (accPtr ACC_MEM_LO ws.accs k + UInt64.ofNat off.toInt.toNat).toNat =
      (accPtr ACC_MEM_LO ws.accs k).toNat + off.toInt.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show off.toInt.toNat < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, UInt64.toNat_inj.mp (by omega)⟩

theorem spillShiftAddrRange_sound_walk (ws : SpillWalkSpec) (k : Nat)
    (sp spLo spHi frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hMod : p.ModelsWalk ws k sp frameLo w) :
    (spillShiftAddrRange spLo spHi p off).ModelsWalk ws k sp frameLo (w + signExt16 off) := by
  cases p
  case accWalk next kind =>
    cases next
    · by_cases hOk : (0 ≤ off.toInt && off.toInt < kind.maxOff) = true
      · simp only [spillShiftAddrRange, hOk, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
        have hOff1 : off.toInt + ((1 : Nat) : Int) ≤ kind.maxOff := by omega
        cases kind with
        | atEnd =>
          exact ⟨hOk.1, hOk.2,
            hMod.symm ▸ (accWalk_add_signExt16 (k := ws.accs.length) (kind := .atEnd)
              (by decide) rfl hOk.1 hOff1).2.2⟩
        | atEndIx m =>
          rcases hMod with ⟨hm, rfl⟩
          exact ⟨hm, hOk.1, hOk.2,
            (accWalk_add_signExt16 (k := ws.accs.length) (kind := .atEndIx m)
              (by decide) ⟨rfl, hm⟩ hOk.1 hOff1).2.2⟩
        | fixed idx m =>
          rcases hMod with ⟨hIdx, hm, rfl⟩
          exact ⟨hIdx, hm, hOk.1, hOk.2,
            (accWalk_add_signExt16 (k := idx) (kind := .fixed idx m)
              (by decide) ⟨rfl, hIdx, hm⟩ hOk.1 hOff1).2.2⟩
        | any | inBounds | nonDup | dup =>
          rcases hMod with ⟨hSat, rfl⟩
          exact ⟨hSat, hOk.1, hOk.2, (accWalk_add_signExt16 (by decide) hSat hOk.1 hOff1).2.2⟩
      · simp only [spillShiftAddrRange, hOk, Bool.false_eq_true, ↓reduceIte]
        exact trivial
    · exact trivial
  case bot => exact False.elim hMod
  case accCount | accCountGe _ | accIxLen | acc0 _ | accWalkOff _ _ | accIdx _ _ _
    | accDupByte | accWalkDataLen | accWalkStride _ =>
    dsimp only [spillShiftAddrRange, spillAddr]
    exact trivial
  all_goals
    exact modelsWalk_of_models (spillShiftAddrRange_isWalk spLo spHi _ off rfl)
      (spillShiftAddrRange_sound sp spLo spHi frameLo _ w off hLo hHi hMod)
theorem spillShiftAddr_sound (sp frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hMod : p.Models sp frameLo w) : (spillShiftAddr sp p off).Models sp frameLo (w + signExt16 off) :=
  spillShiftAddrRange_sound sp sp sp frameLo p w off (Int.le_refl _) (Int.le_refl _) hMod
private def spillBinTransferPure (op : BinOp) (a b : SpillVal) : SpillVal :=
  match op, spillAddr a, spillAddr b with
  | .add64, .inputPtr l h, .const c => if 0 ≤ 0x400000000 + l && 0x400000000 + h + c.toNat < 2 ^ 64 then
      .inputPtr (l + c.toNat) (h + c.toNat) else .unknown
  | .add64, .inputPtr l1 h1, .range l2 h2 =>
      if 0 ≤ l2 && 0 ≤ 0x400000000 + l1 && 0x400000000 + h1 + h2 < 2 ^ 64 then
        .inputPtr (l1 + l2) (h1 + h2) else .unknown
  | .add64, .range l h, .const c => if 0 ≤ l && l ≤ h && h + c.toNat < 2 ^ 64 then
      spillBin .add64 (.range l h) (.const c) else .unknown
  | .sub64, .inputPtr l h, .const c => if (c.toNat : Int) ≤ 0x400000000 + l && 0x400000000 + h < 2 ^ 64 then
      .inputPtr (l - c.toNat) (h - c.toNat) else .unknown
  | .sub64, .range l h, .const c => if (c.toNat : Int) ≤ l && h < 2 ^ 64 then
      .range (l - c.toNat) (h - c.toNat) else .unknown
  | .and64, .range _ h, .const _ => .range 0 h
  | _, _, _ => .unknown
private theorem spillBin_range_const_isWalk (l h : Int) (c : UInt64) :
    (spillBin .add64 (.range l h) (.const c)).isWalk = false := by
  have hT : (BinOp.add64 == BinOp.add64) = true := rfl
  unfold spillBin
  simp only [spillRange, hT, ↓reduceIte]
  split
  all_goals rfl
private theorem spillBinTransferPure_isWalk (op : BinOp) (a b : SpillVal) :
    (spillBinTransferPure op a b).isWalk = false := by
  dsimp only [spillBinTransferPure]
  split
  all_goals try split
  all_goals try exact spillBin_range_const_isWalk _ _ _
  all_goals rfl
private theorem binOp_beq_eq {a b : BinOp} (h : (a == b) = true) : a = b := by
  cases a
  all_goals cases b
  all_goals first | rfl | exact Bool.noConfusion h
def spillBinTransfer (op : BinOp) (a b : SpillVal) : SpillVal :=
  match a, b with
  | .const x, .const y => (op.evalConst x y).map SpillVal.const |>.getD .unknown
  | .accWalk false .dup, .const 8 => if op == .add64 then .accWalk true .any else .unknown
  | .accWalk false .nonDup, .accWalkStride true
  | .accWalkStride true, .accWalk false .nonDup =>
      if op == .add64 then .accWalk true .any else .unknown
  | .accWalkDataLen, .const 10343 => if op == .add64 then .accWalkStride false else .unknown
  | .accWalkStride false, .const 0xfffffffffffffff8 =>
      if op == .and64 then .accWalkStride true else .unknown
  | .acc0 .dataLen, .const 10343 => if op == .add64 then .acc0 (.stride false) else .unknown
  | .acc0 (.stride false), .const 0xfffffffffffffff8 =>
      if op == .and64 then .acc0 (.stride true) else .unknown
  | .accIdx false false true, .const 1 => if op == .add64 then .accIdx false true false else .unknown
  | .accIdx true false true, .const 1 => if op == .sub64 then .accIdx true true false else .unknown
  | .accIdx true false true, .const 0xffffffffffffffff => if op == .add64 then .accIdx true true false else .unknown
  | _, _ => spillBinTransferPure op a b
private theorem spillBinTransferPure_sound (sp frameLo : Int) (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (hA : a.Models sp frameLo w) (hB : b.Models sp frameLo z) :
    (spillBinTransferPure op a b).Models sp frameLo (evalBinOp op w z) := by
  unfold spillBinTransferPure
  unfold SpillVal.Models at hA hB
  split
  all_goals try exact trivial
  all_goals rename_i ha hb
  all_goals rw [ha] at hA
  all_goals rw [hb] at hB
  all_goals dsimp only at hA hB
  all_goals try (
    simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
      Bool.false_eq_true, ↓reduceIte, UInt64.toNat_and]
    have hAnd : (w.toNat &&& z.toNat) ≤ w.toNat := Nat.and_le_left
    omega)
  all_goals split
  all_goals try exact trivial
  all_goals rename_i hCond
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
  all_goals try (
    simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
      Bool.false_eq_true, ↓reduceIte]
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega)
  all_goals subst hB
  all_goals try exact spillBin_bounded_sound sp frameLo _ _ z w hCond.1.1 hCond.1.2 hCond.2 hA
  all_goals simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
    Bool.false_eq_true, ↓reduceIte]
  all_goals try (rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                 omega)
  all_goals rw [UInt64.toNat_sub_of_le w z (UInt64.le_iff_toNat_le.mpr (by omega))]
  all_goals omega
theorem spillBinTransfer_sound (sp frameLo : Int) (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (hA : a.Models sp frameLo w) (hB : b.Models sp frameLo z) :
    (spillBinTransfer op a b).Models sp frameLo (evalBinOp op w z) := by
  unfold spillBinTransfer
  split
  · rcases hA, hB with ⟨rfl, rfl⟩
    cases hc : op.evalConst w z with
    | none => exact trivial
    | some r =>
      simp only [Option.map_some, Option.getD_some, SpillVal.Models, spillAddr]
      cases op
      all_goals simp only [BinOp.evalConst, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
        evalAlu32, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      all_goals try split at hc
      all_goals simp_all
  · exact False.elim hA
  · exact False.elim hA
  · exact False.elim hA
  · exact False.elim hA
  · exact False.elim hA
  · exact False.elim hA
  · exact False.elim hA
  · exact False.elim hA
  · exact False.elim hA
  · exact False.elim hA
  · exact spillBinTransferPure_sound sp frameLo op a b w z hA hB
theorem spillBinTransfer_sound_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (hA : a.ModelsWalk ws k sp frameLo w) (hB : b.ModelsWalk ws k sp frameLo z) :
    (spillBinTransfer op a b).ModelsWalk ws k sp frameLo (evalBinOp op w z) := by
  unfold spillBinTransfer
  split
  · rcases hA, hB with ⟨rfl, rfl⟩
    cases hc : op.evalConst w z with
    | none => exact trivial
    | some r =>
      simp only [Option.map_some, Option.getD_some, SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
      cases op
      all_goals simp only [BinOp.evalConst, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
        evalAlu32, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      all_goals try split at hc
      all_goals simp_all
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨⟨hk, hDup⟩, rfl⟩
      cases (show z = 8 from hB)
      exact ⟨hk, rfl, accWalk_next_of_dup hk hDup⟩
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨⟨hk, hNd⟩, rfl⟩
      rcases hB with ⟨hk', _, rfl⟩
      exact ⟨hk, rfl, accWalk_next_of_nonDup hk hNd⟩
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨hk, _, rfl⟩
      rcases hB with ⟨⟨_, hNd⟩, rfl⟩
      refine ⟨hk, rfl, ?_⟩
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.add_comm]
      exact accWalk_next_of_nonDup hk hNd
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨hk, hNd, hW⟩
      cases (show z = 10343 from hB)
      refine ⟨hk, hNd, ?_⟩
      rw [hW]
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨hk, hNd, hW⟩
      cases (show z = 0xfffffffffffffff8 from hB)
      refine ⟨hk, hNd, ?_⟩
      rw [hW]
      simp only [SerializedAccSpec.stride, hNd, Bool.false_eq_true, ↓reduceIte,
        evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨hk, hNd, hW⟩
      cases (show z = 10343 from hB)
      refine ⟨hk, hNd, ?_⟩
      rw [hW]
      simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨hk, hNd, hW⟩
      cases (show z = 0xfffffffffffffff8 from hB)
      refine ⟨hk, hNd, ?_⟩
      rw [hW]
      simp only [SerializedAccSpec.stride, hNd, Bool.false_eq_true, ↓reduceIte,
        evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨⟨hkLe, hkIn⟩, rfl⟩
      have hk := hkIn rfl
      cases (show z = 1 from hB)
      exact ⟨⟨hk, by simp⟩, by simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, UInt64.ofNat_add]⟩
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨⟨hkLe, hkIn⟩, rfl⟩
      have hk := hkIn rfl
      cases (show z = 1 from hB)
      have hLen64 := ws.valid.lenLt64
      have hOne : (1 : UInt64).toNat = 1 := rfl
      have hSubLt : ws.accs.length - k < 2 ^ 64 := by omega
      have hGe : (1 : UInt64) ≤ UInt64.ofNat (ws.accs.length - k) := by
        apply UInt64.le_iff_toNat_le.mpr
        rw [hOne, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSubLt]
        omega
      have hSub1 : UInt64.ofNat (ws.accs.length - k) - 1 = UInt64.ofNat (ws.accs.length - (k + 1)) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ hGe, hOne, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt hSubLt, Nat.mod_eq_of_lt (by omega)]
        change (ws.accs.length - k) - 1 = ws.accs.length - (k + 1)
        omega
      exact ⟨⟨hk, by simp⟩, by simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hSub1]⟩
    · exact trivial
  · split
    · rename_i hop
      cases binOp_beq_eq hop
      rcases hA with ⟨⟨hkLe, hkIn⟩, rfl⟩
      have hk := hkIn rfl
      cases (show z = 0xffffffffffffffff from hB)
      have hLen64 := ws.valid.lenLt64
      have hNeg1 : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
      have hAdd1 : UInt64.ofNat (ws.accs.length - k) + 0xffffffffffffffff =
          UInt64.ofNat (ws.accs.length - (k + 1)) := by
        apply UInt64.toNat_inj.mp
        have hA' : (UInt64.ofNat (ws.accs.length - k)).toNat = ws.accs.length - k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hB' : (UInt64.ofNat (ws.accs.length - (k + 1))).toNat = ws.accs.length - (k + 1) := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hSum : (ws.accs.length - k) + (2 ^ 64 - 1) = 2 ^ 64 + (ws.accs.length - (k + 1)) := by omega
        rw [UInt64.toNat_add, hA', hB', hNeg1, hSum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact ⟨⟨hk, by simp⟩, by simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hAdd1]⟩
    · exact trivial
  · by_cases hAW : a.isWalk = false
    · by_cases hBW : b.isWalk = false
      · have hAM : a.Models sp frameLo w := by
          cases a
          all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.ModelsWalk]
        have hBM : b.Models sp frameLo z := by
          cases b
          all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.ModelsWalk]
        exact modelsWalk_of_models (spillBinTransferPure_isWalk op a b)
          (spillBinTransferPure_sound sp frameLo op a b w z hAM hBM)
      · have hP : spillBinTransferPure op a b = .unknown := by
          have h2 : b.isWalk = true := by
            cases hb2 : b.isWalk
            · exact absurd hb2 hBW
            · rfl
          cases b
          all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, spillBinTransferPure, spillAddr]
        rw [hP]
        exact trivial
    · have hP : spillBinTransferPure op a b = .unknown := by
        have h1 : a.isWalk = true := by
          cases ha1 : a.isWalk
          · exact absurd ha1 hAW
          · rfl
        cases a
        all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, spillBinTransferPure, spillAddr]
      rw [hP]
      exact trivial
def spillFrameSlotRange (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (off : Int16) : SpillVal :=
  let bl : Int := -(stackAllocBytes : Int)
  if frameLo ≤ spLo + bl && bl ≤ off.toInt && off.toInt ≤ 0 && 0 ≤ spLo + off.toInt &&
      spHi + off.toInt < 2 ^ 64 then .stackPtr bl 0 off.toInt off.toInt else .unknown
def spillFrameSlot (sp frameLo : Int) (stackAllocBytes : Nat) (off : Int16) : SpillVal :=
  spillFrameSlotRange sp sp frameLo stackAllocBytes off
def spillPtrBelowAccLo (spHi : Int) (p : SpillVal) (n : Nat) : Bool :=
  match spillAddr p with
  | .stackPtr _ bh _ h => decide (spHi + bh ≤ 2 ^ 64 ∧ spHi + h + (n : Int) ≤ 0x400000000)
  | _ => decide (n = 0)
private theorem spillBinTransfer_isWalk_false {op : BinOp} {a b : SpillVal}
    (ha : a.isWalk = false) (hb : b.isWalk = false) : (spillBinTransfer op a b).isWalk = false := by
  unfold spillBinTransfer
  split
  · cases op.evalConst _ _
    · rfl
    · rfl
  all_goals try simp [SpillVal.isWalk, SpillVal.isWalkStep] at ha hb
  exact spillBinTransferPure_isWalk op a b
def SpillEnv.hasAcc0 (env : SpillEnv) : Bool :=
  env.entries.any fun p => match env.get p.1 with
    | .accCountGe m => decide (1 ≤ m)
    | _ => false
def SpillEnv.hasAcc0State (env : SpillEnv) (isNonDup : Bool) : Bool :=
  env.entries.any fun p => env.get p.1 == .acc0 (.state isNonDup)
def SpillEnv.minIx (env : SpillEnv) : Nat :=
  env.entries.foldl (fun acc p => match env.get p.1 with
    | .accWalk false (.atEndIx m) => max acc m
    | _ => acc) 0
private theorem SpillEnv.hasAcc0_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (h : env.hasAcc0 = true) : 0 < ws.accs.length := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  have hM := hRegs p.1
  cases hG : env.get p.1
  all_goals simp only [hG] at hp hM
  all_goals try exact Bool.noConfusion hp
  simp only [decide_eq_true_eq] at hp
  exact Nat.lt_of_lt_of_le hp hM.1
private theorem SpillEnv.hasAcc0State_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState} {isNonDup : Bool}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (h : env.hasAcc0State isNonDup = true) :
    ∃ hk : 0 < ws.accs.length, (ws.accs[0]'hk).isDup = !isNonDup := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  have hM := hRegs p.1
  rw [beq_iff_eq.mp hp] at hM
  exact hM
private theorem SpillEnv.minIx_sound {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int}
    {env : SpillEnv} {st : IRState}
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r)) :
    env.minIx ≤ ws.ixLen.toNat := by
  have go : ∀ (xs : List (VReg × SpillVal)) (acc : Nat), acc ≤ ws.ixLen.toNat →
      xs.foldl (fun a p => match env.get p.1 with
        | .accWalk false (.atEndIx m) => max a m
        | _ => a) acc ≤ ws.ixLen.toNat := by
    intro xs
    induction xs with
    | nil =>
      intro acc hAcc
      exact hAcc
    | cons p rest ih =>
      intro acc hAcc
      apply ih
      have hM := hRegs p.1
      cases hG : env.get p.1 with
      | accWalk next kind =>
        cases next with
        | false =>
          cases kind with
          | atEndIx m =>
            rw [hG] at hM
            simpa [hG] using Nat.max_le.mpr ⟨hAcc, hM.1⟩
          | _ => simpa [hG] using hAcc
        | true => simpa [hG] using hAcc
      | _ => simpa [hG] using hAcc
  exact go env.entries 0 (Nat.zero_le _)
def spillStmtEnvRange (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv)
    (s : Stmt) (useWalk : Bool := false) (accClean : Bool := true) : SpillEnv :=
  match s with
  | .constImm d val => env.set d (.const val)
  | .constRodata d _ => env.set d .rodataPtr
  | .mov d src => env.set d (env.get src)
  | .binOp op d l r =>
      env.set d (
        if useWalk && accClean && op == .add64 &&
            ((env.get l == .inputPtr 8 8 && env.get r == .acc0 (.stride true)) ||
             (env.get r == .inputPtr 8 8 && env.get l == .acc0 (.stride true))) then
          .accWalk false (.fixed 1 env.minIx)
        else spillBinTransfer op (env.get l) (env.get r))
  | .binImm op d l i =>
      let imm64 := if op.is32 then zeroExt32 i else signExt32 i
      env.set d (
        if useWalk && accClean && op == .add64 && env.hasAcc0State false &&
            ((env.get l == .inputPtr 0 0 && imm64 == 16) ||
             (env.get l == .inputPtr 8 8 && imm64 == 8)) then
          .accWalk false (.fixed 1 env.minIx)
        else spillBinTransfer op (env.get l) (.const imm64))
  | .cmp op d l r =>
      env.set d ((spillCmp op (env.get l) (env.get r)).map (fun b => .const (if b then 1 else 0)) |>.getD (.range 0 1))
  | .stackAddr d off => env.set d (spillFrameSlotRange spLo spHi frameLo stackAllocBytes off)
  | .load sz d base off =>
      env.set d (
        if useWalk && accClean && sz == .b8 && off == 0 && env.get base == .inputPtr 0 0 then .accCount
        else if useWalk && accClean && sz == .b1 && off == 0 &&
            (match env.get base with
             | .accWalk false .inBounds | .accWalk false .nonDup | .accWalk false .dup => true
             | _ => false) then .accDupByte
        else if useWalk && accClean && sz == .b8 && off == 80 &&
            env.get base == .accWalk false .nonDup then .accWalkDataLen
        else if useWalk && accClean && sz == .b8 && off == 0 &&
            (match env.get base with
             | .accWalk false .atEnd | .accWalk false (.atEndIx _) => true
             | _ => false) then .accIxLen
        else if useWalk && accClean && sz == .b1 && env.hasAcc0 &&
            ((off == 8 && env.get base == .inputPtr 0 0) ||
             (off == 0 && env.get base == .inputPtr 8 8)) then .acc0 .dupByte
        else if useWalk && accClean && sz == .b8 && env.hasAcc0State true &&
            ((off == 88 && env.get base == .inputPtr 0 0) ||
             (off == 80 && env.get base == .inputPtr 8 8)) then .acc0 .dataLen
        else .unknown)
  | .neg64 d _ | .loadStack _ d _ | .rodataLoad _ d _ _ _ => env.set d .unknown
  | .syscall (some d) _ _ =>
      let e := env.set d .unknown
      if useWalk then e.scrubWalk else e
  | .syscall none _ _ => if useWalk then env.scrubWalk else env
  | .store sz b o _ | .storeImm sz b o _ =>
      if useWalk && !spillPtrBelowAccLo spHi (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz)
      then env.scrubWalk else env
  | .storeStack .. | .storeStackImm .. | .call .. => env
def spillStmtEnv (sp frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv) : Stmt → SpillEnv :=
  spillStmtEnvRange sp sp frameLo stackAllocBytes env
/-- Exact `(pointer, byteLen)` output buffers unconditionally overwritten on success by syscall `sym`. -/
def syscallWriteSpans (env : SpillEnv) (sym : String) (args : Array VReg) : List (SpillVal × Nat) :=
  let a (i : Nat) := (args[i]?.map env.get).getD .unknown
  if sym == "sol_memset_" || sym == "sol_memcpy_" then
    match a 2 with
    | .const n => [(a 0, n.toNat)]
    | _ => []
  else if sym == "sol_memcmp_" then [(a 3, 4)]
  else if sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" then [(a 2, 32)]
  else if sym == "sol_get_clock_sysvar" then [(a 0, 40)]
  else if sym == "sol_get_rent_sysvar" then [(a 0, 24)]
  else []

/-- Check that a syscall's memory-writing arguments are verified spill-disjoint (or reject). -/
def checkSpillSyscallWrites (env : SpillEnv) (sym : String) (args : Array VReg) : Bool :=
  let a (i : Nat) := (args[i]?.map env.get).getD .unknown
  if sym == "sol_log_" || sym == "sol_log_64_" ||
      sym == "sol_log_compute_units_" || sym == "sol_set_return_data" then true
  else if sym == "sol_memcpy_" || sym == "sol_memmove_" || sym == "sol_memset_" then
    match a 2 with
    | .const n => spillWritable (a 0) n.toNat
    | .range _ h | .bits _ h _ _ => decide (0 ≤ h) && spillWritable (a 0) h.toNat
    | _ => false
  else if sym == "sol_memcmp_" || sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" ||
      sym == "sol_get_clock_sysvar" || sym == "sol_get_rent_sysvar" then
    (syscallWriteSpans env sym args).all fun pn => spillWritable pn.1 pn.2
  else if sym == "sol_secp256k1_recover" then spillWritable (a 3) 64
  else if sym == "sol_create_program_address" then spillWritable (a 3) 32
  else if sym == "sol_try_find_program_address" then
    spillWritable (a 3) 32 && spillWritable (a 4) 1
  else if sym == "sol_get_return_data" then
    match a 1 with
    | .const n => n == 0 || (spillWritable (a 0) n.toNat && spillWritable (a 2) 32)
    | .range _ h | .bits _ h _ _ =>
        decide (0 ≤ h) && (h == 0 || (spillWritable (a 0) h.toNat && spillWritable (a 2) 32))
    | _ => false
  else false
def stmtWalkMemSafe (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (_env : SpillEnv) : Stmt → Bool
  | .storeStack sz o _ | .storeStackImm sz o _ =>
      spillPtrBelowAccLo spHi (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz)
  | .syscall .. => false
  | _ => true
def spillStmtClean (spLo spHi : Int) (env : SpillEnv) (s : Stmt) (accClean : Bool := true) : Bool :=
  match s with
  | .store sz b o _ | .storeImm sz b o _ =>
      accClean && spillPtrBelowAccLo spHi (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz)
  | .syscall .. | .call .. => false
  | _ => accClean
def checkSpillStmtRange (spLo spHi frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (useWalk : Bool := false) (accClean : Bool := true) : Bool :=
  let writeOk := match s with
    | .store sz b o _ | .storeImm sz b o _ =>
        let dst := spillShiftAddrRange spLo spHi (preEnv.get b) o
        spillWritable dst (rodataStride sz) ||
          (useWalk && match dst with
            | .accWalkOff kind off =>
                decide (0 < rodataStride sz ∧ 0 ≤ off ∧ off + (rodataStride sz : Int) ≤ kind.maxOff)
            | _ => false)
    | .storeStack sz o _ | .storeStackImm sz o _ =>
        spillWritable (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz)
    | .syscall _ sym args => checkSpillSyscallWrites preEnv sym args
    | _ => true
  writeOk && (!useWalk || stmtWalkMemSafe spLo spHi frameLo stackAllocBytes preEnv s) &&
    (spillStmtEnvRange spLo spHi frameLo stackAllocBytes preEnv s useWalk accClean).le postEnv
def checkSpillStmt (sp frameLo : Int) (stackAllocBytes : Nat) (preEnv postEnv : SpillEnv) (s : Stmt) : Bool :=
  checkSpillStmtRange sp sp frameLo stackAllocBytes preEnv postEnv s
private theorem spillEnvModels_set (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (d : VReg) (av : SpillVal) (cv : UInt64)
    (hMod : SpillEnvModels sp frameLo env st) (hVal : av.Models sp frameLo cv) :
    SpillEnvModels sp frameLo (env.set d av) (st.setVReg d cv) := by
  refine ⟨hMod.1, fun r => ?_⟩
  by_cases hrd : r = d
  · subst hrd
    simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hVal
  · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
      Bool.false_eq_true, ↓reduceIte, IRState.setVReg_ne st d r cv hrd]
    exact hMod.2 r
private theorem spillEnvModels_setVReg_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (env : SpillEnv) (st' : IRState) (d : VReg) (av : SpillVal) (accClean : Bool)
    {k? : Option Nat} (hKEq : match k? with | none => True | some k0 => k = k0)
    (hSp : (st'.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → st'.mem a = ws.initMem a)
    (hNW : env.hasWalk = true → accClean = true)
    (hNewNW : av.isWalk = false ∨ accClean = true)
    (hk : k ≤ ws.accs.length)
    (hVal : av.ModelsWalk ws k sp frameLo (st'.vregs d))
    (hRegs : ∀ r : VReg, r ≠ d → (env.get r).ModelsWalk ws k sp frameLo (st'.vregs r)) :
    SpillEnvModels sp frameLo (env.set d av) st' (some ws) accClean k? := by
  refine ⟨hSp, hMem, fun hHW => ?_, k, hKEq, hk, fun r => ?_⟩
  · cases hc : accClean
    · have hEnvF : env.hasWalk = false := by
        cases he : env.hasWalk
        · rfl
        · exact absurd (hc ▸ hNW he) (by decide)
      have hAvF : av.isWalk = false := hNewNW.resolve_right (fun h => by simp [hc] at h)
      exact absurd hHW (by simp [SpillEnv.hasWalk_set_false hEnvF hAvF])
    · rfl
  · by_cases hrd : r = d
    · subst hrd
      simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hVal
    · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
        Bool.false_eq_true, ↓reduceIte]
      exact hRegs r hrd
private theorem spillEnvModels_set_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (env : SpillEnv) (st : IRState) (d : VReg) (av : SpillVal) (cv : UInt64) (accClean : Bool)
    {k? : Option Nat} (hKEq : match k? with | none => True | some k0 => k = k0)
    (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → st.mem a = ws.initMem a)
    (hNW : env.hasWalk = true → accClean = true)
    (hNewNW : av.isWalk = false ∨ accClean = true)
    (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hVal : av.ModelsWalk ws k sp frameLo cv) :
    SpillEnvModels sp frameLo (env.set d av) (st.setVReg d cv) (some ws) accClean k? :=
  spillEnvModels_setVReg_walk ws k sp frameLo env (st.setVReg d cv) d av accClean hKEq
    hSp hMem hNW hNewNW hk (by simpa [IRState.setVReg] using hVal) (fun r hrd => by
      rw [IRState.setVReg_ne st d r cv hrd]
      exact hRegs r)
private theorem spillPtrBelowAccLo_mem {ws : SpillWalkSpec} {sp spHi frameLo : Int}
    {p : SpillVal} {addr val : UInt64} {sz : MemSize} {mem : UInt64 → UInt8}
    (hHi : sp ≤ spHi) (hMod : p.Models sp frameLo addr)
    (hSafe : spillPtrBelowAccLo spHi p (rodataStride sz) = true)
    (hMem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → mem a = ws.initMem a) :
    ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → storeBytes mem addr sz val a = ws.initMem a := by
  intro a ha
  unfold spillPtrBelowAccLo at hSafe
  have hSz : rodataStride sz = ProgramRefinement.memSizeNat sz := by
    cases sz
    all_goals rfl
  have hStr : 0 < rodataStride sz := by
    cases sz
    all_goals decide
  cases hv : spillAddr p
  all_goals rw [hv] at hSafe
  all_goals try (simp only [decide_eq_true_eq] at hSafe
                 omega)
  rename_i bl bh l h
  simp only [decide_eq_true_eq] at hSafe
  have hM : p.Models sp frameLo addr := hMod
  unfold SpillVal.Models at hM
  rw [hv] at hM
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hOut : ∀ j < ProgramRefinement.memSizeNat sz, a ≠ addr + UInt64.ofNat j := by
    intro j hj hEq
    have hj' : j < rodataStride sz := hSz ▸ hj
    have hAdd : (addr + UInt64.ofNat j).toNat = addr.toNat + j := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← hEq] at hAdd
    omega
  rw [ProgramRefinement.storeBytes_eq_outside mem addr sz val a hOut]
  exact hMem a ha
private theorem loadBytes_congr_above_acc {ws : SpillWalkSpec} {mem : UInt64 → UInt8}
    {addr : UInt64} {sz : MemSize}
    (hMem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → mem a = ws.initMem a)
    (hLo : ACC_MEM_LO.toNat ≤ addr.toNat) (hNW : addr.toNat + ProgramRefinement.memSizeNat sz ≤ 2 ^ 64) :
    loadBytes mem addr sz = loadBytes ws.s0.mem addr sz := by
  refine ProgramRefinement.loadBytes_eq_of_mem_agree mem ws.s0.mem addr sz (fun j hj => hMem _ ?_)
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega
theorem spillFrameSlotRange_sound (sp spLo spHi frameLo : Int) (stackAllocBytes : Nat) (off : Int16)
    (ir : IRState) (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp) :
    (spillFrameSlotRange spLo spHi frameLo stackAllocBytes off).Models sp frameLo
      (ir.stackPtr + signExt16 off) := by
  dsimp only [spillFrameSlotRange]
  split
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    have _ := toNat_add_signExt16 ir.stackPtr off (by omega) (by omega)
    simp only [SpillVal.Models, spillAddr]
    omega
  · exact trivial

theorem spillFrameSlotRange_sound_walk (ws : SpillWalkSpec) (k : Nat)
    (sp spLo spHi frameLo : Int) (stackAllocBytes : Nat) (off : Int16)
    (ir : IRState) (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp) :
    (spillFrameSlotRange spLo spHi frameLo stackAllocBytes off).ModelsWalk ws k sp frameLo
      (ir.stackPtr + signExt16 off) := by
  refine modelsWalk_of_models ?_
    (spillFrameSlotRange_sound sp spLo spHi frameLo stackAllocBytes off ir hLo hHi hSp)
  dsimp only [spillFrameSlotRange]
  split
  all_goals rfl

private theorem store_walk_mem_sound {ws : SpillWalkSpec} {k : Nat} {sp spLo spHi frameLo : Int}
    {preEnv : SpillEnv} {st : IRState} {sz : MemSize} {base : VReg} {off : Int16} {val : UInt64}
    {k? : Option Nat} (hKEq : match k? with | none => True | some k0 => k = k0)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → st.mem a = ws.initMem a)
    (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (preEnv.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hSafe : spillPtrBelowAccLo spHi (spillShiftAddrRange spLo spHi (preEnv.get base) off)
      (rodataStride sz) = true) :
    SpillEnvModels sp frameLo preEnv
      (st.setMem (storeBytes st.mem (st.vregs base + signExt16 off) sz val)) (some ws) true k? := by
  have hSh := spillShiftAddrRange_sound_walk ws k sp spLo spHi frameLo (preEnv.get base)
    (st.vregs base) off hLo hHi (hRegs base)
  by_cases hShW : (spillShiftAddrRange spLo spHi (preEnv.get base) off).isWalk = false
  · have hShM : (spillShiftAddrRange spLo spHi (preEnv.get base) off).Models sp frameLo
        (st.vregs base + signExt16 off) := by
      cases hX : spillShiftAddrRange spLo spHi (preEnv.get base) off
      all_goals rw [hX] at hSh hShW
      all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.ModelsWalk]
    exact ⟨hSp, fun _ => spillPtrBelowAccLo_mem hHi hShM hSafe hMem, fun _ => rfl, k, hKEq, hk, hRegs⟩
  · have hStr : 0 < rodataStride sz := by
      cases sz
      all_goals decide
    cases hX : spillShiftAddrRange spLo spHi (preEnv.get base) off
    all_goals rw [hX] at hShW hSafe
    all_goals simp_all [spillPtrBelowAccLo, SpillVal.isWalk, SpillVal.isWalkStep, spillAddr]
    all_goals omega

private theorem spillTransfer_store_walk_sound {ws : SpillWalkSpec} {k : Nat} {sp spLo spHi frameLo : Int}
    {preEnv : SpillEnv} {st : IRState} {sz : MemSize} {base : VReg} {off : Int16} {val : UInt64}
    {accClean : Bool} {k? : Option Nat}
    (hKEq : match k? with | none => True | some k0 => k = k0)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → st.mem a = ws.initMem a)
    (hNW : preEnv.hasWalk = true → accClean = true) (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (preEnv.get r).ModelsWalk ws k sp frameLo (st.vregs r)) :
    let bel := spillPtrBelowAccLo spHi (spillShiftAddrRange spLo spHi (preEnv.get base) off) (rodataStride sz)
    SpillEnvModels sp frameLo (if !bel then preEnv.scrubWalk else preEnv)
      (st.setMem (storeBytes st.mem (st.vregs base + signExt16 off) sz val)) (some ws)
      (accClean && bel) k? := by
  cases hBel : spillPtrBelowAccLo spHi (spillShiftAddrRange spLo spHi (preEnv.get base) off) (rodataStride sz)
  · simp only [Bool.not_false, Bool.and_false, ↓reduceIte]
    exact spillEnvModels_scrubWalk sp frameLo preEnv st _ none (some ws) accClean k?
      rfl (fun _ _ => rfl) ⟨hSp, hMem, hNW, k, hKEq, hk, hRegs⟩
  · simp only [Bool.not_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    cases hc : accClean
    · exact ⟨hSp, fun hF => Bool.noConfusion hF, hc ▸ hNW, k, hKEq, hk, hRegs⟩
    · exact store_walk_mem_sound hKEq hLo hHi hSp (hMem hc) hk hRegs hBel

theorem spillTransferRange_sound_walk (sp spLo spHi frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (st st' : IRState)
    (walk? : Option SpillWalkSpec := none) (useWalk : Bool := false) (accClean : Bool := true)
    (k? : Option Nat := none)
    (hWalk : walk?.isSome = useWalk)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi)
    (hPre : SpillEnvModels sp frameLo preEnv st walk? accClean k?) (hEval : evalIRStmt s st = some st')
    (hCheck : checkSpillStmtRange spLo spHi frameLo stackAllocBytes preEnv postEnv s useWalk accClean = true) :
    SpillEnvModels sp frameLo postEnv st' walk? (spillStmtClean spLo spHi preEnv s accClean) k? := by
  simp only [checkSpillStmtRange, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hCheck
  apply spillEnv_le_sound_walk sp frameLo _ postEnv st' walk? _ k? hCheck.2
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    cases s
    all_goals simp only [evalIRStmt] at hEval
    all_goals try contradiction
    all_goals try simp only [Option.some.injEq] at hEval
    all_goals try exact hEval ▸ hPre
    all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre trivial
    all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre rfl
    all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre (hPre.2 _)
    · split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      simp only [Option.some.injEq] at hEval
      exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
        (spillBinTransfer_sound sp frameLo _ _ _ _ _ (hPre.2 _) (hPre.2 _))
    · split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      simp only [Option.some.injEq] at hEval
      rename_i op _ l imm _ _
      have hEq : evalBinImm op (st.vregs l) imm =
          evalBinOp op (st.vregs l) (if op.is32 then zeroExt32 imm else signExt32 imm) := by
        unfold evalBinImm evalBinOp
        cases op.is32
        all_goals rfl
      rw [← hEval, hEq]
      exact spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
        (spillBinTransfer_sound sp frameLo op _ _ _ _ (hPre.2 l) rfl)
    · rw [← hEval]
      apply spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
      cases hCmp : spillCmp _ (preEnv.get _) (preEnv.get _) with
      | none =>
        simp only [Option.map_none, Option.getD_none, SpillVal.Models, spillAddr]
        split
        all_goals decide
      | some b => simp [spillCmp_sound sp frameLo _ _ _ _ _ b (hPre.2 _) (hPre.2 _) hCmp, SpillVal.Models, spillAddr]
    · rw [← hEval]
      rename_i _ off
      exact spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
        (spillFrameSlotRange_sound sp spLo spHi frameLo stackAllocBytes off st hLo hHi hPre.1)
  | some ws =>
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    obtain ⟨hSp, hMem, hNW, k, hKEq, hk, hRegs⟩ := hPre
    have getNotWalk : ∀ r, accClean = false → (preEnv.get r).isWalk = false := fun r hc => by
      cases hw : (preEnv.get r).isWalk
      · rfl
      · exact absurd (hc ▸ hNW (SpillEnv.hasWalk_of_get_isWalk hw)) (by decide)
    have orClean : ∀ (av : SpillVal), (accClean = false → av.isWalk = false) →
        av.isWalk = false ∨ accClean = true := fun _ hf => by
      cases hc : accClean
      · exact Or.inl (hf hc)
      · exact Or.inr rfl
    cases s
    all_goals simp only [evalIRStmt] at hEval
    all_goals try contradiction
    all_goals try simp only [Option.some.injEq] at hEval
    · exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hNW (Or.inl rfl) hk hRegs rfl
    · exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hNW (Or.inl rfl) hk hRegs trivial
    · rename_i d src
      exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hNW (orClean _ (getNotWalk src)) hk hRegs (hRegs _)
    · split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      simp only [Option.some.injEq] at hEval
      rename_i op _ l r _ _
      rw [← hEval]
      apply spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq hSp hMem hNW
        (orClean _ fun hc => by
          simp only [hc, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact spillBinTransfer_isWalk_false (getNotWalk l hc) (getNotWalk r hc)) hk hRegs
      by_cases hC : (true && accClean && op == .add64 &&
          ((preEnv.get l == .inputPtr 8 8 && preEnv.get r == .acc0 (.stride true)) ||
           (preEnv.get r == .inputPtr 8 8 && preEnv.get l == .acc0 (.stride true)))) = true
      · simp only [hC, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC
        obtain ⟨⟨⟨_, _⟩, hOp⟩, hPair⟩ := hC
        cases binOp_beq_eq hOp
        have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
        have h8 : (ACC_MEM_LO + 8).toNat = 0x400000000 + 8 := by decide
        have hMinIx := preEnv.minIx_sound hRegs
        rcases hPair with ⟨hL, hR⟩ | ⟨hR, hL⟩
        · have hLM := hRegs l
          have hRM := hRegs r
          rw [hL] at hLM
          rw [hR] at hRM
          simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hLM hRM
          rcases hRM with ⟨hk0, hNd, hW⟩
          have hBase : st.vregs l = accPtr ACC_MEM_LO ws.accs 0 := by
            rw [accWalk_zero]
            exact UInt64.toNat_inj.mp (by omega)
          refine ⟨hk0, hMinIx, ?_⟩
          simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
          rw [hBase, hW]
          exact accWalk_next_of_nonDup hk0 hNd
        · have hLM := hRegs l
          have hRM := hRegs r
          rw [hL] at hLM
          rw [hR] at hRM
          simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hLM hRM
          rcases hLM with ⟨hk0, hNd, hW⟩
          have hBase : st.vregs r = accPtr ACC_MEM_LO ws.accs 0 := by
            rw [accWalk_zero]
            exact UInt64.toNat_inj.mp (by omega)
          refine ⟨hk0, hMinIx, ?_⟩
          simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
          rw [UInt64.add_comm, hBase, hW]
          exact accWalk_next_of_nonDup hk0 hNd
      · simp only [hC, Bool.false_eq_true, ↓reduceIte]
        exact spillBinTransfer_sound_walk ws k sp frameLo op _ _ _ _ (hRegs l) (hRegs r)
    · split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      simp only [Option.some.injEq] at hEval
      rename_i op _ l imm _ _
      have hEq : evalBinImm op (st.vregs l) imm =
          evalBinOp op (st.vregs l) (if op.is32 then zeroExt32 imm else signExt32 imm) := by
        unfold evalBinImm evalBinOp
        cases op.is32
        all_goals rfl
      rw [← hEval, hEq]
      apply spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq hSp hMem hNW
        (orClean _ fun hc => by
          simp only [hc, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact spillBinTransfer_isWalk_false (getNotWalk l hc) rfl) hk hRegs
      by_cases hC : (true && accClean && op == .add64 && preEnv.hasAcc0State false &&
          ((preEnv.get l == .inputPtr 0 0 && (if op.is32 then zeroExt32 imm else signExt32 imm) == 16) ||
           (preEnv.get l == .inputPtr 8 8 && (if op.is32 then zeroExt32 imm else signExt32 imm) == 8))) = true
      · simp only [hC, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC
        obtain ⟨⟨⟨⟨_, _⟩, hOp⟩, hSt⟩, hPair⟩ := hC
        cases binOp_beq_eq hOp
        obtain ⟨hk0, hDup⟩ := preEnv.hasAcc0State_sound hRegs hSt
        have hMinIx := preEnv.minIx_sound hRegs
        have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
        have hNext := accWalk_next_of_dup hk0 hDup
        rw [accWalk_zero] at hNext
        refine ⟨hk0, hMinIx, ?_⟩
        simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
        rcases hPair with ⟨hL, hI⟩ | ⟨hL, hI⟩
        · have hLM := hRegs l
          rw [hL] at hLM
          simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hLM
          have hBase : st.vregs l = ACC_MEM_LO := UInt64.toNat_inj.mp (by omega)
          rw [hBase, hI, ← hNext]
          decide
        · have hLM := hRegs l
          rw [hL] at hLM
          simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hLM
          have h8 : (ACC_MEM_LO + 8).toNat = 0x400000000 + 8 := by decide
          have hBase : st.vregs l = ACC_MEM_LO + 8 := UInt64.toNat_inj.mp (by omega)
          rw [hBase, hI]
          exact hNext
      · simp only [hC, Bool.false_eq_true, ↓reduceIte]
        exact spillBinTransfer_sound_walk ws k sp frameLo op _ _ _ _ (hRegs l) rfl
    · exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hNW (Or.inl rfl) hk hRegs trivial
    · rw [← hEval]
      rename_i op d l r
      apply spillEnvModels_set_walk ws k sp frameLo preEnv st d _ _ accClean hKEq
        hSp hMem hNW (Or.inl (by
          cases spillCmp op (preEnv.get l) (preEnv.get r)
          all_goals rfl)) hk hRegs
      cases hCmp : spillCmp op (preEnv.get l) (preEnv.get r) with
      | none =>
        simp only [Option.map_none, Option.getD_none, SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
        split
        all_goals decide
      | some b =>
        have hx := spillRange_modelsWalk sp frameLo (preEnv.get l) (st.vregs l) (hRegs l)
        have hy := spillRange_modelsWalk sp frameLo (preEnv.get r) (st.vregs r) (hRegs r)
        have hOp : op.evalU64 (st.vregs l) (st.vregs r) = b :=
          spillCmp_sound sp frameLo op (.range (spillRange (preEnv.get l)).1 (spillRange (preEnv.get l)).2)
            (.range (spillRange (preEnv.get r)).1 (spillRange (preEnv.get r)).2) (st.vregs l) (st.vregs r) b
            hx hy (by
              simp only [spillCmp, spillRange] at hCmp ⊢
              exact hCmp)
        simp [hOp, SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
    · rw [← hEval]
      rename_i sz d base off
      apply spillEnvModels_set_walk ws k sp frameLo preEnv st d _ _ accClean hKEq hSp hMem hNW
        (orClean _ fun hc => by simp [hc, SpillVal.isWalk, SpillVal.isWalkStep])
        hk hRegs
      by_cases hC1 : (true && accClean && sz == .b8 && off == 0 && preEnv.get base == .inputPtr 0 0) = true
      · simp only [hC1, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hC1
        obtain ⟨⟨⟨⟨_, hCl⟩, hSzB8⟩, rfl⟩, hBase⟩ := hC1
        have hSz : sz = .b8 := by
          cases sz
          all_goals first | rfl | exact Bool.noConfusion hSzB8
        subst hSz
        have hW : st.vregs base = ACC_MEM_LO := by
          have hM := hRegs base
          rw [hBase] at hM
          simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM
          have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
          exact UInt64.toNat_inj.mp (by omega)
        have hS0 : signExt16 0 = 0 := by decide
        have hAddr : st.vregs base + signExt16 0 = ACC_MEM_LO := by
          rw [hW, hS0, UInt64.add_zero]
        have hNW0 : ACC_MEM_LO.toNat + ProgramRefinement.memSizeNat .b8 ≤ 2 ^ 64 := by decide
        rw [hAddr, loadBytes_congr_above_acc (hMem hCl) (Nat.le_refl _) hNW0,
          ← CompileProofs.svmState_readU64_eq_loadBytes]
        exact ws.valid.numAccsEq
      · by_cases hC2 : (true && accClean && sz == .b1 && off == 0 &&
            (match preEnv.get base with
             | .accWalk false .inBounds | .accWalk false .nonDup | .accWalk false .dup => true
             | _ => false)) = true
        · simp only [hC1, Bool.false_eq_true, ↓reduceIte, hC2]
          simp only [Bool.and_eq_true, beq_iff_eq] at hC2
          obtain ⟨⟨⟨⟨_, hCl⟩, hSzB1⟩, rfl⟩, hBase⟩ := hC2
          have hSz : sz = .b1 := by
            cases sz
            all_goals first | rfl | exact Bool.noConfusion hSzB1
          subst hSz
          have hkLt : k < ws.accs.length := by
            have hM := hRegs base
            split at hBase
            all_goals try exact Bool.noConfusion hBase
            all_goals rename_i hEq
            all_goals rw [hEq] at hM
            · exact hM.1
            · exact hM.1.1
            · exact hM.1.1
          have hW : st.vregs base = accPtr ACC_MEM_LO ws.accs k := by
            have hM := hRegs base
            split at hBase
            all_goals try exact Bool.noConfusion hBase
            all_goals rename_i hEq
            all_goals rw [hEq] at hM
            all_goals exact hM.2
          have hpk := ws.valid.accPtr_toNat (Nat.le_of_lt hkLt)
          have hAcc : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO ws.accs k).toNat := by omega
          have hNW0 : (accPtr ACC_MEM_LO ws.accs k).toNat + ProgramRefinement.memSizeNat .b1 ≤ 2 ^ 64 := by
            have hTot := accOffsetNat_le_total (Nat.le_of_lt hkLt)
            have hW0 := ws.valid.noWrap
            change (accPtr ACC_MEM_LO ws.accs k).toNat + 1 ≤ 2 ^ 64
            omega
          have hS0 : signExt16 0 = 0 := by decide
          have hAddr : st.vregs base + signExt16 0 = accPtr ACC_MEM_LO ws.accs k := by
            rw [hW, hS0, UInt64.add_zero]
          rw [hAddr, loadBytes_congr_above_acc (hMem hCl) hAcc hNW0]
          exact ⟨hkLt, by simp [loadBytes]⟩
        · by_cases hC3 : (true && accClean && sz == .b8 && off == 80 &&
              preEnv.get base == .accWalk false .nonDup) = true
          · simp only [hC1, hC2, Bool.false_eq_true, ↓reduceIte, hC3]
            simp only [Bool.and_eq_true, beq_iff_eq] at hC3
            obtain ⟨⟨⟨⟨_, hCl⟩, hSzB8⟩, rfl⟩, hBase⟩ := hC3
            have hSz : sz = .b8 := by
              cases sz
              all_goals first | rfl | exact Bool.noConfusion hSzB8
            subst hSz
            have hM := hRegs base
            rw [hBase] at hM
            obtain ⟨⟨hkLt, hNd⟩, hW⟩ := hM
            have hSlot := ws.valid.slotsValid k hkLt
            unfold ValidAccSlot at hSlot
            simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
            have hAcc := accWalk_add_signExt16 (ws := ws) (k := k) (kind := .nonDup)
              (off := 80) (n := 8) (by decide) ⟨hkLt, hNd⟩ (by decide) (by decide)
            have hDL : UInt64.ofNat (80 : Int16).toInt.toNat = ABI.accDataLenOffset := rfl
            have hAddr : st.vregs base + signExt16 80 =
                accPtr ACC_MEM_LO ws.accs k + ABI.accDataLenOffset := by
              rw [hW, hAcc.2.2, hDL]
            have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
            have hAbove : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO ws.accs k + ABI.accDataLenOffset).toNat := by
              rw [← hDL, ← hAcc.2.2]
              omega
            have hNW8 : (accPtr ACC_MEM_LO ws.accs k + ABI.accDataLenOffset).toNat +
                ProgramRefinement.memSizeNat .b8 ≤ 2 ^ 64 := by
              rw [← hDL, ← hAcc.2.2]
              change (accPtr ACC_MEM_LO ws.accs k + signExt16 80).toNat + 8 ≤ 2 ^ 64
              omega
            rw [hAddr, loadBytes_congr_above_acc (hMem hCl) hAbove hNW8,
              ← CompileProofs.svmState_readU64_eq_loadBytes]
            exact ⟨hkLt, hNd, hSlot.2.2.2.2.2.2.2.1⟩
          · by_cases hC4 : (true && accClean && sz == .b8 && off == 0 &&
                (match preEnv.get base with
                 | .accWalk false .atEnd | .accWalk false (.atEndIx _) => true
                 | _ => false)) = true
            · simp only [hC1, hC2, hC3, Bool.false_eq_true, ↓reduceIte, hC4]
              simp only [Bool.and_eq_true, beq_iff_eq] at hC4
              obtain ⟨⟨⟨⟨_, hCl⟩, hSzB8⟩, rfl⟩, hBase⟩ := hC4
              have hSz : sz = .b8 := by
                cases sz
                all_goals first | rfl | exact Bool.noConfusion hSzB8
              subst hSz
              have hW : st.vregs base = accPtr ACC_MEM_LO ws.accs ws.accs.length := by
                have hM := hRegs base
                split at hBase
                all_goals try exact Bool.noConfusion hBase
                all_goals rename_i hEq
                all_goals rw [hEq] at hM
                · exact hM
                · exact hM.2
              have hS0 : signExt16 0 = 0 := by decide
              have hAddr : st.vregs base + signExt16 0 =
                  LeanSVM.Verify.afterAccsPtr ACC_MEM_LO ws.accs := by
                rw [hW, hS0, UInt64.add_zero]
                rfl
              have hpk := ws.valid.accPtr_toNat (Nat.le_refl ws.accs.length)
              have hOffTot := accOffsetNat_le_total (Nat.le_refl ws.accs.length)
              have hNW := ws.valid.noWrap
              have hAbove : ACC_MEM_LO.toNat ≤ (LeanSVM.Verify.afterAccsPtr ACC_MEM_LO ws.accs).toNat := by
                change ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO ws.accs ws.accs.length).toNat
                omega
              have hNW8 : (LeanSVM.Verify.afterAccsPtr ACC_MEM_LO ws.accs).toNat +
                  ProgramRefinement.memSizeNat .b8 ≤ 2 ^ 64 := by
                change (accPtr ACC_MEM_LO ws.accs ws.accs.length).toNat + 8 ≤ 2 ^ 64
                omega
              rw [hAddr, loadBytes_congr_above_acc (hMem hCl) hAbove hNW8,
                ← CompileProofs.svmState_readU64_eq_loadBytes]
              exact ws.valid.ixLenEq
            · by_cases hC5 : (true && accClean && sz == .b1 && preEnv.hasAcc0 &&
                  ((off == 8 && preEnv.get base == .inputPtr 0 0) ||
                   (off == 0 && preEnv.get base == .inputPtr 8 8))) = true
              · simp only [hC1, hC2, hC3, hC4, Bool.false_eq_true, ↓reduceIte, hC5]
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC5
                obtain ⟨⟨⟨⟨_, hCl⟩, hSzB1⟩, hHas0⟩, hPair⟩ := hC5
                have hSz : sz = .b1 := by
                  cases sz
                  all_goals first | rfl | exact Bool.noConfusion hSzB1
                subst hSz
                have hk0 := preEnv.hasAcc0_sound hRegs hHas0
                have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
                have hAddr : st.vregs base + signExt16 off = accPtr ACC_MEM_LO ws.accs 0 := by
                  rw [accWalk_zero]
                  rcases hPair with ⟨rfl, hB⟩ | ⟨rfl, hB⟩
                  · have hM := hRegs base
                    rw [hB] at hM
                    simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM
                    have hBase : st.vregs base = ACC_MEM_LO := UInt64.toNat_inj.mp (by omega)
                    rw [hBase]
                    decide
                  · have hM := hRegs base
                    rw [hB] at hM
                    simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM
                    have h8 : (ACC_MEM_LO + 8).toNat = 0x400000000 + 8 := by decide
                    have hBase : st.vregs base = ACC_MEM_LO + 8 := UInt64.toNat_inj.mp (by omega)
                    rw [hBase]
                    decide
                have hAbove : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO ws.accs 0).toNat := by
                  rw [accWalk_zero]
                  decide
                have hNW1 : (accPtr ACC_MEM_LO ws.accs 0).toNat + ProgramRefinement.memSizeNat .b1 ≤ 2 ^ 64 := by
                  rw [accWalk_zero]
                  decide
                rw [hAddr, loadBytes_congr_above_acc (hMem hCl) hAbove hNW1]
                exact ⟨hk0, by simp [loadBytes]⟩
              · by_cases hC6 : (true && accClean && sz == .b8 && preEnv.hasAcc0State true &&
                    ((off == 88 && preEnv.get base == .inputPtr 0 0) ||
                     (off == 80 && preEnv.get base == .inputPtr 8 8))) = true
                · simp only [hC1, hC2, hC3, hC4, hC5, Bool.false_eq_true, ↓reduceIte, hC6]
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC6
                  obtain ⟨⟨⟨⟨_, hCl⟩, hSzB8⟩, hNdSt⟩, hPair⟩ := hC6
                  have hSz : sz = .b8 := by
                    cases sz
                    all_goals first | rfl | exact Bool.noConfusion hSzB8
                  subst hSz
                  obtain ⟨hk0, hNd⟩ := preEnv.hasAcc0State_sound hRegs hNdSt
                  have hSlot := ws.valid.slotsValid 0 hk0
                  unfold ValidAccSlot at hSlot
                  simp only [hNd] at hSlot
                  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
                  have hAddr : st.vregs base + signExt16 off =
                      accPtr ACC_MEM_LO ws.accs 0 + ABI.accDataLenOffset := by
                    rw [accWalk_zero]
                    rcases hPair with ⟨rfl, hB⟩ | ⟨rfl, hB⟩
                    · have hM := hRegs base
                      rw [hB] at hM
                      simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM
                      have hBase : st.vregs base = ACC_MEM_LO := UInt64.toNat_inj.mp (by omega)
                      rw [hBase]
                      decide
                    · have hM := hRegs base
                      rw [hB] at hM
                      simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM
                      have h8 : (ACC_MEM_LO + 8).toNat = 0x400000000 + 8 := by decide
                      have hBase : st.vregs base = ACC_MEM_LO + 8 := UInt64.toNat_inj.mp (by omega)
                      rw [hBase]
                      decide
                  have hAbove : ACC_MEM_LO.toNat ≤
                      (accPtr ACC_MEM_LO ws.accs 0 + ABI.accDataLenOffset).toNat := by
                    rw [accWalk_zero]
                    decide
                  have hNW8 : (accPtr ACC_MEM_LO ws.accs 0 + ABI.accDataLenOffset).toNat +
                      ProgramRefinement.memSizeNat .b8 ≤ 2 ^ 64 := by
                    rw [accWalk_zero]
                    decide
                  rw [hAddr, loadBytes_congr_above_acc (hMem hCl) hAbove hNW8,
                    ← CompileProofs.svmState_readU64_eq_loadBytes]
                  exact ⟨hk0, hNd, hSlot.2.2.2.2.2.2.2.1⟩
                · simp only [hC1, hC2, hC3, hC4, hC5, hC6, Bool.false_eq_true, ↓reduceIte]
                  exact trivial
    · rw [← hEval]
      exact spillTransfer_store_walk_sound hKEq hLo hHi hSp hMem hNW hk hRegs
    · rw [← hEval]
      exact spillTransfer_store_walk_sound hKEq hLo hHi hSp hMem hNW hk hRegs
    · exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hNW (Or.inl rfl) hk hRegs trivial
    · rename_i sz off val
      rw [← hEval]
      have hSafe : stmtWalkMemSafe spLo spHi frameLo stackAllocBytes preEnv (.storeStack sz off val) = true :=
        hCheck.1.2.resolve_left (fun h => Bool.noConfusion h)
      exact ⟨hSp, fun hc => spillPtrBelowAccLo_mem hHi (spillFrameSlotRange_sound sp spLo spHi frameLo
        stackAllocBytes off st hLo hHi hSp) hSafe (hMem hc), hNW, k, hKEq, hk, hRegs⟩
    · rename_i sz off imm
      rw [← hEval]
      have hSafe : stmtWalkMemSafe spLo spHi frameLo stackAllocBytes preEnv (.storeStackImm sz off imm) = true :=
        hCheck.1.2.resolve_left (fun h => Bool.noConfusion h)
      exact ⟨hSp, fun hc => spillPtrBelowAccLo_mem hHi (spillFrameSlotRange_sound sp spLo spHi frameLo
        stackAllocBytes off st hLo hHi hSp) hSafe (hMem hc), hNW, k, hKEq, hk, hRegs⟩
    · rw [← hEval]
      rename_i _ off
      exact spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq hSp hMem hNW
        (Or.inl (by
          dsimp [spillFrameSlotRange]
          split
          all_goals rfl)) hk hRegs
        (spillFrameSlotRange_sound_walk ws k sp spLo spHi frameLo stackAllocBytes off st hLo hHi hSp)
    · exact hEval ▸ spillEnvModels_set_walk ws k sp frameLo preEnv st _ _ _ accClean hKEq
        hSp hMem hNW (Or.inl rfl) hk hRegs trivial
theorem spillTransferRange_sound (sp spLo spHi frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (st st' : IRState)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi)
    (hPre : SpillEnvModels sp frameLo preEnv st) (hEval : evalIRStmt s st = some st')
    (hCheck : checkSpillStmtRange spLo spHi frameLo stackAllocBytes preEnv postEnv s = true) :
    SpillEnvModels sp frameLo postEnv st' :=
  spillTransferRange_sound_walk sp spLo spHi frameLo stackAllocBytes preEnv postEnv s st st'
    none false true none rfl hLo hHi hPre hEval hCheck
/-- Statement transfer soundness: any non-trapping `evalIRStmt` step preserves `SpillEnvModels`. -/
theorem spillTransfer_sound (sp frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (st st' : IRState)
    (hPre : SpillEnvModels sp frameLo preEnv st) (hEval : evalIRStmt s st = some st')
    (hCheck : checkSpillStmt sp frameLo stackAllocBytes preEnv postEnv s = true) :
    SpillEnvModels sp frameLo postEnv st' :=
  spillTransferRange_sound sp sp sp frameLo stackAllocBytes preEnv postEnv s st st'
    (Int.le_refl _) (Int.le_refl _) hPre hEval hCheck
/-- Checked `.store` statements write strictly outside the caller's spill region. -/
theorem spillStore_disjoint_spills (sp frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (sz : MemSize) (base val : VReg) (off : Int16) (st : IRState)
    (hFrame : frameLo ≤ 0x300000000) (hPre : SpillEnvModels sp frameLo preEnv st)
    (hCheck : checkSpillStmt sp frameLo stackAllocBytes preEnv postEnv (.store sz base off val) = true) :
    spillRegionDisjointFromSpills sp frameLo (st.vregs base + signExt16 off) (rodataStride sz) := by
  simp only [checkSpillStmt, checkSpillStmtRange, Bool.and_eq_true, Bool.false_and, Bool.or_false] at hCheck
  exact spillWritable_disjoint_spills sp frameLo _ _ (rodataStride sz) hFrame
    (spillShiftAddr_sound sp frameLo (preEnv.get base) (st.vregs base) off (hPre.2 base)) hCheck.1.1
/-- Bridge from `spillRegionDisjointFromSpills` to frame-level `¬ inFrameSpill`:
    every byte of a non-wrapping region disjoint from `[STACK_MEM_LO, frameLo)` lies strictly
    outside any stack frame's spill slots when `STACK_MEM_LO + total ≤ sp` and `sp - base ≤ frameLo`. -/
theorem spillRegionDisjointFromSpills_not_inFrameSpill (spInt frameLo : Int)
    (addr : UInt64) (n : Nat) (sp : UInt64) (base total : Nat) (i : Nat)
    (hi : i < n) (hDisj : spillRegionDisjointFromSpills spInt frameLo addr n)
    (hNoWrap : addr.toNat + n ≤ 2 ^ 64)
    (hSpLo : 0x200000000 + total ≤ sp.toNat)
    (hSpHi : (sp.toNat : Int) - (base : Int) ≤ frameLo)
    (hTot : total ≤ 4096) :
    ¬ ProgramRefinement.inFrameSpill sp base total (addr + UInt64.ofNat i) := by
  intro ⟨off, k, hoLo, hoHi, hk, hEq⟩
  have hSpLt : sp.toNat < 2 ^ 64 := sp.toNat_lt
  have hMid := toNat_add_signExt16 sp off (by omega) (by omega)
  have hRhs : ((sp + signExt16 off + UInt64.ofNat k).toNat : Int) =
      (sp.toNat : Int) + off.toInt + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hLhs : ((addr + UInt64.ofNat i).toNat : Int) = (addr.toNat : Int) + i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hEqNat := congrArg (fun x : UInt64 => (x.toNat : Int)) hEq
  rw [hLhs, hRhs] at hEqNat
  have hD := hDisj i hi
  omega
/-! ## 3b. Branch Condition Refinement (`spillRefineVal`, `spillRefineBranch`) -/
private def refineLoHi (x y rl rh : Int) : CmpOp → Int × Int
  | .eq  => (max x rl, min y rh)
  | .ult => (x, min y (rh - 1))
  | .ule => (x, min y rh)
  | .ugt => (max x (rl + 1), y)
  | .uge => (max x rl, y)
  | _    => (x, y)
def spillRefineVal (cur rhs : SpillVal) (op : CmpOp) : SpillVal :=
  match cur with
  | .unknown | .range .. | .const .. =>
    let (x, y) := spillRange cur
    let (rl, rh) := spillRange rhs
    let (lo, hi) := refineLoHi x y rl rh op
    if hi < lo then .bot
    else if lo == hi && 0 ≤ lo && hi < 2 ^ 64 then .const (UInt64.ofNat lo.toNat)
    else .range lo hi
  | _ => cur
def spillRefineVar (env : SpillEnv) (op : CmpOp) (lhs : VReg) (rhs : SpillVal) : SpillEnv :=
  env.set lhs (spillRefineVal (env.get lhs) rhs op)
def SpillEnv.mapVals (env : SpillEnv) (f : SpillVal → SpillVal) : SpillEnv :=
  ⟨env.entries.map fun kv => (kv.1, f kv.2)⟩
private theorem getList_mapVals (f : SpillVal → SpillVal) (hf : f .unknown = .unknown) (r : VReg) :
    ∀ xs : List (VReg × SpillVal), SpillEnv.getList (xs.map fun kv => (kv.1, f kv.2)) r = f (SpillEnv.getList xs r)
  | [] => hf.symm
  | (k, v) :: rest => by
    simp only [List.map_cons, SpillEnv.getList]
    by_cases hkr : k = r
    · simp [hkr]
    · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte]
      exact getList_mapVals f hf r rest
def walkUpdInBounds : SpillVal → SpillVal
  | .accWalk false .any => .accWalk false .inBounds
  | .accIdx d false false => .accIdx d false true
  | v => v
def walkUpdAtEnd : SpillVal → SpillVal
  | .accWalk false .any => .accWalk false .atEnd
  | v => v
def walkUpdDup (isNonDup : Bool) : SpillVal → SpillVal
  | .accWalk false .inBounds => .accWalk false (if isNonDup then .nonDup else .dup)
  | v => v
def walkUpdAtEndIx (m : Nat) : SpillVal → SpillVal
  | .accWalk false .atEnd => .accWalk false (.atEndIx m)
  | .accWalk false (.atEndIx m0) => .accWalk false (.atEndIx (max m0 m))
  | v => v
def spillRefineWalkBranch (env : SpillEnv) (t : Term) (taken : Bool) : SpillEnv :=
  match t with
  | .brCmp op l r _ _ _ _ =>
      let vl := env.get l
      let vr := env.get r
      if vl == .accIdx false false false && vr == .accCount then
        if (op == .ult && taken) || (op == .uge && !taken) then env.mapVals walkUpdInBounds
        else if (op == .ult && !taken) || (op == .uge && taken) then env.mapVals walkUpdAtEnd
        else env
      else if vl == .accCount && vr == .accIdx false false false then
        if (op == .ugt && taken) || (op == .ule && !taken) then env.mapVals walkUpdInBounds
        else if (op == .ugt && !taken) || (op == .ule && taken) then env.mapVals walkUpdAtEnd
        else env
      else match vl, vr with
        | .accIxLen, .const c =>
            if (op == .uge && taken) || (op == .ult && !taken) then env.mapVals (walkUpdAtEndIx c.toNat)
            else if (op == .ugt && taken) || (op == .ule && !taken) then env.mapVals (walkUpdAtEndIx (c.toNat + 1))
            else env
        | .const c, .accIxLen =>
            if (op == .ule && taken) || (op == .ugt && !taken) then env.mapVals (walkUpdAtEndIx c.toNat)
            else if (op == .ult && taken) || (op == .uge && !taken) then env.mapVals (walkUpdAtEndIx (c.toNat + 1))
            else env
        | _, _ => env
  | .brCmpImm op l imm _ _ _ _ =>
      let vl := env.get l
      let imm64 := signExt32 imm
      if vl == .accIdx true false false && imm64 == 0 then
        if (op == .ne && taken) || (op == .eq && !taken) then env.mapVals walkUpdInBounds
        else if (op == .eq && taken) || (op == .ne && !taken) then env.mapVals walkUpdAtEnd
        else env
      else if vl == .accDupByte && imm64 == 255 then
        if (op == .eq && taken) || (op == .ne && !taken) then env.mapVals (walkUpdDup true)
        else if (op == .ne && taken) || (op == .eq && !taken) then env.mapVals (walkUpdDup false)
        else env
      else if vl == .accIxLen then
        if (op == .uge && taken) || (op == .ult && !taken) then env.mapVals (walkUpdAtEndIx imm64.toNat)
        else if (op == .ugt && taken) || (op == .ule && !taken) then env.mapVals (walkUpdAtEndIx (imm64.toNat + 1))
        else env
      else if vl == .acc0 .dupByte && imm64 == 255 then
        if (op == .eq && taken) || (op == .ne && !taken) then env.set l (.acc0 (.state true))
        else if (op == .ne && taken) || (op == .eq && !taken) then env.set l (.acc0 (.state false))
        else env
      else match vl with
        | .accCount =>
            if (op == .uge && taken) || (op == .ult && !taken) then env.set l (.accCountGe imm64.toNat)
            else if (op == .ugt && taken) || (op == .ule && !taken) then env.set l (.accCountGe (imm64.toNat + 1))
            else env
        | .accCountGe m0 =>
            if (op == .uge && taken) || (op == .ult && !taken) then env.set l (.accCountGe (max m0 imm64.toNat))
            else if (op == .ugt && taken) || (op == .ule && !taken) then
              env.set l (.accCountGe (max m0 (imm64.toNat + 1)))
            else env
        | _ => env
  | _ => env
private def spillRefineBase (env : SpillEnv) (t : Term) (taken : Bool) : SpillEnv :=
  match t with
  | .br cond _ _ _ _ => spillRefineVar env (if taken then .ne else .eq) cond (.const 0)
  | .brCmp op l r _ _ _ _ =>
      let op' := if taken then op else op.invert
      (env.set l (spillRefineVal (env.get l) (env.get r) op')).set r
        (spillRefineVal (env.get r) (env.get l) op'.flip)
  | .brCmpImm op l imm _ _ _ _ =>
      spillRefineVar env (if taken then op else op.invert) l (.const (signExt32 imm))
  | _ => env
def spillRefineBranch (env : SpillEnv) (t : Term) (taken : Bool) (useWalk : Bool := false) : SpillEnv :=
  let env1 := spillRefineBase env t taken
  if useWalk then spillRefineWalkBranch env1 t taken else env1
private theorem evalU64_invert (op : CmpOp) (a b : UInt64) : op.invert.evalU64 a b = !(op.evalU64 a b) := by
  cases op
  all_goals simp only [CmpOp.invert, CmpOp.evalU64]
  all_goals try simp [bne, Bool.not_not]
  all_goals (apply Bool.eq_iff_iff.mpr
             simp [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
             try omega)
private theorem evalU64_flip (op : CmpOp) (a b : UInt64) : op.flip.evalU64 b a = op.evalU64 a b := by
  cases op
  all_goals simp only [CmpOp.flip, CmpOp.evalU64]
  all_goals try (apply Bool.eq_iff_iff.mpr
                 simp
                 try omega)
  · simp [eq_comm]
  · simp [ne_comm]
private theorem refineLoHi_sound {x y rl rh : Int} {op : CmpOp} {w z : UInt64}
    (hx : x ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ y)
    (hz : rl ≤ (z.toNat : Int) ∧ (z.toNat : Int) ≤ rh)
    (hCmp : op.evalU64 w z = true) :
    (refineLoHi x y rl rh op).1 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ (refineLoHi x y rl rh op).2 := by
  cases op
  all_goals simp only [CmpOp.evalU64] at hCmp
  all_goals simp only [refineLoHi]
  all_goals try simp only [beq_iff_eq, decide_eq_true_eq, gt_iff_lt, ge_iff_le,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at hCmp
  all_goals try (have := congrArg UInt64.toNat hCmp
                 omega)
  all_goals omega
theorem spillRefineVal_sound (sp frameLo : Int) (cur rhs : SpillVal) (op : CmpOp) (w z : UInt64)
    (hCur : cur.Models sp frameLo w) (hRhs : rhs.Models sp frameLo z)
    (hCmp : op.evalU64 w z = true) :
    (spillRefineVal cur rhs op).Models sp frameLo w := by
  have ⟨hx, hy⟩ := spillRange_models sp frameLo cur w hCur
  have ⟨hrl, hrh⟩ := spillRange_models sp frameLo rhs z hRhs
  have hwLt : w.toNat < 2 ^ 64 := w.toNat_lt
  have hBd := refineLoHi_sound ⟨hx, hy⟩ ⟨hrl, hrh⟩ hCmp
  unfold spillRefineVal
  split
  all_goals try exact hCur
  all_goals dsimp only
  all_goals split
  all_goals try omega
  all_goals split
  all_goals try (simp only [SpillVal.Models, spillAddr]
                 omega)
  all_goals (
    rename_i hEq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEq
    simp only [SpillVal.Models, spillAddr]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega)
private theorem spillEnvModels_update (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (d : VReg) (av : SpillVal) (hMod : SpillEnvModels sp frameLo env st)
    (hVal : av.Models sp frameLo (st.vregs d)) :
    SpillEnvModels sp frameLo (env.set d av) st := by
  refine ⟨hMod.1, fun r => ?_⟩
  by_cases hrd : r = d
  · subst hrd
    simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hVal
  · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
      Bool.false_eq_true, ↓reduceIte]
    exact hMod.2 r
theorem spillRefineVar_sound (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (op : CmpOp) (lhs : VReg) (rhs : SpillVal) (z : UInt64)
    (hMod : SpillEnvModels sp frameLo env st) (hRhs : rhs.Models sp frameLo z)
    (hCmp : op.evalU64 (st.vregs lhs) z = true) :
    SpillEnvModels sp frameLo (spillRefineVar env op lhs rhs) st :=
  spillEnvModels_update sp frameLo env st lhs _ hMod
    (spillRefineVal_sound sp frameLo (env.get lhs) rhs op (st.vregs lhs) z (hMod.2 lhs) hRhs hCmp)
private theorem spillEnvModels_update_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (env : SpillEnv) (st : IRState) (d : VReg) (av : SpillVal) (accClean : Bool)
    {k? : Option Nat} (hKEq : match k? with | none => True | some k0 => k = k0)
    (hSp : (st.stackPtr.toNat : Int) = sp)
    (hMem : accClean = true → ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → st.mem a = ws.initMem a)
    (hNW : env.hasWalk = true → accClean = true)
    (hNewNW : av.isWalk = false ∨ accClean = true)
    (hk : k ≤ ws.accs.length)
    (hRegs : ∀ r : VReg, (env.get r).ModelsWalk ws k sp frameLo (st.vregs r))
    (hVal : av.ModelsWalk ws k sp frameLo (st.vregs d)) :
    SpillEnvModels sp frameLo (env.set d av) st (some ws) accClean k? :=
  spillEnvModels_setVReg_walk ws k sp frameLo env st d av accClean hKEq
    hSp hMem hNW hNewNW hk hVal (fun r _ => hRegs r)
theorem spillRefineVal_sound_walk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (cur rhs : SpillVal) (op : CmpOp) (w z : UInt64)
    (hCur : cur.ModelsWalk ws k sp frameLo w) (hRhs : rhs.ModelsWalk ws k sp frameLo z)
    (hCmp : op.evalU64 w z = true) :
    (spillRefineVal cur rhs op).ModelsWalk ws k sp frameLo w := by
  have hMod : (cur = .unknown ∨ (∃ l h, cur = .range l h) ∨ (∃ c, cur = .const c)) →
      (spillRefineVal cur rhs op).ModelsWalk ws k sp frameLo w := by
    intro hCase
    have ⟨hx, hy⟩ := spillRange_modelsWalk sp frameLo cur w hCur
    have ⟨hrl, hrh⟩ := spillRange_modelsWalk sp frameLo rhs z hRhs
    have hwLt : w.toNat < 2 ^ 64 := w.toNat_lt
    have hBd := refineLoHi_sound ⟨hx, hy⟩ ⟨hrl, hrh⟩ hCmp
    rcases hCase with rfl | ⟨l, h, rfl⟩ | ⟨c, rfl⟩
    all_goals dsimp only [spillRefineVal]
    all_goals split
    all_goals try omega
    all_goals split
    all_goals try (simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
                   omega)
    all_goals (
      rename_i hEq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEq
      simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
  cases cur
  case unknown => exact hMod (Or.inl rfl)
  case range l h => exact hMod (Or.inr (Or.inl ⟨l, h, rfl⟩))
  case const c => exact hMod (Or.inr (Or.inr ⟨c, rfl⟩))
  all_goals exact hCur
private theorem walk_brCmp_lt {op : CmpOp} {taken : Bool} {k n : Nat}
    (hk : k < 2 ^ 64) (hn : n < 2 ^ 64)
    (hOpB : ((op == .ult && taken) || (op == .uge && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat k) (UInt64.ofNat n) = taken) : k < n := by
  have hkNat : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  have hnNat : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  · simp only [CmpOp.evalU64, UInt64.lt_iff_toNat_lt, hkNat, hnNat, decide_eq_true_eq] at hCond
    exact hCond
  · simp only [CmpOp.evalU64, UInt64.le_iff_toNat_le, hkNat, hnNat, decide_eq_false_iff_not] at hCond
    omega
private theorem walk_brCmp_eq {op : CmpOp} {taken : Bool} {k n : Nat}
    (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) (hle : k ≤ n)
    (hOpB : ((op == .ult && !taken) || (op == .uge && taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat k) (UInt64.ofNat n) = taken) : k = n := by
  have hkNat : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  have hnNat : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  · simp only [CmpOp.evalU64, UInt64.lt_iff_toNat_lt, hkNat, hnNat, decide_eq_false_iff_not] at hCond
    omega
  · simp only [CmpOp.evalU64, UInt64.le_iff_toNat_le, hkNat, hnNat, decide_eq_true_eq] at hCond
    omega
private theorem walk_brCmp_gt_lt {op : CmpOp} {taken : Bool} {k n : Nat}
    (hk : k < 2 ^ 64) (hn : n < 2 ^ 64)
    (hOpB : ((op == .ugt && taken) || (op == .ule && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat n) (UInt64.ofNat k) = taken) : k < n := by
  rw [← evalU64_flip] at hCond
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals exact walk_brCmp_lt hk hn rfl hCond
private theorem walk_brCmp_gt_eq {op : CmpOp} {taken : Bool} {k n : Nat}
    (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) (hle : k ≤ n)
    (hOpB : ((op == .ugt && !taken) || (op == .ule && taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat n) (UInt64.ofNat k) = taken) : k = n := by
  rw [← evalU64_flip] at hCond
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals exact walk_brCmp_eq hk hn hle rfl hCond
private theorem walk_brImm_lt {op : CmpOp} {taken : Bool} {k n : Nat}
    (hn : n < 2 ^ 64) (hle : k ≤ n)
    (hOpB : ((op == .ne && taken) || (op == .eq && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat (n - k)) 0 = taken) : k < n := by
  have hDiffNat : (UInt64.ofNat (n - k)).toNat = n - k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hNe : UInt64.ofNat (n - k) ≠ 0 := by
    cases op
    all_goals cases taken
    all_goals try exact absurd hOpB (by decide)
    · exact fun h => Bool.noConfusion (hCond.symm.trans (beq_iff_eq.mpr h))
    · exact bne_iff_ne.mp hCond
  have hTo : (UInt64.ofNat (n - k)).toNat ≠ 0 := fun h => hNe (UInt64.toNat_inj.mp h)
  rw [hDiffNat] at hTo
  omega
private theorem walk_brImm_eq {op : CmpOp} {taken : Bool} {k n : Nat}
    (hn : n < 2 ^ 64) (hle : k ≤ n)
    (hOpB : ((op == .eq && taken) || (op == .ne && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat (n - k)) 0 = taken) : k = n := by
  have hDiffNat : (UInt64.ofNat (n - k)).toNat = n - k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hEq : UInt64.ofNat (n - k) = 0 := by
    cases op
    all_goals cases taken
    all_goals try exact absurd hOpB (by decide)
    · simp only [CmpOp.evalU64, beq_iff_eq] at hCond
      exact hCond
    · simp only [CmpOp.evalU64, bne_eq_false_iff_eq] at hCond
      exact hCond
  have hTo := congrArg UInt64.toNat hEq
  rw [hDiffNat, UInt64.toNat_zero] at hTo
  omega
private theorem walk_brDup_nd {op : CmpOp} {taken : Bool} (b : UInt8)
    (hOpB : ((op == .eq && taken) || (op == .ne && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat b.toNat) 255 = taken) : b = 0xFF := by
  have hEq64 : UInt64.ofNat b.toNat = 255 := by
    cases op
    all_goals cases taken
    all_goals try exact absurd hOpB (by decide)
    · simp only [CmpOp.evalU64, beq_iff_eq] at hCond
      exact hCond
    · simp only [CmpOp.evalU64, bne_eq_false_iff_eq] at hCond
      exact hCond
  apply UInt8.toNat_inj.mp
  have hCeq := congrArg UInt64.toNat hEq64
  have hU8 := b.toNat_lt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hCeq
  exact hCeq
private theorem walk_brDup_dup {op : CmpOp} {taken : Bool}
    (hOpB : ((op == .ne && taken) || (op == .eq && !taken)) = true)
    (hCond : op.evalU64 (UInt64.ofNat (0xFF : UInt8).toNat) 255 = taken) : False := by
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals exact absurd hCond (by decide)
private theorem walk_brIx_ge {op : CmpOp} {taken : Bool} {w c : UInt64}
    (hOpB : ((op == .uge && taken) || (op == .ult && !taken)) = true)
    (hCond : op.evalU64 w c = taken) : c.toNat ≤ w.toNat := by
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  · simp only [CmpOp.evalU64, UInt64.lt_iff_toNat_lt, decide_eq_false_iff_not] at hCond
    omega
  · simp only [CmpOp.evalU64, ge_iff_le, UInt64.le_iff_toNat_le, decide_eq_true_eq] at hCond
    exact hCond
private theorem walk_brIx_gt {op : CmpOp} {taken : Bool} {w c : UInt64}
    (hOpB : ((op == .ugt && taken) || (op == .ule && !taken)) = true)
    (hCond : op.evalU64 w c = taken) : c.toNat + 1 ≤ w.toNat := by
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  · simp only [CmpOp.evalU64, UInt64.le_iff_toNat_le, decide_eq_false_iff_not] at hCond
    omega
  · simp only [CmpOp.evalU64, gt_iff_lt, UInt64.lt_iff_toNat_lt, decide_eq_true_eq] at hCond
    omega
private theorem walk_brIx_le_flip {op : CmpOp} {taken : Bool} {w c : UInt64}
    (hOpB : ((op == .ule && taken) || (op == .ugt && !taken)) = true)
    (hCond : op.evalU64 c w = taken) : c.toNat ≤ w.toNat := by
  rw [← evalU64_flip] at hCond
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals exact walk_brIx_ge rfl hCond
private theorem walk_brIx_lt_flip {op : CmpOp} {taken : Bool} {w c : UInt64}
    (hOpB : ((op == .ult && taken) || (op == .uge && !taken)) = true)
    (hCond : op.evalU64 c w = taken) : c.toNat + 1 ≤ w.toNat := by
  rw [← evalU64_flip] at hCond
  cases op
  all_goals cases taken
  all_goals try exact absurd hOpB (by decide)
  all_goals exact walk_brIx_gt rfl hCond
private theorem spillRefineVal_isWalk (cur rhs : SpillVal) (op : CmpOp) :
    (spillRefineVal cur rhs op).isWalk = cur.isWalk := by
  cases cur
  case unknown | range _ _ | const _ =>
    dsimp only [spillRefineVal]
    split
    · rfl
    · split
      · rfl
      · rfl
  all_goals rfl
private theorem SpillEnv.mapVals_hasWalk {e : SpillEnv} {f : SpillVal → SpillVal}
    (hf : f .unknown = .unknown) (hfW : ∀ v, (f v).isWalk = v.isWalk) :
    (e.mapVals f).hasWalk = e.hasWalk := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals f hf, hfW] at hp
    exact SpillEnv.hasWalk_of_get_isWalk hp
  · intro h
    obtain ⟨p, hpMem, hp⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨(p.1, f p.2), List.mem_map.mpr ⟨p, hpMem, rfl⟩, by
      rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals f hf, hfW]
      exact hp⟩
theorem spillRefineBranch_sound_walk (sp frameLo : Int) (env : SpillEnv) (t : Term) (st : IRState)
    (taken : Bool) (walk? : Option SpillWalkSpec := none) (useWalk : Bool := false)
    (accClean : Bool := true) (k? : Option Nat := none)
    (hWalk : walk?.isSome = useWalk)
    (hMod : SpillEnvModels sp frameLo env st walk? accClean k?)
    (hCond : match t with
      | .br cond _ _ _ _ => (st.vregs cond != 0) = taken
      | .brCmp op l r _ _ _ _ => op.evalU64 (st.vregs l) (st.vregs r) = taken
      | .brCmpImm op l imm _ _ _ _ => op.evalU64 (st.vregs l) (signExt32 imm) = taken
      | _ => True) :
    SpillEnvModels sp frameLo (spillRefineBranch env t taken useWalk) st walk? accClean k? := by
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    cases t with
    | br cond tB tA eB eA =>
      simp only [spillRefineBranch]
      cases taken
      · have hEq : CmpOp.eq.evalU64 (st.vregs cond) 0 = true := by
          simp only [CmpOp.evalU64, beq_iff_eq]
          simpa using hCond
        exact spillRefineVar_sound sp frameLo env st .eq cond (.const 0) 0 hMod rfl hEq
      · have hNe : CmpOp.ne.evalU64 (st.vregs cond) 0 = true := by
          simp only [CmpOp.evalU64]
          simpa using hCond
        exact spillRefineVar_sound sp frameLo env st .ne cond (.const 0) 0 hMod rfl hNe
    | brCmp op l r tB tA eB eA =>
      simp only [spillRefineBranch]
      have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (st.vregs r) = true := by
        cases taken
        · simp [evalU64_invert, hCond]
        · simpa using hCond
      have h1 := spillEnvModels_update sp frameLo env st l _ hMod
        (spillRefineVal_sound sp frameLo _ _ _ _ _ (hMod.2 l) (hMod.2 r) hOp)
      exact spillEnvModels_update sp frameLo _ st r _ h1
        (spillRefineVal_sound sp frameLo _ _ _ _ _ (hMod.2 r) (hMod.2 l) (by rwa [evalU64_flip]))
    | brCmpImm op l imm tB tA eB eA =>
      simp only [spillRefineBranch]
      have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (signExt32 imm) = true := by
        cases taken
        · simp [evalU64_invert, hCond]
        · simpa using hCond
      exact spillRefineVar_sound sp frameLo env st _ l (.const (signExt32 imm)) (signExt32 imm) hMod rfl hOp
    | jmp _ _ | ret _ | unreach => exact hMod
  | some ws =>
    obtain ⟨hSp, hMem, hNW, k, hKEq, hk, hRegs⟩ := hMod
    have hRefNW : ∀ (e : SpillEnv) (r : VReg) (rhs : SpillVal) (op : CmpOp),
        (e.hasWalk = true → accClean = true) →
        (spillRefineVal (e.get r) rhs op).isWalk = false ∨ accClean = true := by
      intro e r rhs op hENW
      cases hc : accClean
      · left
        rw [spillRefineVal_isWalk]
        cases hw : (e.get r).isWalk
        · rfl
        · exact absurd (hc ▸ hENW (SpillEnv.hasWalk_of_get_isWalk hw)) (by decide)
      · right
        rfl
    have hE1 : SpillEnvModels sp frameLo (spillRefineBase env t taken) st (some ws) accClean k? := by
      dsimp only [spillRefineBase]
      cases t with
      | br cond _ _ _ _ =>
        cases taken
        · have hEq : CmpOp.eq.evalU64 (st.vregs cond) 0 = true := by
            simp only [CmpOp.evalU64, beq_iff_eq]
            simpa using hCond
          exact spillEnvModels_update_walk ws k sp frameLo env st cond _ accClean hKEq hSp hMem hNW
            (hRefNW env cond (.const 0) .eq hNW) hk hRegs
            (spillRefineVal_sound_walk ws k sp frameLo _ (.const 0) .eq _ 0 (hRegs cond) rfl hEq)
        · have hNe : CmpOp.ne.evalU64 (st.vregs cond) 0 = true := by
            simp only [CmpOp.evalU64]
            simpa using hCond
          exact spillEnvModels_update_walk ws k sp frameLo env st cond _ accClean hKEq hSp hMem hNW
            (hRefNW env cond (.const 0) .ne hNW) hk hRegs
            (spillRefineVal_sound_walk ws k sp frameLo _ (.const 0) .ne _ 0 (hRegs cond) rfl hNe)
      | brCmp op l r _ _ _ _ =>
        have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (st.vregs r) = true := by
          cases taken
          · simp [evalU64_invert, hCond]
          · simpa using hCond
        let e1 := env.set l (spillRefineVal (env.get l) (env.get r) (if taken then op else op.invert))
        have he1 : SpillEnvModels sp frameLo e1 st (some ws) accClean k? :=
          spillEnvModels_update_walk ws k sp frameLo env st l _ accClean hKEq hSp hMem hNW
            (hRefNW env l (env.get r) (if taken then op else op.invert) hNW) hk hRegs
            (spillRefineVal_sound_walk ws k sp frameLo _ _ _ _ _ (hRegs l) (hRegs r) hOp)
        have hNW1 := he1.2.2.1
        have hRegs1 : ∀ v : VReg, (e1.get v).ModelsWalk ws k sp frameLo (st.vregs v) := fun v => by
          by_cases hvl : v = l
          · subst hvl
            simpa [e1, SpillEnv.set, SpillEnv.get, SpillEnv.getList] using
              spillRefineVal_sound_walk ws k sp frameLo _ _ _ _ _ (hRegs v) (hRegs r) hOp
          · simp only [e1, SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hvl),
              Bool.false_eq_true, ↓reduceIte]
            exact hRegs v
        exact spillEnvModels_update_walk ws k sp frameLo e1 st r _ accClean hKEq hSp hMem hNW1
          (hRefNW env r (env.get l) _ hNW) hk hRegs1
          (spillRefineVal_sound_walk ws k sp frameLo _ _ _ _ _ (hRegs r) (hRegs l) (by rwa [evalU64_flip]))
      | brCmpImm op l imm _ _ _ _ =>
        have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (signExt32 imm) = true := by
          cases taken
          · simp [evalU64_invert, hCond]
          · simpa using hCond
        exact spillEnvModels_update_walk ws k sp frameLo env st l _ accClean hKEq hSp hMem hNW
          (hRefNW env l (.const (signExt32 imm)) _ hNW) hk hRegs
          (spillRefineVal_sound_walk ws k sp frameLo _ (.const (signExt32 imm)) _ _ (signExt32 imm)
            (hRegs l) rfl hOp)
      | jmp _ _ | ret _ | unreach => exact ⟨hSp, hMem, hNW, k, hKEq, hk, hRegs⟩
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    simp only [spillRefineBranch, eq_self, ↓reduceIte]
    obtain ⟨_, _, hNW1, k1, hK1Eq, hk1, hRegs1⟩ := hE1
    dsimp only [spillRefineWalkBranch]
    have hLen64 := ws.valid.lenLt64
    have walkUpdInBounds_isWalk : ∀ v, (walkUpdInBounds v).isWalk = v.isWalk := by
      intro v
      cases v
      all_goals try rfl
      · rename_i next _
        cases next
        all_goals first
          | rfl
          | (rename_i k
             cases k
             all_goals rfl)
      · rename_i d next inB
        cases next
        all_goals first
          | rfl
          | (cases inB
             all_goals rfl)
    have walkUpdAtEnd_isWalk : ∀ v, (walkUpdAtEnd v).isWalk = v.isWalk := by
      intro v
      cases v
      all_goals try rfl
      rename_i next _
      cases next
      all_goals first
        | rfl
        | (rename_i k
           cases k
           all_goals rfl)
    have walkUpdDup_isWalk : ∀ b v, (walkUpdDup b v).isWalk = v.isWalk := by
      intro b v
      cases v
      all_goals try rfl
      rename_i next _
      cases next
      all_goals first
        | rfl
        | (rename_i k
           cases k
           all_goals rfl)
    have walkUpdAtEndIx_isWalk : ∀ m v, (walkUpdAtEndIx m v).isWalk = v.isWalk := by
      intro m v
      cases v
      all_goals try rfl
      rename_i next _
      cases next
      all_goals first
        | rfl
        | (rename_i k
           cases k
           all_goals rfl)
    have mapAtEndIx : ∀ (e : SpillEnv) (_heNW : e.hasWalk = true → accClean = true)
        (_hRE : ∀ r, (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r))
        (m : Nat), m ≤ ws.ixLen.toNat →
        SpillEnvModels sp frameLo (e.mapVals (walkUpdAtEndIx m)) st (some ws) accClean k? :=
      fun e heNW hRE m hm => ⟨hSp, hMem,
        by
          rw [SpillEnv.mapVals_hasWalk rfl (walkUpdAtEndIx_isWalk m)]
          exact heNW,
        k1, hK1Eq, hk1, fun r => by
        rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals (walkUpdAtEndIx m) rfl]
        have hR := hRE r
        change (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r) at hR
        change (walkUpdAtEndIx m (e.get r)).ModelsWalk ws k1 sp frameLo (st.vregs r)
        generalize e.get r = v at hR ⊢
        cases v
        all_goals dsimp only [walkUpdAtEndIx]
        all_goals try exact hR
        rename_i next kind
        cases next
        · cases kind
          all_goals dsimp only
          case atEnd => exact ⟨hm, hR⟩
          case atEndIx m0 => exact ⟨Nat.max_le.mpr ⟨hR.1, hm⟩, hR.2⟩
          all_goals exact hR
        · exact hR⟩
    have mapInBd : ∀ e : SpillEnv, (e.hasWalk = true → accClean = true) →
        (∀ r, (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r)) →
        k1 < ws.accs.length → SpillEnvModels sp frameLo (e.mapVals walkUpdInBounds) st (some ws) accClean k? :=
      fun e heNW hRE hkLt => ⟨hSp, hMem,
        by
          rw [SpillEnv.mapVals_hasWalk rfl walkUpdInBounds_isWalk]
          exact heNW,
        k1, hK1Eq, hk1, fun r => by
        rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals walkUpdInBounds rfl]
        have hR := hRE r
        change (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r) at hR
        change (walkUpdInBounds (e.get r)).ModelsWalk ws k1 sp frameLo (st.vregs r)
        generalize e.get r = v at hR ⊢
        cases v
        all_goals dsimp only [walkUpdInBounds]
        all_goals try exact hR
        · rename_i next kind
          cases next
          · cases kind
            all_goals dsimp only
            · exact ⟨hkLt, hR.2⟩
            all_goals exact hR
          · exact hR
        · rename_i d next inB
          cases next
          · cases inB
            · dsimp only
              exact ⟨⟨hk1, fun _ => hkLt⟩, hR.2⟩
            · exact hR
          · exact hR⟩
    have mapAtEnd : ∀ e : SpillEnv, (e.hasWalk = true → accClean = true) →
        (∀ r, (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r)) →
        k1 = ws.accs.length → SpillEnvModels sp frameLo (e.mapVals walkUpdAtEnd) st (some ws) accClean k? :=
      fun e heNW hRE hkEq => ⟨hSp, hMem,
        by
          rw [SpillEnv.mapVals_hasWalk rfl walkUpdAtEnd_isWalk]
          exact heNW,
        k1, hK1Eq, hk1, fun r => by
        rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals walkUpdAtEnd rfl]
        have hR := hRE r
        change (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r) at hR
        change (walkUpdAtEnd (e.get r)).ModelsWalk ws k1 sp frameLo (st.vregs r)
        generalize e.get r = v at hR ⊢
        cases v
        all_goals dsimp only [walkUpdAtEnd]
        all_goals try exact hR
        · rename_i next kind
          cases next
          · cases kind
            all_goals dsimp only
            · exact hkEq ▸ hR.2
            all_goals exact hR
          · exact hR⟩
    have mapDup : ∀ (e : SpillEnv) (_heNW : e.hasWalk = true → accClean = true)
        (_hRE : ∀ r, (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r))
        (isNd : Bool), (∃ hkLt : k1 < ws.accs.length, (ws.accs[k1]'hkLt).isDup = !isNd) →
        SpillEnvModels sp frameLo (e.mapVals (walkUpdDup isNd)) st (some ws) accClean k? :=
      fun e heNW hRE isNd hD => ⟨hSp, hMem,
        by
          rw [SpillEnv.mapVals_hasWalk rfl (walkUpdDup_isWalk isNd)]
          exact heNW,
        k1, hK1Eq, hk1, fun r => by
        rw [SpillEnv.get, SpillEnv.mapVals, getList_mapVals (walkUpdDup isNd) rfl]
        have hR := hRE r
        change (e.get r).ModelsWalk ws k1 sp frameLo (st.vregs r) at hR
        change (walkUpdDup isNd (e.get r)).ModelsWalk ws k1 sp frameLo (st.vregs r)
        generalize e.get r = v at hR ⊢
        cases v
        all_goals dsimp only [walkUpdDup]
        all_goals try exact hR
        · rename_i next kind
          cases next
          · cases kind
            all_goals dsimp only
            case inBounds =>
              cases isNd
              · exact ⟨hD, hR.2⟩
              · exact ⟨hD, hR.2⟩
            all_goals exact hR
          · exact hR⟩
    cases t with
    | br _ _ _ _ _ | jmp _ _ | ret _ | unreach => exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
    | brCmp op l r _ _ _ _ =>
      dsimp only at hCond
      dsimp only [spillRefineWalkBranch]
      have hk64 : k1 < 2 ^ 64 := Nat.lt_of_le_of_lt hk1 hLen64
      split
      · rename_i hC
        simp only [Bool.and_eq_true, beq_iff_eq] at hC
        have hL := hRegs1 l
        have hR := hRegs1 r
        rw [hC.1] at hL
        rw [hC.2] at hR
        dsimp only [SpillVal.ModelsWalk] at hL hR
        split
        · rename_i hOpB
          exact mapInBd _ hNW1 hRegs1 (walk_brCmp_lt hk64 hLen64 hOpB (hL.2 ▸ hR ▸ hCond))
        · split
          · rename_i _ hOpB
            exact mapAtEnd _ hNW1 hRegs1 (walk_brCmp_eq hk64 hLen64 hk1 hOpB (hL.2 ▸ hR ▸ hCond))
          · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
      · split
        · rename_i hC
          simp only [Bool.and_eq_true, beq_iff_eq] at hC
          have hL := hRegs1 l
          have hR := hRegs1 r
          rw [hC.1] at hL
          rw [hC.2] at hR
          dsimp only [SpillVal.ModelsWalk] at hL hR
          split
          · rename_i hOpB
            exact mapInBd _ hNW1 hRegs1 (walk_brCmp_gt_lt hk64 hLen64 hOpB (hL ▸ hR.2 ▸ hCond))
          · split
            · rename_i _ hOpB
              exact mapAtEnd _ hNW1 hRegs1 (walk_brCmp_gt_eq hk64 hLen64 hk1 hOpB (hL ▸ hR.2 ▸ hCond))
            · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
        · split
          · rename_i c hL hR
            have hLM := hRegs1 l
            have hRM := hRegs1 r
            rw [hL] at hLM
            rw [hR] at hRM
            dsimp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hLM hRM
            split
            · rename_i hOpB
              exact mapAtEndIx _ hNW1 hRegs1 c.toNat (walk_brIx_ge hOpB (hLM ▸ hRM ▸ hCond))
            · split
              · rename_i _ hOpB
                exact mapAtEndIx _ hNW1 hRegs1 (c.toNat + 1) (walk_brIx_gt hOpB (hLM ▸ hRM ▸ hCond))
              · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
          · rename_i c hL hR
            have hLM := hRegs1 l
            have hRM := hRegs1 r
            rw [hL] at hLM
            rw [hR] at hRM
            dsimp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hLM hRM
            split
            · rename_i hOpB
              exact mapAtEndIx _ hNW1 hRegs1 c.toNat (walk_brIx_le_flip hOpB (hLM ▸ hRM ▸ hCond))
            · split
              · rename_i _ hOpB
                exact mapAtEndIx _ hNW1 hRegs1 (c.toNat + 1) (walk_brIx_lt_flip hOpB (hLM ▸ hRM ▸ hCond))
              · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
          · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
    | brCmpImm op l imm _ _ _ _ =>
      dsimp only at hCond
      dsimp only [spillRefineWalkBranch]
      split
      · rename_i hC
        simp only [Bool.and_eq_true, beq_iff_eq] at hC
        have hL := hRegs1 l
        rw [hC.1] at hL
        dsimp only [SpillVal.ModelsWalk] at hL
        split
        · rename_i hOpB
          exact mapInBd _ hNW1 hRegs1 (walk_brImm_lt hLen64 hk1 hOpB (hL.2 ▸ hC.2 ▸ hCond))
        · split
          · rename_i _ hOpB
            exact mapAtEnd _ hNW1 hRegs1 (walk_brImm_eq hLen64 hk1 hOpB (hL.2 ▸ hC.2 ▸ hCond))
          · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
      · split
        · rename_i hC
          simp only [Bool.and_eq_true, beq_iff_eq] at hC
          have hL := hRegs1 l
          rw [hC.1] at hL
          dsimp only [SpillVal.ModelsWalk] at hL
          rcases hL with ⟨hkLt, hByte⟩
          have hSlot := ws.valid.slotsValid k1 hkLt
          split
          · rename_i hOpB
            have hNd : (ws.accs[k1]'hkLt).isDup = false := by
              have h255 := walk_brDup_nd _ hOpB (hByte ▸ hC.2 ▸ hCond)
              unfold ValidAccSlot at hSlot
              cases hd : (ws.accs[k1]'hkLt).isDup
              · rfl
              · simp only [hd, ↓reduceIte] at hSlot
                have hR8 : ws.s0.readU8 (accPtr ACC_MEM_LO ws.accs k1) =
                    ws.initMem (accPtr ACC_MEM_LO ws.accs k1) := rfl
                rw [hR8] at hSlot
                exact absurd (hSlot.1.symm.trans h255) hSlot.2
            exact mapDup _ hNW1 hRegs1 true ⟨hkLt, hNd⟩
          · split
            · rename_i _ hOpB
              have hDup : (ws.accs[k1]'hkLt).isDup = true := by
                have hNe : ws.initMem (accPtr ACC_MEM_LO ws.accs k1) ≠ 0xFF := fun hEq => by
                  have hCond' := hCond
                  rw [hByte, hEq, hC.2] at hCond'
                  exact walk_brDup_dup hOpB hCond'
                unfold ValidAccSlot at hSlot
                cases hd : (ws.accs[k1]'hkLt).isDup
                · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hSlot
                  exact absurd hSlot.1 hNe
                · rfl
              exact mapDup _ hNW1 hRegs1 false ⟨hkLt, hDup⟩
            · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
        · split
          · rename_i hC
            have hL := hRegs1 l
            rw [beq_iff_eq.mp hC] at hL
            dsimp only [SpillVal.ModelsWalk] at hL
            split
            · rename_i hOpB
              exact mapAtEndIx _ hNW1 hRegs1 (signExt32 imm).toNat (walk_brIx_ge hOpB (hL ▸ hCond))
            · split
              · rename_i _ hOpB
                exact mapAtEndIx _ hNW1 hRegs1 ((signExt32 imm).toNat + 1) (walk_brIx_gt hOpB (hL ▸ hCond))
              · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
          · split
            · rename_i hC
              simp only [Bool.and_eq_true, beq_iff_eq] at hC
              have hL := hRegs1 l
              rw [hC.1] at hL
              dsimp only [SpillVal.ModelsWalk] at hL
              rcases hL with ⟨hk0, hByte⟩
              have hSlot := ws.valid.slotsValid 0 hk0
              have hClean : accClean = true := hNW1 (SpillEnv.hasWalk_of_get_isWalk (by
                rw [hC.1]
                rfl))
              split
              · rename_i hOpB
                have hNd : (ws.accs[0]'hk0).isDup = false := by
                  have h255 := walk_brDup_nd _ hOpB (hByte ▸ hC.2 ▸ hCond)
                  unfold ValidAccSlot at hSlot
                  cases hd : (ws.accs[0]'hk0).isDup
                  · rfl
                  · simp only [hd, ↓reduceIte] at hSlot
                    have hR8 : ws.s0.readU8 (accPtr ACC_MEM_LO ws.accs 0) =
                        ws.initMem (accPtr ACC_MEM_LO ws.accs 0) := rfl
                    rw [hR8] at hSlot
                    exact absurd (hSlot.1.symm.trans h255) hSlot.2
                exact spillEnvModels_update_walk ws k1 sp frameLo _ st l (.acc0 (.state true))
                  accClean hK1Eq hSp hMem hNW1 (Or.inr hClean) hk1 hRegs1 ⟨hk0, hNd⟩
              · split
                · rename_i _ hOpB
                  have hDup : (ws.accs[0]'hk0).isDup = true := by
                    have hNe : ws.initMem (accPtr ACC_MEM_LO ws.accs 0) ≠ 0xFF := fun hEq => by
                      have hCond' := hCond
                      rw [hByte, hEq, hC.2] at hCond'
                      exact walk_brDup_dup hOpB hCond'
                    unfold ValidAccSlot at hSlot
                    cases hd : (ws.accs[0]'hk0).isDup
                    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hSlot
                      exact absurd hSlot.1 hNe
                    · rfl
                  exact spillEnvModels_update_walk ws k1 sp frameLo _ st l (.acc0 (.state false))
                    accClean hK1Eq hSp hMem hNW1 (Or.inr hClean) hk1 hRegs1 ⟨hk0, hDup⟩
                · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
            · split
              · rename_i hL
                have hLM := hRegs1 l
                rw [hL] at hLM
                dsimp only [SpillVal.ModelsWalk] at hLM
                have hClean : accClean = true := hNW1 (SpillEnv.hasWalk_of_get_isWalk (by
                  rw [hL]
                  rfl))
                have hLenNat : (UInt64.ofNat ws.accs.length).toNat = ws.accs.length := by
                  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64]
                split
                · rename_i hOpB
                  have hGe := walk_brIx_ge hOpB (hLM ▸ hCond)
                  rw [hLenNat] at hGe
                  exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                    (.accCountGe (signExt32 imm).toNat) accClean hK1Eq hSp hMem hNW1 (Or.inr hClean)
                    hk1 hRegs1 ⟨hGe, hLM⟩
                · split
                  · rename_i _ hOpB
                    have hGt := walk_brIx_gt hOpB (hLM ▸ hCond)
                    rw [hLenNat] at hGt
                    exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                      (.accCountGe ((signExt32 imm).toNat + 1)) accClean hK1Eq hSp hMem hNW1
                      (Or.inr hClean) hk1 hRegs1 ⟨hGt, hLM⟩
                  · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
              · rename_i m0 hL
                have hLM := hRegs1 l
                rw [hL] at hLM
                dsimp only [SpillVal.ModelsWalk] at hLM
                have hClean : accClean = true := hNW1 (SpillEnv.hasWalk_of_get_isWalk (by
                  rw [hL]
                  rfl))
                have hLenNat : (UInt64.ofNat ws.accs.length).toNat = ws.accs.length := by
                  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen64]
                split
                · rename_i hOpB
                  have hGe := walk_brIx_ge hOpB (hLM.2 ▸ hCond)
                  rw [hLenNat] at hGe
                  exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                    (.accCountGe (max m0 (signExt32 imm).toNat)) accClean hK1Eq hSp hMem hNW1
                    (Or.inr hClean) hk1 hRegs1 ⟨Nat.max_le.mpr ⟨hLM.1, hGe⟩, hLM.2⟩
                · split
                  · rename_i _ hOpB
                    have hGt := walk_brIx_gt hOpB (hLM.2 ▸ hCond)
                    rw [hLenNat] at hGt
                    exact spillEnvModels_update_walk ws k1 sp frameLo _ st l
                      (.accCountGe (max m0 ((signExt32 imm).toNat + 1))) accClean hK1Eq hSp hMem hNW1
                      (Or.inr hClean) hk1 hRegs1 ⟨Nat.max_le.mpr ⟨hLM.1, hGt⟩, hLM.2⟩
                  · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
              · exact ⟨hSp, hMem, hNW1, k1, hK1Eq, hk1, hRegs1⟩
theorem spillRefineBranch_sound (sp frameLo : Int) (env : SpillEnv) (t : Term) (st : IRState)
    (taken : Bool) (hMod : SpillEnvModels sp frameLo env st)
    (hCond : match t with
      | .br cond _ _ _ _ => (st.vregs cond != 0) = taken
      | .brCmp op l r _ _ _ _ => op.evalU64 (st.vregs l) (st.vregs r) = taken
      | .brCmpImm op l imm _ _ _ _ => op.evalU64 (st.vregs l) (signExt32 imm) = taken
      | _ => True) :
    SpillEnvModels sp frameLo (spillRefineBranch env t taken) st :=
  spillRefineBranch_sound_walk sp frameLo env t st taken none false true none rfl hMod hCond
/-! ## 4. Block-Entry / CFG Edge Transfer (`checkSpillEdge`, `spillBlockEntry_sound`) -/
def bindSpillParams (env : SpillEnv) (params args : Array VReg) : SpillEnv :=
  (params.toList.zip (args.toList.map env.get)).foldl (fun acc kv => acc.set kv.1 kv.2) env
def checkWalkEdge0 (bound tgtEnv : SpillEnv) : Bool :=
  tgtEnv.entries.any (fun p => match tgtEnv.get p.1 with
    | .accWalk false .any | .accIdx _ false false => true | _ => false) &&
  tgtEnv.entries.all fun p => match tgtEnv.get p.1 with
    | .accWalk false .any => bound.get p.1 == .inputPtr 8 8
    | .accIdx false false false => bound.get p.1 == .const 0
    | .accIdx true false false => bound.get p.1 == .accCount
    | tv => !tv.isWalkStep && SpillVal.le (bound.get p.1) tv
def checkWalkEdgeSucc (bound tgtEnv : SpillEnv) : Bool :=
  tgtEnv.entries.any (fun p => match tgtEnv.get p.1 with
    | .accWalk false .any | .accIdx _ false false => true | _ => false) &&
  tgtEnv.entries.all fun p => match tgtEnv.get p.1 with
    | .accWalk false .any => bound.get p.1 == .accWalk true .any
    | .accIdx d false false => bound.get p.1 == .accIdx d true false
    | tv => !tv.isWalkStep && SpillVal.le (bound.get p.1) tv
def checkSpillEdge (srcEnv dstEnv : SpillEnv) (params args : Array VReg)
    (useWalk : Bool := false) (allowWalkStep : Bool := true) : Bool :=
  let bound := bindSpillParams srcEnv params args
  params.size == args.size &&
  (bound.le dstEnv ||
    (useWalk && allowWalkStep && (checkWalkEdge0 bound dstEnv || checkWalkEdgeSucc bound dstEnv)))
private theorem bindParallel_models (sp frameLo : Int) (f : VReg → SpillVal) (g : VReg → UInt64)
    (hFG : ∀ r, (f r).Models sp frameLo (g r)) :
    ∀ (ps args : List VReg) (env : SpillEnv) (st : IRState), SpillEnvModels sp frameLo env st →
      SpillEnvModels sp frameLo ((ps.zip (args.map f)).foldl (fun acc kv => acc.set kv.1 kv.2) env)
        (bindParallelVals st (ps.zip (args.map g)))
  | [], _, _, _, hMod => hMod
  | _, [], _, _, hMod => by simp [List.zip_nil_right, bindParallelVals, hMod]
  | p :: ps, a :: args, env, st, hMod =>
      bindParallel_models sp frameLo f g hFG ps args (env.set p (f a)) (st.setVReg p (g a))
        (spillEnvModels_set sp frameLo env st p (f a) (g a) hMod (hFG a))
private theorem bindParallelVals_mem (ir : IRState) (xs : List (VReg × UInt64)) :
    (bindParallelVals ir xs).mem = ir.mem := by
  induction xs generalizing ir with
  | nil => rfl
  | cons kv rest ih => exact ih (ir.setVReg kv.1 kv.2)

private theorem bindParallelVals_modelsWalk (ws : SpillWalkSpec) (k : Nat) (sp frameLo : Int)
    (f : VReg → SpillVal) (g : VReg → UInt64)
    (hFG : ∀ a, (f a).ModelsWalk ws k sp frameLo (g a))
    (ps args' : List VReg) (env : SpillEnv) (ir : IRState)
    (hE : ∀ r, (env.get r).ModelsWalk ws k sp frameLo (ir.vregs r)) :
    ∀ r, ((ps.zip (args'.map f)).foldl (fun acc kv => acc.set kv.1 kv.2) env |>.get r).ModelsWalk
      ws k sp frameLo ((bindParallelVals ir (ps.zip (args'.map g))).vregs r) := by
  induction ps generalizing args' env ir with
  | nil => exact hE
  | cons p ps ih =>
    cases args' with
    | nil => exact hE
    | cons a as =>
      apply ih as (env.set p (f a)) (ir.setVReg p (g a))
      intro r
      by_cases hrd : r = p
      · subst hrd
        simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hFG a
      · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
          Bool.false_eq_true, ↓reduceIte, IRState.setVReg_ne ir p r (g a) hrd]
        exact hE r

theorem spillBlockEntry_sound_walk (sp frameLo : Int) (srcEnv dstEnv : SpillEnv)
    (params args : Array VReg) (st : IRState)
    (walk? : Option SpillWalkSpec := none) (useWalk : Bool := false)
    (srcClean tgtClean : Bool := true) (allowWalkStep : Bool := true) (k? : Option Nat := none)
    (hWalk : walk?.isSome = useWalk)
    (hClean : tgtClean = true → srcClean = true)
    (hTgtNoWalk : tgtClean = false → dstEnv.hasWalk = false)
    (hSrc : SpillEnvModels sp frameLo srcEnv st walk? srcClean k?)
    (hCheck : checkSpillEdge srcEnv dstEnv params args useWalk allowWalkStep = true) :
    SpillEnvModels sp frameLo dstEnv (bindBlockParams params args st) walk? tgtClean
      (if allowWalkStep then none else k?) := by
  simp only [checkSpillEdge, Bool.and_eq_true, Bool.or_eq_true] at hCheck
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    simp only [Bool.false_eq_true, false_and, or_false] at hCheck
    exact spillEnv_le_sound sp frameLo _ dstEnv _ hCheck.2
      (bindParallel_models sp frameLo srcEnv.get st.vregs hSrc.2 params.toList args.toList srcEnv st hSrc)
  | some ws =>
    obtain ⟨hSp, hMem, hNW, k, hKEq, hk, hRegs⟩ := hSrc
    have hBind : ∃ kB, kB ≤ ws.accs.length ∧
        (∀ r, ((bindSpillParams srcEnv params args).get r).ModelsWalk ws kB sp frameLo
          ((bindBlockParams params args st).vregs r)) :=
      ⟨k, hk, bindParallelVals_modelsWalk ws k sp frameLo srcEnv.get st.vregs hRegs
        params.toList args.toList srcEnv st hRegs⟩
    obtain ⟨kB, hkB, hBRegs⟩ := hBind
    have hMemB : tgtClean = true → ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        (bindBlockParams params args st).mem a = ws.initMem a := by
      intro hTC a ha
      rw [LowerProofs.bindBlockParams, bindParallelVals_mem]
      exact hMem (hClean hTC) a ha
    have hSpB : ((bindBlockParams params args st).stackPtr.toNat : Int) = sp := by
      simpa [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using hSp
    have hTgtNW : dstEnv.hasWalk = true → tgtClean = true := fun hHW => by
      cases hc : tgtClean
      · exact absurd hHW (by simp [hTgtNoWalk hc])
      · rfl
    rcases hCheck.2 with hLe | hWEdge
    · refine ⟨hSpB, hMemB, hTgtNW, k, ?_, hk, fun r => ?_⟩
      · cases allowWalkStep
        · exact hKEq
        · exact trivial
      · have hBRegsK := bindParallelVals_modelsWalk ws k sp frameLo srcEnv.get st.vregs hRegs
          params.toList args.toList srcEnv st hRegs
        by_cases hMemD : ∃ v, (r, v) ∈ dstEnv.entries
        · rcases hMemD with ⟨v, hv⟩
          exact spillVal_le_sound_walk ws k sp frameLo _ (dstEnv.get r) _
            (List.all_eq_true.mp hLe (r, v) hv) (hBRegsK r)
        · simp [SpillEnv.get, getList_none r dstEnv.entries (fun v hv => hMemD ⟨v, hv⟩),
            SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
    · have hAllow : allowWalkStep = true := hWEdge.1.2
      subst hAllow
      have hTC : tgtClean = true := by
        cases hc : tgtClean
        · exfalso
          have hNW0 : dstEnv.hasWalk = false := hTgtNoWalk hc
          have hasAnyWalk :
              (dstEnv.entries.any fun p => match dstEnv.get p.1 with
                | .accWalk false .any | .accIdx _ false false => true | _ => false) = true →
              dstEnv.hasWalk = true := fun hAny => by
            obtain ⟨p, hpMem, hp⟩ := List.any_eq_true.mp hAny
            apply List.any_eq_true.mpr ⟨p, hpMem, ?_⟩
            cases hg : dstEnv.get p.1
            all_goals rw [hg] at hp
            all_goals try exact Bool.noConfusion hp
            all_goals rfl
          rcases hWEdge.2 with hE0 | hES
          · simp only [checkWalkEdge0, Bool.and_eq_true] at hE0
            exact absurd (hasAnyWalk hE0.1) (by simp [hNW0])
          · simp only [checkWalkEdgeSucc, Bool.and_eq_true] at hES
            exact absurd (hasAnyWalk hES.1) (by simp [hNW0])
        · rfl
      rcases hWEdge.2 with hE0 | hES
      · simp only [checkWalkEdge0, Bool.and_eq_true, List.all_eq_true] at hE0
        refine ⟨hSpB, hMemB, hTgtNW, 0, trivial, Nat.zero_le _, fun r => ?_⟩
        by_cases hMemD : ∃ v, (r, v) ∈ dstEnv.entries
        · rcases hMemD with ⟨v, hv⟩
          have hSpec := hE0.2 (r, v) hv
          have hBR := hBRegs r
          cases hD : dstEnv.get r
          all_goals rw [hD] at hSpec
          case accWalk next kind =>
            cases next
            · cases kind
              all_goals try exact Bool.noConfusion hSpec
              have hEq := beq_iff_eq.mp hSpec
              rw [hEq] at hBR
              simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hBR
              have hPtr : (bindBlockParams params args st).vregs r = ACC_MEM_LO + 8 := by
                apply UInt64.toNat_inj.mp
                have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
                have h8 : (8 : UInt64).toNat = 8 := rfl
                rw [UInt64.toNat_add, hA, h8, Nat.mod_eq_of_lt (by decide)]
                omega
              exact ⟨Nat.zero_le _, hPtr.trans (accWalk_zero ws.accs).symm⟩
            · exact Bool.noConfusion hSpec
          case accIdx d next inB =>
            cases next
            · cases inB
              · cases d
                · have hEq := beq_iff_eq.mp hSpec
                  rw [hEq] at hBR
                  simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hBR ⊢
                  exact ⟨⟨Nat.zero_le _, fun h => Bool.noConfusion h⟩, by simp [hBR]⟩
                · have hEq := beq_iff_eq.mp hSpec
                  rw [hEq] at hBR
                  simp only [SpillVal.ModelsWalk] at hBR ⊢
                  exact ⟨⟨Nat.zero_le _, fun h => Bool.noConfusion h⟩, by simp [hBR]⟩
              · exact absurd hSpec (by simp [SpillVal.isWalkStep])
            · exact absurd hSpec (by simp [SpillVal.isWalkStep])
          all_goals
            simp only [Bool.and_eq_true, Bool.not_eq_true', SpillVal.isWalkStep] at hSpec
            first
            | exact False.elim (Bool.noConfusion hSpec.1)
            | exact modelsWalk_of_not_walkStep (by simp [SpillVal.isWalkStep])
                (spillVal_le_sound_walk ws kB sp frameLo _ _ _ hSpec.2 hBR)
        · simp [SpillEnv.get, getList_none r dstEnv.entries (fun v hv => hMemD ⟨v, hv⟩),
            SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
      · simp only [checkWalkEdgeSucc, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hES
        obtain ⟨⟨p0, hp0Mem, hp0Kind⟩, hAll⟩ := hES
        have hkSucc : kB + 1 ≤ ws.accs.length := by
          have hP := hAll p0 hp0Mem
          have hBR0 := hBRegs p0.1
          cases hD0 : dstEnv.get p0.1
          all_goals rw [hD0] at hp0Kind hP
          all_goals try contradiction
          case accWalk next kind =>
            cases next
            · cases kind
              all_goals try contradiction
              rw [beq_iff_eq.mp hP] at hBR0
              exact hBR0.1
            · contradiction
          case accIdx d next inB =>
            cases next
            · cases inB
              · rw [beq_iff_eq.mp hP] at hBR0
                exact hBR0.1.1
              · contradiction
            · contradiction
        refine ⟨hSpB, hMemB, hTgtNW, kB + 1, trivial, hkSucc, fun r => ?_⟩
        by_cases hMemD : ∃ v, (r, v) ∈ dstEnv.entries
        · rcases hMemD with ⟨v, hv⟩
          have hSpec := hAll (r, v) hv
          have hBR := hBRegs r
          cases hD : dstEnv.get r
          all_goals rw [hD] at hSpec
          case accWalk next kind =>
            cases next
            · cases kind
              all_goals try exact Bool.noConfusion hSpec
              rw [beq_iff_eq.mp hSpec] at hBR
              exact ⟨hkSucc, hBR.2.2⟩
            · exact Bool.noConfusion hSpec
          case accIdx d next inB =>
            cases next
            · cases inB
              · rw [beq_iff_eq.mp hSpec] at hBR
                exact ⟨⟨hkSucc, fun h => Bool.noConfusion h⟩, hBR.2⟩
              · exact absurd hSpec (by simp [SpillVal.isWalkStep])
            · exact absurd hSpec (by simp [SpillVal.isWalkStep])
          all_goals
            simp only [Bool.and_eq_true, Bool.not_eq_true', SpillVal.isWalkStep] at hSpec
            first
            | exact False.elim (Bool.noConfusion hSpec.1)
            | exact modelsWalk_of_not_walkStep (by simp [SpillVal.isWalkStep])
                (spillVal_le_sound_walk ws kB sp frameLo _ _ _ hSpec.2 hBR)
        · simp [SpillEnv.get, getList_none r dstEnv.entries (fun v hv => hMemD ⟨v, hv⟩),
            SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
/-- Jumping across a CFG edge with block parameters preserves `SpillEnvModels`. -/
theorem spillBlockEntry_sound (sp frameLo : Int) (srcEnv dstEnv : SpillEnv)
    (params args : Array VReg) (st : IRState) (hSrc : SpillEnvModels sp frameLo srcEnv st)
    (hCheck : checkSpillEdge srcEnv dstEnv params args = true) :
    SpillEnvModels sp frameLo dstEnv (bindBlockParams params args st) :=
  spillBlockEntry_sound_walk sp frameLo srcEnv dstEnv params args st none false true true true none
    rfl (fun _ => rfl) (fun h => Bool.noConfusion h) hSrc hCheck
/-! ## 5. Call and Return Frame-Summary Transfer (`spillCall_sound`, `spillReturn_sound`) -/
structure SpillCallSummary where
  calleeParams      : Array VReg
  calleeEntry       : SpillEnv
  calleeRetVal      : SpillVal
  calleeInit        : List (Int × Int) := []
  calleeWrites      : List (Int × Int) := []
  entryClean        : Bool := false
  preservesAccClean : Bool := false
  deriving Repr, BEq, Inhabited
def SpillCallSummary.fixesWalkIdx (s : SpillCallSummary) : Bool :=
  s.preservesAccClean && !s.calleeRetVal.isWalkIdxFree
def rebaseSpillVal (delta : Int) : SpillVal → SpillVal
  | .stackPtr bl bh l h => .stackPtr (bl + delta) (bh + delta) (l + delta) (h + delta)
  | v => if v.isWalk then .unknown else v
/-- Rebase caller-stack pointers returned from a callee frame (`retDelta = calleeSp - callerSp`). -/
def rebaseReturnVal (retDelta : Int) : SpillVal → SpillVal
  | .stackPtr bl bh l h =>
      if bh ≤ -retDelta then .stackPtr (bl + retDelta) (bh + retDelta) (l + retDelta) (h + retDelta)
      else .unknown
  | .purePtrBox _ => .unknown
  | v => if v.isWalk then .unknown else v
def callRetVal (preserveWalk : Bool) (retDelta : Int) (v : SpillVal) : SpillVal :=
  if preserveWalk && v.isWalk then v else rebaseReturnVal retDelta v
/-- Concrete dirty-absence model for `sp`-relative half-open byte spans `[iv.1, iv.2)`. -/
def SpillWrittenModels (D : UInt64 → Prop) (sp : UInt64) (w : List (Int × Int)) : Prop :=
  ∀ iv ∈ w, ∀ a : UInt64,
    (sp.toNat : Int) + iv.1 ≤ (a.toNat : Int) → (a.toNat : Int) < (sp.toNat : Int) + iv.2 → ¬ D a
/-- Insert and coalesce touching/overlapping `sp`-relative clean spans. -/
def writtenInsert (iv : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [iv]
  | h :: t =>
    if h.1 ≤ iv.2 && iv.1 ≤ h.2 then writtenInsert (min h.1 iv.1, max h.2 iv.2) t
    else h :: writtenInsert iv t
def ivCoveredBy (x : Int × Int) (ws : List (Int × Int)) : Bool :=
  decide (x.2 ≤ x.1) || ws.any (fun y => decide (y.1 ≤ x.1 ∧ x.2 ≤ y.2))
def writtenLe (a b : List (Int × Int)) : Bool := b.all (fun x => ivCoveredBy x a)
def writtenFilterCall (ws : List (Int × Int)) : List (Int × Int) :=
  ws.filter (fun iv => decide (iv.2 ≤ 0))
def writtenInsertVal (spLo spHi : Int) (pv : SpillVal) (n : Nat) (w : List (Int × Int)) :
    List (Int × Int) :=
  match spillAddr pv with
  | .stackPtr _ _ l h =>
    if l == h && 0 < n && 0 < spLo + l && spHi + l + (n : Int) ≤ 2 ^ 64 then
      writtenInsert (l, l + (n : Int)) w
    else w
  | _ => w
def writtenAfterStmt (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv)
    (w : List (Int × Int)) : Stmt → List (Int × Int)
  | .store sz b o _ | .storeImm sz b o _ =>
    writtenInsertVal spLo spHi (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz) w
  | .storeStack sz o _ | .storeStackImm sz o _ =>
    writtenInsertVal spLo spHi (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz) w
  | .syscall _ sym args =>
    (syscallWriteSpans env sym args).foldl (fun acc pn => writtenInsertVal spLo spHi pn.1 pn.2 acc) w
  | _ => w
def writtenAfterCall (calleeWrites w : List (Int × Int)) : List (Int × Int) :=
  calleeWrites.foldl (fun acc iv => writtenInsert (iv.1 + 4096, iv.2 + 4096) acc) (writtenFilterCall w)
def callEntryEnv (callerEnv : SpillEnv) (calleeParams args : Array VReg) (delta : Int)
    (preserveWalk : Bool := false) : SpillEnv :=
  (calleeParams.toList.zip (args.toList.map fun r =>
    let v := callerEnv.get r
    if preserveWalk && v.isWalk then v else rebaseSpillVal delta v)).foldl
    (fun acc kv => acc.set kv.1 kv.2) ⟨[]⟩
def checkSpillCallSummary (callerSp calleeSp : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary)
    (callerWritten : List (Int × Int) := []) (useWalk : Bool := false) : Bool :=
  let preserveEntry := useWalk && summary.entryClean
  let preserveRet := useWalk && summary.preservesAccClean
  let afterRet := match dst? with
    | some d => callerEnv.set d (callRetVal preserveRet (calleeSp - callerSp) summary.calleeRetVal)
    | none => callerEnv
  let initOk := summary.calleeInit.all fun iv =>
    decide (iv.2 ≤ -(calleeSp - callerSp)) &&
    ivCoveredBy (iv.1 + (calleeSp - callerSp), iv.2 + (calleeSp - callerSp)) callerWritten
  summary.calleeParams.size == args.size &&
  (!preserveRet || summary.entryClean) &&
  (callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSp) preserveEntry).le
    summary.calleeEntry &&
  initOk && afterRet.le postEnv
def enterCallState (callerSt : IRState) (calleeParams args : Array VReg) (calleeSp : UInt64) : IRState :=
  bindParallelVals { callerSt with vregs := fun _ => 0, stackPtr := calleeSp }
    (calleeParams.toList.zip (args.toList.map callerSt.vregs))
def returnToCallerState (callerSt : IRState) (dst? : Option VReg) (retVal : UInt64)
    (retMem : UInt64 → UInt8) : IRState :=
  let st1 := callerSt.setMem retMem
  match dst? with | some d => st1.setVReg d retVal | none => st1
theorem ivCoveredBy_sound {D : UInt64 → Prop} {sp : UInt64} {x : Int × Int} {ws : List (Int × Int)}
    (hMod : SpillWrittenModels D sp ws) (hCov : ivCoveredBy x ws = true) :
    ∀ a : UInt64, (sp.toNat : Int) + x.1 ≤ (a.toNat : Int) →
      (a.toNat : Int) < (sp.toNat : Int) + x.2 → ¬ D a := by
  intro a hLo hHi
  simp only [ivCoveredBy, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hCov
  rcases hCov with hEmpty | ⟨y, hyMem, hyLo, hyHi⟩
  · omega
  · exact hMod y hyMem a (by omega) (by omega)
theorem writtenLe_sound {D : UInt64 → Prop} {sp : UInt64} {a b : List (Int × Int)}
    (hLe : writtenLe a b = true) (hMod : SpillWrittenModels D sp a) : SpillWrittenModels D sp b := by
  intro x hx
  exact ivCoveredBy_sound hMod (List.all_eq_true.mp hLe x hx)
theorem writtenInsert_sound {D : UInt64 → Prop} {sp : UInt64} {iv : Int × Int} {ws : List (Int × Int)}
    (hIv : ∀ a : UInt64, (sp.toNat : Int) + iv.1 ≤ (a.toNat : Int) →
      (a.toNat : Int) < (sp.toNat : Int) + iv.2 → ¬ D a)
    (hWs : SpillWrittenModels D sp ws) : SpillWrittenModels D sp (writtenInsert iv ws) := by
  induction ws generalizing iv with
  | nil =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact hIv
  | cons h t ih =>
    simp only [writtenInsert]
    split
    · rename_i hOv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOv
      apply ih _ (fun x hx => hWs x (List.mem_cons_of_mem h hx))
      intro a hLo hHi hD
      by_cases hInH : (sp.toNat : Int) + h.1 ≤ (a.toNat : Int) ∧ (a.toNat : Int) < (sp.toNat : Int) + h.2
      · exact hWs h (List.mem_cons_self ..) a hInH.1 hInH.2 hD
      · exact hIv a (by omega) (by omega) hD
    · intro x hx
      cases hx with
      | head => exact hWs h (List.mem_cons_self ..)
      | tail _ hMem => exact ih hIv (fun y hy => hWs y (List.mem_cons_of_mem h hy)) x hMem
theorem spillWrittenModels_mono {D D' : UInt64 → Prop} {sp : UInt64} {w : List (Int × Int)}
    (hSub : ∀ a, D' a → D a) (hMod : SpillWrittenModels D sp w) : SpillWrittenModels D' sp w :=
  fun iv hMem a hLo hHi hD => hMod iv hMem a hLo hHi (hSub a hD)
private theorem writtenInsertVal_sound {D D' : UInt64 → Prop} {spLo spHi sp frameLo : Int}
    {addr : UInt64} {n : Nat} {pv : SpillVal} {ir : IRState} {w : List (Int × Int)}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp)
    (hSub : ∀ a, D' a → D a) (hMod : pv.Models sp frameLo addr)
    (hClean : 0 < addr.toNat → addr.toNat + n ≤ 2 ^ 64 →
      ∀ a : UInt64, addr.toNat ≤ a.toNat → a.toNat < addr.toNat + n → ¬ D' a)
    (hW : SpillWrittenModels D ir.stackPtr w) :
    SpillWrittenModels D' ir.stackPtr (writtenInsertVal spLo spHi pv n w) := by
  have hW' := spillWrittenModels_mono hSub hW
  dsimp only [writtenInsertVal]
  split
  · rename_i bl bh l h hEq
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      obtain ⟨⟨⟨rfl, hn⟩, hSpLo⟩, hSpHi⟩ := hCond
      unfold SpillVal.Models at hMod
      rw [hEq] at hMod
      apply writtenInsert_sound _ hW'
      intro a hALo hAHi
      exact hClean (by omega) (by omega) a (by omega) (by omega)
    · exact hW'
  · exact hW'
private theorem storeSpan_writtenInsert {D : UInt64 → Prop} {spLo spHi sp frameLo : Int}
    {addr : UInt64} {sz : MemSize} {v : SpillVal} {ir : IRState} {w : List (Int × Int)}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp)
    (hMod : v.Models sp frameLo addr)
    (hW : SpillWrittenModels D ir.stackPtr w) :
    SpillWrittenModels
      (fun a => D a ∧ ¬ (∃ k < ProgramRefinement.memSizeNat sz, a = addr + UInt64.ofNat k))
      ir.stackPtr (writtenInsertVal spLo spHi v (rodataStride sz) w) := by
  have hSz : ProgramRefinement.memSizeNat sz = rodataStride sz := by
    cases sz
    all_goals rfl
  refine writtenInsertVal_sound hLo hHi hSp (fun _ => And.left) hMod (fun _ hNW a haLo haHi hPair => ?_) hW
  have hK : (a.toNat - (addr.toNat : Int)).toNat < ProgramRefinement.memSizeNat sz := by omega
  apply hPair.2 ⟨_, hK, UInt64.toNat_inj.mp ?_⟩
  rw [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega
/-- Statement transfer updates `written` cleanly for stores while preserving prior clean spans. -/
theorem writtenAfterStmt_sound (D : UInt64 → Prop) (sp spLo spHi frameLo : Int) (sa : Nat)
    (env : SpillEnv) (w : List (Int × Int)) (s : Stmt) (ir ir' : IRState)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hEnv : SpillEnvModels sp frameLo env ir)
    (hW : SpillWrittenModels D ir.stackPtr w) (hEval : evalIRStmt s ir = some ir') :
    SpillWrittenModels (ProgramRefinement.stmtNextDirty D ir s) ir'.stackPtr
      (writtenAfterStmt spLo spHi frameLo sa env w s) := by
  have hSp := ProgramBlockRefinement.evalIRStmt_sp s ir ir' hEval
  rw [hSp]
  cases s with
  | store sz b o _ | storeImm sz b o _ =>
    exact storeSpan_writtenInsert hLo hHi hEnv.1
      (spillShiftAddrRange_sound sp spLo spHi frameLo (env.get b) (ir.vregs b) o hLo hHi (hEnv.2 b)) hW
  | storeStack sz o _ | storeStackImm sz o _ =>
    exact storeSpan_writtenInsert hLo hHi hEnv.1
      (spillFrameSlotRange_sound sp spLo spHi frameLo sa o ir hLo hHi hEnv.1) hW
  | syscall _ _ _ | call _ _ _ => simp [evalIRStmt] at hEval
  | _ => exact hW
private theorem evalCallArg_idx (ir : IRState) (env : SpillEnv) (sp frameLo : Int)
    (hEnv : SpillEnvModels sp frameLo env ir) (args : Array VReg) (i : Nat) :
    ((args[i]?.map env.get).getD .unknown).Models sp frameLo
      (if h : i < args.size then ir.vregs args[i] else 0) := by
  by_cases hi : i < args.size
  · simp [hi, hEnv.2]
  · simp [hi, SpillVal.Models, spillAddr]
private theorem sysvar_ptr_good {p : UInt64} (hPos : 0 < p.toNat)
    (hNoAbort : p.toNat ≥ ACC_MEM_LO.toNat ∨ p.toNat % 8 ≠ 0 → False) :
    p ≠ 0 ∧ p.toNat < 0x400000000 ∧ p.toNat % 8 = 0 := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, UInt64.toNat_zero] at hPos
    exact absurd hPos (Nat.not_lt_zero _)
  · exact Classical.byContradiction fun hNot => hNoAbort (by
      rw [hAcc]
      omega)
/-- Successful syscalls mark their unconditionally overwritten stack output spans clean. -/
theorem writtenAfterSyscall_sound (D : UInt64 → Prop) (sp spLo spHi frameLo : Int)
    (sa : Nat) (env : SpillEnv) (w : List (Int × Int)) (dst? : Option VReg) (sym : String)
    (args : Array VReg) (ir : IRState) (rv : UInt64) (mem' : UInt64 → UInt8) (md env' : CompileProofs.SvmMeta)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hEnv : SpillEnvModels sp frameLo env ir)
    (hW : SpillWrittenModels D ir.stackPtr w)
    (hSys : CompileProofs.solanaSyscallSem.call sym (ProgramRefinement.evalCallArgs ir args) ir.mem md =
      some (rv, mem', env')) :
    SpillWrittenModels (ProgramRefinement.stmtNextDirty D ir (.syscall dst? sym args))
      (match dst? with | some d => (ir.setMem mem').setVReg d rv | none => ir.setMem mem').stackPtr
      (writtenAfterStmt spLo spHi frameLo sa env w (.syscall dst? sym args)) := by
  have hSpRet :
      (match dst? with | some d => (ir.setMem mem').setVReg d rv | none => ir.setMem mem').stackPtr = ir.stackPtr := by
    cases dst?
    all_goals rfl
  rw [hSpRet]
  have hSub : ∀ a, ProgramRefinement.stmtNextDirty D ir (.syscall dst? sym args) a → D a :=
    fun _ => ProgramRefinement.stmtNextDirty_sub D ir _
  dsimp only [writtenAfterStmt, syscallWriteSpans]
  by_cases hMem : sym = "sol_memset_" ∨ sym = "sol_memcpy_"
  · have hCond : (sym == "sol_memset_" || sym == "sol_memcpy_") = true := by
      rcases hMem with rfl | rfl
      all_goals rfl
    simp only [hCond, ↓reduceIte]
    cases hA2 : (args[2]?.map env.get).getD .unknown with
    | const len =>
      simp only [List.foldl_cons, List.foldl_nil]
      refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 0)
        (fun _ hNW a haLo haHi hD => ?_) hW
      have hLenEq : (ProgramRefinement.evalCallArgs ir args).2.2.1 = len := by
        have hM2 := evalCallArg_idx ir env sp frameLo hEnv args 2
        rw [hA2] at hM2
        exact hM2
      have hArg2 : (if h : 2 < args.size then ir.vregs args[2] else 0) = len := by
        simpa only [ProgramRefinement.evalCallArgs] using hLenEq
      have haLt := a.toNat_lt
      rcases hMem with rfl | rfl
      · apply hD.2
        simp only [ProgramRefinement.syscallCleared, ProgramRefinement.evalCallArgs, hArg2]
        refine ⟨a.toNat - (if h : 0 < args.size then ir.vregs args[0] else 0).toNat, by omega,
          UInt64.toNat_inj.mp ?_⟩
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · apply hD.2
        simp only [ProgramRefinement.syscallCleared, hLenEq]
        have hNonOv : (ProgramRefinement.evalCallArgs ir args).1.toNat + len.toNat ≤
            (ProgramRefinement.evalCallArgs ir args).2.1.toNat ∨
            (ProgramRefinement.evalCallArgs ir args).2.1.toNat + len.toNat ≤
            (ProgramRefinement.evalCallArgs ir args).1.toNat :=
          Classical.byContradiction fun hOv => by
            by_cases hLen0 : len = 0
            · subst hLen0
              apply hOv
              simp only [UInt64.toNat_zero, Nat.add_zero]
              exact Nat.le_total _ _
            · have hPQ : (decide ((ProgramRefinement.evalCallArgs ir args).1.toNat + len.toNat ≤
                  (ProgramRefinement.evalCallArgs ir args).2.1.toNat) ||
                  decide ((ProgramRefinement.evalCallArgs ir args).2.1.toNat + len.toNat ≤
                  (ProgramRefinement.evalCallArgs ir args).1.toNat)) = false := by
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                exact ⟨fun h => hOv (Or.inl h), fun h => hOv (Or.inr h)⟩
              simp only [CompileProofs.solanaSyscallSem, sysMemcpy_eq_loop, hLenEq, bne_iff_ne.mpr hLen0,
                hPQ, Bool.not_false, Bool.and_true, ↓reduceIte] at hSys
              cases hSys
        simp only [ProgramRefinement.evalCallArgs] at hNonOv ⊢
        exact ⟨hNonOv, hNW, haLo, haHi⟩
    | _ => exact spillWrittenModels_mono hSub hW
  · have hCond1 : (sym == "sol_memset_" || sym == "sol_memcpy_") = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h => hMem (Or.inl h), fun h => hMem (Or.inr h)⟩
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte]
    by_cases hCmp : sym = "sol_memcmp_"
    · subst hCmp
      simp only [show ("sol_memcmp_" == "sol_memcmp_") = true from rfl, ↓reduceIte,
        List.foldl_cons, List.foldl_nil]
      refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 3)
        (fun _ _ a haLo haHi hD => ?_) hW
      have hMod4 : (ProgramRefinement.evalCallArgs ir args).2.2.2.1.toNat % 4 = 0 :=
        Classical.byContradiction fun hBad => by
          simp only [CompileProofs.solanaSyscallSem, sysMemcmp_unaligned_aborts _ _ _ _ _ hBad] at hSys
          cases hSys
      simp only [ProgramRefinement.evalCallArgs] at hMod4
      exact hD.2 ⟨hMod4, haLo, haHi⟩
    · have hCond2 : (sym == "sol_memcmp_") = false := beq_false_of_ne hCmp
      simp only [hCond2, Bool.false_eq_true, ↓reduceIte]
      by_cases hHash : sym = "sol_sha256" ∨ sym = "sol_keccak256" ∨ sym = "sol_blake3"
      · have hCond3 : (sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3") = true := by
          rcases hHash with rfl | rfl | rfl
          all_goals rfl
        simp only [hCond3, ↓reduceIte, List.foldl_cons, List.foldl_nil]
        refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 2)
          (fun _ _ a haLo haHi hD => ?_) hW
        have hSha : ((ProgramRefinement.evalCallArgs ir args).2.2.1 == 0 ||
            ((ProgramRefinement.evalCallArgs ir args).2.1 != 0 &&
              ((ProgramRefinement.evalCallArgs ir args).1 == 0 ||
               (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 != 0)) ||
            (ProgramRefinement.evalCallArgs ir args).2.1 > 20000) = false := by
          by_cases hC : ((ProgramRefinement.evalCallArgs ir args).2.2.1 == 0 ||
              ((ProgramRefinement.evalCallArgs ir args).2.1 != 0 &&
                ((ProgramRefinement.evalCallArgs ir args).1 == 0 ||
                 (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 != 0)) ||
              (ProgramRefinement.evalCallArgs ir args).2.1 > 20000) = true
          · rcases hHash with rfl | rfl | rfl
            all_goals (simp only [CompileProofs.solanaSyscallSem, sysSha256, sysKeccak256, sysBlake3,
                hC, ↓reduceIte] at hSys
                       cases hSys)
          · simp only [Bool.not_eq_true] at hC
            exact hC
        simp only [ProgramRefinement.evalCallArgs] at hSha
        rcases hHash with rfl | rfl | rfl
        all_goals exact hD.2 ⟨hSha, haLo, haHi⟩
      · have hCond3 : (sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3") = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨fun h => hHash (Or.inl h), fun h => hHash (Or.inr (Or.inl h))⟩,
            fun h => hHash (Or.inr (Or.inr h))⟩
        simp only [hCond3, Bool.false_eq_true, ↓reduceIte]
        by_cases hClk : sym = "sol_get_clock_sysvar"
        · subst hClk
          simp only [show ("sol_get_clock_sysvar" == "sol_get_clock_sysvar") = true from rfl, ↓reduceIte,
            List.foldl_cons, List.foldl_nil]
          refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 0)
            (fun hPos _ a haLo haHi hD => ?_) hW
          have hGood := sysvar_ptr_good hPos fun hBad => by
            have hBad' : (ProgramRefinement.evalCallArgs ir args).1.toNat ≥ ACC_MEM_LO.toNat ∨
                (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 ≠ 0 := hBad
            simp only [CompileProofs.solanaSyscallSem, sysGetClock_abort _ _ hBad'] at hSys
            cases hSys
          exact hD.2 ⟨hGood.1, hGood.2.1, hGood.2.2, haLo, haHi⟩
        · have hCond4 : (sym == "sol_get_clock_sysvar") = false := beq_false_of_ne hClk
          simp only [hCond4, Bool.false_eq_true, ↓reduceIte]
          by_cases hRent : sym = "sol_get_rent_sysvar"
          · subst hRent
            simp only [show ("sol_get_rent_sysvar" == "sol_get_rent_sysvar") = true from rfl, ↓reduceIte,
              List.foldl_cons, List.foldl_nil]
            refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 0)
              (fun hPos _ a haLo haHi hD => ?_) hW
            have hGood := sysvar_ptr_good hPos fun hBad => by
              have hBad' : (ProgramRefinement.evalCallArgs ir args).1.toNat ≥ ACC_MEM_LO.toNat ∨
                  (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 ≠ 0 := hBad
              simp only [CompileProofs.solanaSyscallSem, sysGetRent_abort _ _ hBad'] at hSys
              cases hSys
            exact hD.2 ⟨hGood.1, hGood.2.1, hGood.2.2, haLo, haHi⟩
          · have hCond5 : (sym == "sol_get_rent_sysvar") = false := beq_false_of_ne hRent
            simp only [hCond5, Bool.false_eq_true, ↓reduceIte, List.foldl_nil]
            exact spillWrittenModels_mono hSub hW
theorem writtenAfterSyscall_sound_walk (D : UInt64 → Prop) (sp spLo spHi frameLo : Int)
    (sa : Nat) (env : SpillEnv) (w : List (Int × Int)) (dst? : Option VReg) (sym : String)
    (args : Array VReg) (ir : IRState) (rv : UInt64) (mem' : UInt64 → UInt8) (md env' : CompileProofs.SvmMeta)
    (walk? : Option SpillWalkSpec) (accClean : Bool)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hEnv : SpillEnvModels sp frameLo env ir walk? accClean)
    (hW : SpillWrittenModels D ir.stackPtr w)
    (hSys : CompileProofs.solanaSyscallSem.call sym (ProgramRefinement.evalCallArgs ir args) ir.mem md =
      some (rv, mem', env')) :
    SpillWrittenModels (ProgramRefinement.stmtNextDirty D ir (.syscall dst? sym args))
      (match dst? with | some d => (ir.setMem mem').setVReg d rv | none => ir.setMem mem').stackPtr
      (writtenAfterStmt spLo spHi frameLo sa env w (.syscall dst? sym args)) := by
  cases walk? with
  | none =>
    exact writtenAfterSyscall_sound D sp spLo spHi frameLo sa env w dst? sym args ir rv mem' md env'
      hLo hHi hEnv hW hSys
  | some ws =>
    obtain ⟨hSp, _, _, k, _, _, hRegs⟩ := hEnv
    have hScrub : SpillEnvModels sp frameLo env.scrubWalk ir := ⟨hSp, fun r => by
      rw [SpillEnv.scrubWalk_get]
      cases hW : (env.get r).isWalk
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hR := hRegs r
        cases hv : env.get r
        all_goals rw [hv] at hR hW
        all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.ModelsWalk]
      · simp only [↓reduceIte]
        exact trivial⟩
    have hEqVal : ∀ pv n acc,
        writtenInsertVal spLo spHi (if pv.isWalk then .unknown else pv) n acc =
          writtenInsertVal spLo spHi pv n acc := fun pv n acc => by
      cases pv
      all_goals try rfl
      all_goals simp [SpillVal.isWalk, SpillVal.isWalkStep, writtenInsertVal, spillAddr]
    have hWriteEq : writtenAfterStmt spLo spHi frameLo sa env w (.syscall dst? sym args) =
        writtenAfterStmt spLo spHi frameLo sa env.scrubWalk w (.syscall dst? sym args) := by
      dsimp only [writtenAfterStmt, syscallWriteSpans]
      have hArg : ∀ i : Nat,
          ((args[i]?.map env.scrubWalk.get).getD .unknown) =
            if ((args[i]?.map env.get).getD .unknown).isWalk then .unknown
            else (args[i]?.map env.get).getD .unknown := fun i => by
        cases hA : args[i]?
        · rfl
        · simp [SpillEnv.scrubWalk_get]
      by_cases hMem : (sym == "sol_memset_" || sym == "sol_memcpy_") = true
      · simp only [hMem, ↓reduceIte, hArg 2]
        cases (args[2]?.map env.get).getD .unknown with
        | const v =>
          have hNW : (SpillVal.const v).isWalk = false := rfl
          simp only [hNW, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, hArg 0, hEqVal]
        | _ => simp [SpillVal.isWalk, SpillVal.isWalkStep]
      · simp only [hMem, Bool.false_eq_true, ↓reduceIte]
        by_cases hCmp : (sym == "sol_memcmp_") = true
        · simp only [hCmp, ↓reduceIte, List.foldl_cons, List.foldl_nil, hArg 3, hEqVal]
        · simp only [hCmp, Bool.false_eq_true, ↓reduceIte]
          by_cases hHash : (sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3") = true
          · simp only [hHash, ↓reduceIte, List.foldl_cons, List.foldl_nil, hArg 2, hEqVal]
          · simp only [hHash, Bool.false_eq_true, ↓reduceIte]
            by_cases hClk : (sym == "sol_get_clock_sysvar") = true
            · simp only [hClk, ↓reduceIte, List.foldl_cons, List.foldl_nil, hArg 0, hEqVal]
            · simp only [hClk, Bool.false_eq_true, ↓reduceIte]
              by_cases hRent : (sym == "sol_get_rent_sysvar") = true
              · simp only [hRent, ↓reduceIte, List.foldl_cons, List.foldl_nil, hArg 0, hEqVal]
              · simp only [hRent, Bool.false_eq_true, ↓reduceIte]
    rw [hWriteEq]
    exact writtenAfterSyscall_sound D sp spLo spHi frameLo sa env.scrubWalk w dst? sym args ir rv mem' md env'
      hLo hHi hScrub hW hSys
/-- Call soundness: entering a callee frame preserves `SpillEnvModels` under `checkSpillCallSummary`. -/
theorem spillCall_sound (callerSp calleeSpInt frameLo : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary) (callerSt : IRState)
    (calleeSp : UInt64) (callerWritten : List (Int × Int) := [])
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt) (hCalleeSp : (calleeSp.toNat : Int) = calleeSpInt)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary callerWritten = true) :
    SpillEnvModels calleeSpInt frameLo summary.calleeEntry
      (enterCallState callerSt summary.calleeParams args calleeSp) := by
  simp only [checkSpillCallSummary, Bool.and_eq_true] at hCheck
  have hReb : ∀ r, (rebaseSpillVal (callerSp - calleeSpInt) (callerEnv.get r)).Models calleeSpInt frameLo
      (callerSt.vregs r) := fun r => by
    have hM := hCaller.2 r
    generalize callerEnv.get r = v at hM ⊢
    cases v
    all_goals simp only [rebaseSpillVal, SpillVal.Models, spillAddr] at hM ⊢
    all_goals try exact hM
    omega
  exact spillEnv_le_sound calleeSpInt frameLo _ summary.calleeEntry _ hCheck.1.1.2
    (bindParallel_models calleeSpInt frameLo _ callerSt.vregs hReb
      summary.calleeParams.toList args.toList ⟨[]⟩ _ ⟨hCalleeSp, fun _ => trivial⟩)
/-- Return soundness: binding a modeled callee return value into the caller preserves `SpillEnvModels`. -/
theorem spillReturn_sound (callerSp calleeSpInt calleeFrameLo frameLo : Int)
    (callerEnv postEnv : SpillEnv) (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary)
    (callerSt : IRState) (retVal : UInt64) (retMem : UInt64 → UInt8)
    (callerWritten : List (Int × Int) := []) (hFrame : frameLo ≤ calleeFrameLo := by omega)
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt)
    (hRet : summary.calleeRetVal.Models calleeSpInt calleeFrameLo retVal)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary callerWritten = true) :
    SpillEnvModels callerSp frameLo postEnv (returnToCallerState callerSt dst? retVal retMem) := by
  simp only [checkSpillCallSummary, Bool.and_eq_true] at hCheck
  apply spillEnv_le_sound callerSp frameLo _ postEnv _ hCheck.2
  have hSan : (rebaseReturnVal (calleeSpInt - callerSp) summary.calleeRetVal).Models callerSp frameLo retVal := by
    generalize summary.calleeRetVal = v at hRet ⊢
    cases v
    all_goals simp only [SpillVal.Models, spillAddr] at hRet
    case stackPtr bl bh l h =>
      simp only [rebaseReturnVal]
      split
      · simp only [SpillVal.Models, spillAddr]
        omega
      · simp only [SpillVal.Models, spillAddr]
    all_goals simp only [rebaseReturnVal, SpillVal.Models, spillAddr]
    all_goals try exact hRet
  cases dst? with
  | none => exact hCaller
  | some d => exact spillEnvModels_set callerSp frameLo callerEnv (callerSt.setMem retMem) d _ retVal hCaller hSan
private theorem rebaseSpillVal_isWalk (delta : Int) (v : SpillVal) : (rebaseSpillVal delta v).isWalk = false := by
  cases v
  all_goals dsimp only [rebaseSpillVal]
  all_goals try rfl
  all_goals simp [SpillVal.isWalk, SpillVal.isWalkStep]
private theorem rebaseReturnVal_isWalk (delta : Int) (v : SpillVal) : (rebaseReturnVal delta v).isWalk = false := by
  cases v
  all_goals dsimp only [rebaseReturnVal]
  all_goals try split
  all_goals try rfl
  all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep]
private theorem callEntryEnv_hasWalk (callerEnv : SpillEnv) (calleeParams args : Array VReg) (delta : Int) :
    (callEntryEnv callerEnv calleeParams args delta false).hasWalk = false := by
  have go : ∀ (xs : List (VReg × SpillVal)) (acc : SpillEnv), acc.hasWalk = false →
      (∀ kv ∈ xs, kv.2.isWalk = false) →
      (xs.foldl (fun a kv => a.set kv.1 kv.2) acc).hasWalk = false := by
    intro xs
    induction xs with
    | nil =>
      intro acc hAcc _
      exact hAcc
    | cons kv rest ih =>
      intro acc hAcc hAll
      exact ih _ (SpillEnv.hasWalk_set_false hAcc (hAll kv (List.mem_cons_self ..)))
        fun p hp => hAll p (List.mem_cons_of_mem _ hp)
  apply go _ ⟨[]⟩ rfl
  intro kv hMem
  obtain ⟨r, _, hEq⟩ := List.mem_map.mp (List.of_mem_zip hMem).2
  rw [← hEq]
  exact rebaseSpillVal_isWalk delta _
private theorem modelsWalk_sp_indep {ws : SpillWalkSpec} {k : Nat} {sp1 sp2 f1 f2 : Int}
    {v : SpillVal} {w : UInt64} (hW : v.isWalk = true)
    (hMod : v.ModelsWalk ws k sp1 f1 w) : v.ModelsWalk ws k sp2 f2 w := by
  cases v
  case accWalk next kind =>
    cases next
    · cases kind
      all_goals exact hMod
    · exact hMod
  case accWalkOff kind _ =>
    cases kind
    all_goals exact hMod
  case acc0 v0 =>
    cases v0
    all_goals exact hMod
  all_goals simp_all [SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.ModelsWalk]
theorem spillCall_sound_walk (callerSp calleeSpInt frameLo : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary) (callerSt : IRState)
    (calleeSp : UInt64) (callerWritten : List (Int × Int) := [])
    (walk? : Option SpillWalkSpec := none) (useWalk : Bool := false) (accClean : Bool := true)
    (k? : Option Nat := none)
    (hWalk : walk?.isSome = useWalk)
    (hEntryClean : useWalk = true → summary.entryClean = true → accClean = true)
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt walk? accClean k?)
    (hCalleeSp : (calleeSp.toNat : Int) = calleeSpInt)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary
      callerWritten useWalk = true) :
    SpillEnvModels calleeSpInt frameLo summary.calleeEntry
      (enterCallState callerSt summary.calleeParams args calleeSp) walk?
      (if useWalk then summary.entryClean else true)
      (if useWalk && summary.fixesWalkIdx then k? else none) := by
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    simpa [checkSpillCallSummary] using
      spillCall_sound callerSp calleeSpInt frameLo callerEnv postEnv dst? args summary callerSt
        calleeSp callerWritten hCaller hCalleeSp hCheck
  | some ws =>
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    simp only [checkSpillCallSummary, Bool.and_eq_true, Bool.true_and] at hCheck
    obtain ⟨hSp, hMem, _, k, hKEq, hk, hRegs⟩ := hCaller
    let fnArg := fun r =>
      let v := callerEnv.get r
      if summary.entryClean && v.isWalk then v else rebaseSpillVal (callerSp - calleeSpInt) v
    have hArgMod : ∀ r, (fnArg r).ModelsWalk ws k calleeSpInt frameLo (callerSt.vregs r) := fun r => by
      dsimp only [fnArg]
      split
      · rename_i hCW
        exact modelsWalk_sp_indep (Bool.and_eq_true _ _ |>.mp hCW).2 (hRegs r)
      · have hReb : (rebaseSpillVal (callerSp - calleeSpInt) (callerEnv.get r)).Models calleeSpInt frameLo
            (callerSt.vregs r) := by
          have hM := hRegs r
          generalize callerEnv.get r = v at hM ⊢
          cases v
          all_goals dsimp only [rebaseSpillVal]
          all_goals try exact trivial
          all_goals simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hM ⊢
          all_goals try exact False.elim hM
          all_goals try exact hM
          omega
        exact modelsWalk_of_models (rebaseSpillVal_isWalk _ _) hReb
    have hSpC : ((enterCallState callerSt summary.calleeParams args calleeSp).stackPtr.toNat : Int) =
        calleeSpInt := by
      simpa [enterCallState, bindParallelVals_stackPtr] using hCalleeSp
    have hMemC : summary.entryClean = true → ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        (enterCallState callerSt summary.calleeParams args calleeSp).mem a = ws.initMem a := by
      intro hEC a ha
      rw [enterCallState, bindParallelVals_mem]
      exact hMem (hEntryClean rfl hEC) a ha
    have hNWC : (callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSpInt)
        summary.entryClean).hasWalk = true → summary.entryClean = true := fun hHW => by
      cases hEC : summary.entryClean
      · have hEC0 : summary.entryClean = false := hEC
        rw [hEC0] at hHW
        exact absurd (callEntryEnv_hasWalk callerEnv summary.calleeParams args
          (callerSp - calleeSpInt) ▸ hHW) (by decide)
      · rfl
    exact spillEnv_le_sound_walk calleeSpInt frameLo _ summary.calleeEntry _ (some ws)
      summary.entryClean (if summary.fixesWalkIdx then k? else none) hCheck.1.1.2
      ⟨hSpC, hMemC, hNWC, k, by
        cases summary.fixesWalkIdx
        · exact trivial
        · exact hKEq, hk,
        bindParallelVals_modelsWalk ws k calleeSpInt frameLo fnArg callerSt.vregs hArgMod
          summary.calleeParams.toList args.toList ⟨[]⟩ _ (fun _ => trivial)⟩
theorem spillReturn_sound_walk (callerSp calleeSpInt calleeFrameLo frameLo : Int)
    (callerEnv postEnv : SpillEnv) (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary)
    (callerSt : IRState) (retVal : UInt64) (retMem : UInt64 → UInt8)
    (callerWritten : List (Int × Int) := []) (walk? : Option SpillWalkSpec := none)
    (useWalk : Bool := false) (accClean : Bool := true) (k? : Option Nat := none)
    (hWalk : walk?.isSome = useWalk)
    (hEntryClean : useWalk = true → summary.entryClean = true → accClean = true)
    (hFrame : frameLo ≤ calleeFrameLo := by omega)
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt walk? accClean k?)
    (hRet : match walk? with
      | none => summary.calleeRetVal.Models calleeSpInt calleeFrameLo retVal
      | some ws =>
        (summary.preservesAccClean = true →
          ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → retMem a = ws.initMem a) ∧
        ∃ kr ≤ ws.accs.length,
          (summary.fixesWalkIdx = true → k? = some kr) ∧
          summary.calleeRetVal.ModelsWalk ws kr calleeSpInt calleeFrameLo retVal)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary
      callerWritten useWalk = true) :
    let keepWalk := useWalk && summary.preservesAccClean
    SpillEnvModels callerSp frameLo (if useWalk && !keepWalk then postEnv.scrubWalk else postEnv)
      (returnToCallerState callerSt dst? retVal retMem) walk?
      (if useWalk && !keepWalk then false else accClean) k? := by
  cases walk? with
  | none =>
    have hUW : useWalk = false := hWalk.symm
    subst hUW
    exact spillReturn_sound callerSp calleeSpInt calleeFrameLo frameLo callerEnv postEnv dst? args
      summary callerSt retVal retMem callerWritten hFrame hCaller hRet hCheck
  | some ws =>
    have hUW : useWalk = true := hWalk.symm
    subst hUW
    simp only [checkSpillCallSummary, Bool.and_eq_true, Bool.true_and] at hCheck
    obtain ⟨hSp, _, _, k, hKEq, hk, hRegs⟩ := hCaller
    obtain ⟨hRetMem, kr, hkr, hKrEq, hRetW⟩ := hRet
    let rvAbs := callRetVal summary.preservesAccClean (calleeSpInt - callerSp) summary.calleeRetVal
    have hRvMod : rvAbs.ModelsWalk ws k callerSp frameLo retVal := by
      dsimp only [rvAbs, callRetVal]
      by_cases hPW : (summary.preservesAccClean && summary.calleeRetVal.isWalk) = true
      · simp only [hPW, ↓reduceIte]
        obtain ⟨hPres, hIsW⟩ := Bool.and_eq_true _ _ |>.mp hPW
        cases hFree : summary.calleeRetVal.isWalkIdxFree with
        | true =>
          exact modelsWalk_sp_indep hIsW (modelsWalk_k_indep hFree hRetW)
        | false =>
          have hFix : summary.fixesWalkIdx = true := by
            simp [SpillCallSummary.fixesWalkIdx, hPres, hFree]
          have hKSome := hKrEq hFix
          rw [hKSome] at hKEq
          rw [hKEq]
          exact modelsWalk_sp_indep hIsW hRetW
      · simp only [hPW, Bool.false_eq_true, ↓reduceIte]
        have hSan : (rebaseReturnVal (calleeSpInt - callerSp) summary.calleeRetVal).Models
            callerSp frameLo retVal := by
          generalize summary.calleeRetVal = v at hRetW ⊢
          cases v
          all_goals simp only [SpillVal.ModelsWalk, SpillVal.Models, spillAddr] at hRetW
          case stackPtr bl bh l h =>
            simp only [rebaseReturnVal]
            split
            · simp only [SpillVal.Models, spillAddr]
              omega
            · simp only [SpillVal.Models, spillAddr]
          all_goals simp only [rebaseReturnVal, SpillVal.isWalk, SpillVal.isWalkStep, SpillVal.Models, spillAddr]
          all_goals try exact trivial
          all_goals try exact hRetW
        exact modelsWalk_of_models (rebaseReturnVal_isWalk _ _) hSan
    let afterRet := match dst? with | some d => callerEnv.set d rvAbs | none => callerEnv
    have hAfterRegs : ∀ r, (afterRet.get r).ModelsWalk ws k callerSp frameLo
        ((returnToCallerState callerSt dst? retVal retMem).vregs r) := fun r => by
      cases dst? with
      | none => exact hRegs r
      | some d =>
        by_cases hrd : r = d
        · subst hrd
          simpa [afterRet, returnToCallerState, SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hRvMod
        · simp only [afterRet, returnToCallerState, SpillEnv.set, SpillEnv.get, SpillEnv.getList,
            beq_false_of_ne (Ne.symm hrd), Bool.false_eq_true, ↓reduceIte, IRState.setVReg_ne _ d r retVal hrd]
          exact hRegs r
    have hPostRegs : ∀ r, (postEnv.get r).ModelsWalk ws k callerSp frameLo
        ((returnToCallerState callerSt dst? retVal retMem).vregs r) := fun r => by
      by_cases hMem : ∃ v, (r, v) ∈ postEnv.entries
      · rcases hMem with ⟨v, hv⟩
        exact spillVal_le_sound_walk ws k callerSp frameLo _ (postEnv.get r) _
          (List.all_eq_true.mp hCheck.2 (r, v) hv) (hAfterRegs r)
      · simp [SpillEnv.get, getList_none r postEnv.entries (fun v hv => hMem ⟨v, hv⟩),
          SpillVal.ModelsWalk, SpillVal.Models, spillAddr]
    have hSpR : ((returnToCallerState callerSt dst? retVal retMem).stackPtr.toNat : Int) = callerSp := by
      cases dst?
      all_goals simpa [returnToCallerState] using hSp
    cases hPres : summary.preservesAccClean
    · simp only [Bool.and_false, Bool.not_false, Bool.and_true, ↓reduceIte]
      refine ⟨hSpR, fun hF => Bool.noConfusion hF,
        fun hHW => absurd (postEnv.scrubWalk_hasWalk ▸ hHW) (by decide), k, hKEq, hk, fun r => ?_⟩
      rw [SpillEnv.scrubWalk_get]
      split
      · exact trivial
      · exact hPostRegs r
    · simp only [Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hEC : summary.entryClean = true := by
        have hB := hCheck.1.1.1.2
        simpa [hPres] using hB
      have hAccT : accClean = true := hEntryClean rfl hEC
      refine ⟨hSpR, fun _ a ha => by
        cases dst?
        all_goals simpa [returnToCallerState] using hRetMem hPres a ha,
        fun _ => hAccT, k, hKEq, hk, hPostRegs⟩
/-! ## 6. Concrete Multi-Block IR Witness and Negative Tests -/
private def wE0 : SpillEnv := ⟨[(0, .inputPtr 0 0)]⟩
private def wJ : SpillEnv := ⟨[(4, .inputPtr 0 16), (1, .const 16)]⟩
private def wP : SpillEnv := ⟨[(5, .range 0 100), (4, .inputPtr 0 16), (1, .const 16)]⟩
private def wSum : SpillCallSummary := ⟨#[10], ⟨[(10, .inputPtr 0 16)]⟩, .range 0 100, [], [], false, false⟩
/-- Multi-block witness: pointer arithmetic + 2-way branch join + spill-disjoint store + call/return,
    with non-tautological `frameLo = STACK_MEM_HI = 0x300000000`. -/
theorem witness_multiblock_sound (st0 st1 st2 st3 : IRState) (takeLeft : Bool)
    (retVal : UInt64) (retMem : UInt64 → UInt8) (h0 : SpillEnvModels 0x200001000 0x300000000 wE0 st0)
    (hS1 : evalIRStmt (.constImm 1 16) st0 = some st1) (hS2 : evalIRStmt (.binOp .add64 2 0 1) st1 = some st2)
    (hStore : evalIRStmt (.store .b8 4 0 1) (bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2) = some st3)
    (hRet : wSum.calleeRetVal.Models 0x200002000 0x300000000 retVal) :
    let stJ := bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2
    SpillEnvModels 0x200001000 0x300000000 wP (returnToCallerState st3 (some 5) retVal retMem) ∧
    spillRegionDisjointFromSpills 0x200001000 0x300000000 (stJ.vregs 4 + signExt16 0) 8 := by
  have hE1 : SpillEnvModels 0x200001000 0x300000000 ⟨[(1, .const 16), (0, .inputPtr 0 0)]⟩ st1 :=
    spillTransfer_sound _ _ 64 wE0 _ _ _ _ h0 hS1 (by decide)
  have h2 : SpillEnvModels 0x200001000 0x300000000 ⟨[(2, .inputPtr 16 16), (1, .const 16), (0, .inputPtr 0 0)]⟩ st2 :=
    spillTransfer_sound _ _ 64 _ _ _ _ _ hE1 hS2 (by decide)
  have hJ : SpillEnvModels 0x200001000 0x300000000 wJ (bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2) := by
    cases takeLeft
    · exact spillBlockEntry_sound _ _ _ _ #[4] #[0] st2 h2 (by decide)
    · exact spillBlockEntry_sound _ _ _ _ #[4] #[2] st2 h2 (by decide)
  exact ⟨spillReturn_sound 0x200001000 0x200002000 0x300000000 0x300000000 wJ wP (some 5) #[4] wSum st3
      retVal retMem [] (Int.le_refl _) (spillTransfer_sound _ _ 64 wJ wJ _ _ _ hJ hStore (by decide)) hRet (by decide),
    spillStore_disjoint_spills _ _ 64 wJ wJ .b8 4 1 0 _ (by omega) hJ (by decide)⟩
/-- Negative tests: unsound join narrowing, unsafe store, invalid transfer, syscall invalidation/writes,
    and unsound call return. -/
theorem negative_unsound_rejected :
    checkSpillEdge ⟨[(0, .inputPtr 0 16)]⟩ ⟨[(4, .inputPtr 8 16)]⟩ #[4] #[0] = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[(0, .unknown)]⟩ ⟨[(0, .unknown)]⟩ (.store .b8 0 0 0) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[]⟩ ⟨[(1, .range 0 3)]⟩ (.constImm 1 5) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[(0, .inputPtr 0 0)]⟩ ⟨[(0, .inputPtr 0 0)]⟩
      (.syscall (some 0) "sol_log_64_" #[]) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[(0, .unknown), (2, .const 8)]⟩ ⟨[]⟩
      (.syscall none "sol_memcpy_" #[0, 1, 2]) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[]⟩ ⟨[]⟩
      (.syscall none "sol_invoke_signed_c" #[]) = false ∧
    checkSpillCallSummary 0x200001000 0x200002000 ⟨[]⟩ ⟨[(5, .range 0 10)]⟩ (some 5) #[]
      ⟨#[], ⟨[]⟩, .unknown, [], [], false, false⟩ = false := by decide
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillTransfer.")
end LeanSVM.Compiler.SpillTransfer
