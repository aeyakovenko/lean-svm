import LeanSVM.Verify.LoopAutoCore
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.LoopAuto

open LeanSVM

/-- Forward step discharger: runs the step with `svm_fwd_run` (`ConstructiveAuto`). -/
macro "svm_loop_fwd_step" : tactic =>
  `(tactic| first
    | (intros; refine ⟨(), ?_⟩; svm_fwd_run; done)
    | (intros; refine ⟨_, ?_⟩; svm_fwd_run; done)
    | (intros; exact ⟨_, rfl, by first | assumption | trivial⟩))


/-- `svm_loop_fwd hLt hGe Inv`: goal `∃ r s', go i a s = .ok r s' ∧ Post r s'`; leaves steps. -/
macro "svm_loop_fwd " lt:term:max ge:term:max inv:term:max : tactic =>
  `(tactic| first
    | (refine u64_loop_fwd_res $lt $ge (Inv := $inv) ?_ ?_ (a := ?acc) (by svm_loop_idx) ?_
       all_goals try exact ()
       all_goals try svm_loop_fwd_step
       all_goals try assumption)
    | (refine u64_loop_fwd $lt $ge (Inv := $inv) ?_ ?_ (a := ?acc) (by svm_loop_idx) ?_
       all_goals try exact ()
       all_goals try svm_loop_fwd_step
       all_goals try assumption))

/-! ### 8. Benchmarks (self-tests): validation, find/sum, stride copy, forward fill -/

namespace Bench

open LeanSVM.Verify

/-! #### Validation loop (`svm_loop_check`) -/

def checkNZ (p : Ptr) (n i : UInt64) : SolanaM Unit :=
  if h : i < n then do
    let v ← loadU64 p (i * 8)
    SolanaM.require (v != 0) 7
    checkNZ p n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem checkNZ_lt (p : Ptr) (n : UInt64) : ∀ i (_ : Unit), i < n →
    checkNZ p n i = (do let v ← loadU64 p (i * 8); SolanaM.require (v != 0) 7) >>=
      fun _ => checkNZ p n (i + 1) := by svm_loop_eqs checkNZ

theorem checkNZ_ge (p : Ptr) (n : UInt64) : ∀ i (_ : Unit), ¬ i < n → checkNZ p n i = pure () := by
  svm_loop_eqs checkNZ

theorem checkNZ_spec (p : Ptr) (n : UInt64) (s s' : SvmState) (h : checkNZ p n 0 s = .ok () s') :
    s' = s ∧ ∀ j, j < n → s.readU64 (p + j * 8) ≠ 0 := by
  svm_loop_check (checkNZ_lt p n) (checkNZ_ge p n) (fun j s => s.readU64 (p + j * 8) ≠ 0)

def sumSlots (p : Ptr) (n i acc : UInt64) : SolanaM UInt64 :=
  if _ : i < n then do
    let v ← loadU64 p (i * 8)
    sumSlots p n (i + 1) (acc + v)
  else pure acc
termination_by n.toNat - i.toNat
decreasing_by
  have h := ‹i < n›
  rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem sumSlots_lt (p : Ptr) (n : UInt64) : ∀ i (a : UInt64), i < n →
    sumSlots p n i a = (do let v ← loadU64 p (i * 8); pure (a + v)) >>=
      fun a' => sumSlots p n (i + 1) a' := by svm_loop_eqs sumSlots

theorem sumSlots_ge (p : Ptr) (n : UInt64) : ∀ i (a : UInt64), ¬ i < n →
    sumSlots p n i a = pure a := by svm_loop_eqs sumSlots

theorem sumSlots_spec (p : Ptr) (n : UInt64) (s s' : SvmState) (r : UInt64)
    (h : sumSlots p n 0 0 s = .ok r s') :
    s' = s ∧ r = u64Fold (fun j a => a + s.readU64 (p + j * 8)) 0 n 0 := by
  have := u64_loop_fold (sumSlots_lt p n) (sumSlots_ge p n) s (fun j a => a + s.readU64 (p + j * 8))
    (fun a => a) (fun _ _ => True)
    (by svm_loop_step) (by svm_loop_step) (UInt64.zero_le) h
  exact ⟨this.1, this.2.1⟩

/-! #### Early-exit find (`u64_loop_ind`) -/

def findSlot (p : Ptr) (key n i : UInt64) : SolanaM UInt64 :=
  if h : i < n then do
    let v ← loadU64 p (i * 8)
    if v == key then pure i else findSlot p key n (i + 1)
  else SolanaM.fail 9
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem findSlot_spec (p : Ptr) (key n : UInt64) (s s' : SvmState) (r : UInt64)
    (h : findSlot p key n 0 s = .ok r s') :
    s' = s ∧ r < n ∧ s.readU64 (p + r * 8) = key ∧ ∀ j, j < r → s.readU64 (p + j * 8) ≠ key := by
  refine u64_loop_ind (n := n) (go := fun i (_ : Unit) => findSlot p key n i)
    (Inv := fun i _ st => st = s ∧ ∀ j, j < i → s.readU64 (p + j * 8) ≠ key)
    (Post := fun r st => st = s ∧ r < n ∧ s.readU64 (p + r * 8) = key ∧
      ∀ j, j < r → s.readU64 (p + j * 8) ≠ key) ?_ ?_ (i := 0) (a := ()) ⟨rfl, fun j hj => ?_⟩ h
  · intro i a st r st' hn _ hg
    have hn' : ¬ i < n := fun x => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp x)
      (UInt64.le_iff_toNat_le.mp hn))
    rw [findSlot] at hg
    simp [hn'] at hg
  · intro i a st r st' hlt ⟨hst, hj⟩ hg
    subst hst
    rw [findSlot] at hg
    simp only [hlt, ↓reduceDIte] at hg
    simp only [bind_ok_iff, loadU64_ok_iff] at hg
    obtain ⟨v, s1, ⟨rfl, rfl⟩, hg⟩ := hg
    by_cases hv : (s1.readU64 (p + i * 8) == key) = true
    · simp only [hv, ↓reduceIte] at hg
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hg
      refine Or.inl ⟨rfl, hlt, by simpa using hv, hj⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hg
      refine Or.inr ⟨(), s1, ⟨rfl, fun j hj' => ?_⟩, hg⟩
      rcases Nat.lt_or_ge j.toNat i.toNat with h1 | h1
      · exact hj j (UInt64.lt_iff_toNat_lt.mpr h1)
      · have : j = i := UInt64.toNat_inj.mp (by
          have := idx_succ_toNat hlt; have := UInt64.lt_iff_toNat_lt.mp hj'; omega)
        subst this; simpa using hv
  · exact absurd hj (fun x => Nat.not_lt_zero _ (UInt64.lt_iff_toNat_lt.mp x))

/-! #### Mutating stride copy (`u64_loop_mut_stride`) -/

def copyWords (src dst n i : UInt64) : SolanaM Unit :=
  if h : i < n then do
    let v ← loadU64 src (i * 8)
    storeU64 dst (i * 8) v
    copyWords src dst n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem copyWords_lt (src dst n : UInt64) : ∀ i (_ : Unit), i < n →
    copyWords src dst n i = (do let v ← loadU64 src (i * 8); storeU64 dst (i * 8) v) >>=
      fun _ => copyWords src dst n (i + 1) := by svm_loop_eqs copyWords

theorem copyWords_ge (src dst n : UInt64) : ∀ i (_ : Unit), ¬ i < n → copyWords src dst n i = pure () := by
  svm_loop_eqs copyWords

theorem copyWords_spec (src dst n : UInt64) (s s' : SvmState)
    (hd : dst.toNat + n.toNat * 8 ≤ 2 ^ 64) (hs : src.toNat + n.toNat * 8 ≤ 2 ^ 64)
    (hdisj : dst.toNat + n.toNat * 8 ≤ src.toNat ∨ src.toNat + n.toNat * 8 ≤ dst.toNat)
    (h : copyWords src dst n 0 s = .ok () s') :
    memEqOutside s'.mem s.mem (inSpanNat dst (n.toNat * 8)) ∧
      ∀ j, j < n → s'.readU64 (dst + j * 8) = s.readU64 (src + j * 8) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hd' : dst.toNat + n.toNat * (8 : UInt64).toNat ≤ 2 ^ 64 := by rw [h8]; exact hd
  have hs' : src.toNat + n.toNat * (8 : UInt64).toNat ≤ 2 ^ 64 := by rw [h8]; exact hs
  -- source words are untouched by any dst-array footprint
  have srcSafe : ∀ {s1 s2 : SvmState} {j : UInt64}, j < n →
      memEqOutside s2.mem s1.mem (inSpanNat dst (n.toNat * 8)) →
      s2.readU64 (src + j * 8) = s1.readU64 (src + j * 8) := by
    intro s1 s2 j hj hm
    have ha := u64_stride_addr hs' hj
    rw [h8] at ha
    have hjn := UInt64.lt_iff_toNat_lt.mp hj
    have : j.toNat * 8 + 8 ≤ n.toNat * 8 := by omega
    refine readU64_eq_of_outside (by omega) hm (fun x hx ⟨x1, x2⟩ => ?_)
    obtain ⟨y1, y2⟩ := hx
    rw [ha] at y1 y2
    omega
  have hStable : ∀ j k (st st' : SvmState), j < k → k < n →
      st.readU64 (dst + j * 8) = st.readU64 (src + j * 8) →
      memEqOutside st'.mem st.mem (inSpanNat (dst + k * 8) (8 : UInt64).toNat) →
      st'.readU64 (dst + j * 8) = st'.readU64 (src + j * 8) := by
    intro j k st st' hjk hk hE hm
    have hj := UInt64.lt_trans hjk hk
    have haj := u64_stride_addr hd' hj
    rw [h8] at haj
    have hjn := UInt64.lt_iff_toNat_lt.mp hj
    have e1 : st'.readU64 (dst + j * 8) = st.readU64 (dst + j * 8) :=
      readU64_eq_of_outside (by omega) hm (fun x hx hxk => u64_stride_disjoint hd' hk hjk hxk hx)
    have e2 : st'.readU64 (src + j * 8) = st.readU64 (src + j * 8) := by
      have has := u64_stride_addr hs' hj
      rw [h8] at has
      refine readU64_eq_of_outside (by omega) hm (fun x hx hxk => ?_)
      have := u64_stride_span hd' hk hxk
      obtain ⟨y1, y2⟩ := hx
      obtain ⟨z1, z2⟩ := this
      simp only [h8] at z1 z2
      rw [has] at y1 y2
      have : j.toNat * 8 + 8 ≤ n.toNat * 8 := by omega
      omega
    rw [e1, e2]; exact hE
  have hBody : ∀ (i : UInt64) (a : Unit) (st : SvmState) (a' : Unit) (st' : SvmState), i < n →
      ((do let v ← loadU64 src (i * 8); storeU64 dst (i * 8) v : SolanaM Unit)) st = .ok a' st' →
      memEqOutside st'.mem st.mem (inSpanNat (dst + i * 8) (8 : UInt64).toNat) ∧
        st'.readU64 (dst + i * 8) = st'.readU64 (src + i * 8) := by
    intro i _ st _ st' hi hb
    simp only [bind_ok_iff, loadU64_ok_iff, storeU64_ok_iff] at hb
    obtain ⟨v, s1, ⟨hv, hs1⟩, hst'⟩ := hb
    subst hs1; subst hv; subst hst'
    have ha := u64_stride_addr hd' hi
    rw [h8] at ha
    have hin := UInt64.lt_iff_toNat_lt.mp hi
    have hfit : (dst + i * 8).toNat + 8 ≤ 2 ^ 64 := by omega
    have hm : memEqOutside (s1.writeU64 (dst + i * 8) (s1.readU64 (src + i * 8))).mem s1.mem
        (inSpanNat (dst + i * 8) (8 : UInt64).toNat) :=
      fun x hx => mem_writeU64_outside_span s1 _ x _ hfit hx
    refine ⟨hm, ?_⟩
    rw [readU64_writeU64_same']
    have has := u64_stride_addr hs' hi
    rw [h8] at has
    refine (readU64_eq_of_outside (by omega) hm (fun x hx ⟨z1, z2⟩ => ?_)).symm
    obtain ⟨y1, y2⟩ := hx
    simp only [h8] at z1 z2
    rw [has] at y1 y2
    rw [ha] at z1 z2
    omega
  have key := u64_loop_mut_stride (copyWords_lt src dst n) (copyWords_ge src dst n) dst 8 hd'
    (fun j st => st.readU64 (dst + j * 8) = st.readU64 (src + j * 8)) hStable
    (fun i a s a' s' hi hb => hBody i a s a' s' hi hb)
    (fun a s r s' hf => ((pure_ok_iff _ _ _ _).mp hf).2) (a := ()) UInt64.zero_le h
  exact ⟨key.1, fun j hj => by
    have := key.2 j UInt64.zero_le hj
    rw [this]; exact srcSafe hj key.1⟩

/-! #### Constructive fill (`svm_loop_fwd`) -/

def fillWords (dst v n i : UInt64) : SolanaM Unit :=
  if h : i < n then do
    storeU64 dst (i * 8) v
    fillWords dst v n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem fillWords_lt (dst v n : UInt64) : ∀ i (_ : Unit), i < n →
    fillWords dst v n i = storeU64 dst (i * 8) v >>= fun _ => fillWords dst v n (i + 1) := by
  svm_loop_eqs fillWords

theorem fillWords_ge (dst v n : UInt64) : ∀ i (_ : Unit), ¬ i < n → fillWords dst v n i = pure () := by
  svm_loop_eqs fillWords

theorem fillWords_run (dst v n : UInt64) (s : SvmState) (hd : dst.toNat + n.toNat * 8 ≤ 2 ^ 64) :
    ∃ s', fillWords dst v n 0 s = .ok () s' ∧ ∀ j, j < n → s'.readU64 (dst + j * 8) = v := by
  svm_loop_fwd (fillWords_lt dst v n) (fillWords_ge dst v n)
    (fun i _ st => ∀ j, j < i → st.readU64 (dst + j * 8) = v)
  · intro i _ st hi hI
    refine ⟨(), st.writeU64 (dst + i * 8) v, (storeU64_ok_iff _ _ _ _ _ _).mpr rfl, fun j hj => ?_⟩
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hd' : dst.toNat + n.toNat * (8 : UInt64).toNat ≤ 2 ^ 64 := by rw [h8]; exact hd
    have ha := u64_stride_addr hd' hi
    rw [h8] at ha
    have hin := UInt64.lt_iff_toNat_lt.mp hi
    have hjs := UInt64.lt_iff_toNat_lt.mp hj
    rw [idx_succ_toNat hi] at hjs
    rcases Nat.lt_or_ge j.toNat i.toNat with h1 | h1
    · have hj' : j < n := UInt64.lt_trans (UInt64.lt_iff_toNat_lt.mpr h1) hi
      have hb := u64_stride_addr hd' hj'
      rw [h8] at hb
      have : j.toNat * 8 + 8 ≤ i.toNat * 8 := by omega
      rw [readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega)
        (Or.inr (by simp only [h8]; omega))]
      exact hI j (UInt64.lt_iff_toNat_lt.mpr h1)
    · have : j = i := UInt64.toNat_inj.mp (by omega)
      subst this
      exact readU64_writeU64_same' _ _ _
  · exact fun j hj => absurd (UInt64.lt_iff_toNat_lt.mp hj) (Nat.not_lt_zero _)

/-! #### Writing loop: `svm_loop_frame` / `svm_loop_inv` / `svm_loop_fwd` with automatic steps -/

def tick (p n i : UInt64) : SolanaM Unit :=
  if h : i < n then do
    storeU64 p 8 i
    tick p n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem tick_lt (p n : UInt64) : ∀ i (_ : Unit), i < n →
    tick p n i = storeU64 p 8 i >>= fun _ => tick p n (i + 1) := by svm_loop_eqs tick
theorem tick_ge (p n : UInt64) : ∀ i (_ : Unit), ¬ i < n → tick p n i = pure () := by svm_loop_eqs tick

theorem tick_frame (p n : UInt64) (s s' : SvmState) (hfit : p.toNat + 16 ≤ 2 ^ 64)
    (h : tick p n 0 s = .ok () s') : MemStackOr s s' (inSpan p 16) := by
  svm_loop_frame (tick_lt p n) (tick_ge p n)

theorem tick_inv (p n : UInt64) (s s' : SvmState) (hfit : p.toNat + 16 ≤ 2 ^ 64)
    (h : tick p n 0 s = .ok () s') : MemStackOr s s' (inSpan p 16) := by
  svm_loop_inv (tick_lt p n) (tick_ge p n) (fun _ _ st => MemStackOr s st (inSpan p 16))
    (fun _ st => MemStackOr s st (inSpan p 16))

theorem tick_run (p n : UInt64) (s : SvmState) (hfit : (p + 8).toNat + 8 ≤ 2 ^ 64) :
    ∃ s', tick p n 0 s = .ok () s' ∧ True := by
  svm_loop_fwd (tick_lt p n) (tick_ge p n) (fun _ _ _ => (p + 8).toNat + 8 ≤ 2 ^ 64)


end Bench

end LeanSVM.Verify.LoopAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.LoopAuto."
