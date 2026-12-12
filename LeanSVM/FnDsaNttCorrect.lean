/-
  LeanSVM.FnDsaNttCorrect
  **The FN-DSA-512 NTT verifier equals its interpolation + schoolbook specification, for every
  input** (`verify_eq_verifySpec`). Zero `sorry`; kernel axioms only `propext`,
  `Classical.choice`, `Quot.sound`, enforced by the audit at the end of this file.

  The generic lemmas of `LeanSVM.NttCorrect` apply with FN-DSA's tables (`ψ = 49`), giving
  `NTT(a)ᵢ = a(Rᵢ)`. The new ingredient is the key encoding: `verifySpec` multiplies by
  `keyPoly ĥ`, defined by the interpolation formula `hₖ = n⁻¹ Σᵢ ĥᵢ ωᵢ⁻ᵏ`.
  - `omega_eq`: `fn-dsa`'s points `ωᵢ` are exactly the transform's points `Rᵢ`.
  - `Zn_inj`: the 512 points are distinct (siblings in the factor tree are negatives of
    each other, and squaring maps a node to its parent).
  - `mul_eq_zero`: `ℤ/q` has no zero divisors (inverse table checked by `decide +kernel`).
  - `ortho`: `Σₖ (ωᵢ⁻¹ Rⱼ)ᵏ = 512·[i = j]` (geometric sum of a 512-th root of unity ≠ 1).
  - `keyPoly_eval`: `keyPoly ĥ` evaluates to `ĥⱼ` at `Rⱼ`.
  Then `NTT(a) ⊙ ĥ ≡ NTT(mulSpec a (keyPoly ĥ))`, and the inverse transform gives
  `mulKeyNtt_eq_mulKeySpec`.
-/
import LeanSVM.NttCorrect
import LeanSVM.FnDsa512

namespace LeanSVM.FnDsaNttCorrect

open LeanSVM.NttCorrect
open LeanSVM.Falcon512 (q n modq mulSpec)

/-! ## FN-DSA's transform is the generic one, with `ψ = 49` -/

theorem fnd_nttLevel : FnDsa512.nttLevel = levelG nF nG FnDsa512.zetas := rfl
theorem fnd_inttLevel : FnDsa512.inttLevel = levelG iF iG FnDsa512.izetas := rfl
theorem fnd_levels : FnDsa512.levels = Falcon512.levels := rfl

theorem fnd_tab_dec : (List.range 512).all (fun m =>
    (FnDsa512.zetas[m]! < q) &&
    (m == 0 || FnDsa512.zetas[m]! * FnDsa512.zetas[m]! % q ==
      (if m % 2 = 0 then FnDsa512.zetas[m / 2]! else (q - FnDsa512.zetas[m / 2]!) % q))) = true := by
  decide +kernel

theorem fnd_zt0 : toF FnDsa512.zetas[0]! = 1 := by decide +kernel

theorem fnd_htab : ∀ m, 1 ≤ m → m < 512 →
    toF FnDsa512.zetas[m]! * toF FnDsa512.zetas[m]! = Zn FnDsa512.zetas m := by
  intro m h1 h2
  have h := List.all_eq_true.mp fnd_tab_dec m (List.mem_range.mpr h2)
  have hlt := List.all_eq_true.mp fnd_tab_dec (m / 2) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h hlt
  obtain ⟨_, h | h⟩ := h
  · omega
  rw [← toF_mul, ← toF_mod, h, Zn]
  split
  · rfl
  · exact toF_neg _ hlt.1

theorem fnd_hinv : ∀ m, m < 512 → toF FnDsa512.zetas[m]! * toF FnDsa512.izetas[m]! = 1 := by
  intro m hm
  have h := List.all_eq_true.mp FnDsa512.tables_inverse m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [← toF_mul, ← toF_mod, h.1]; rfl

/-- `fn-dsa`'s evaluation points `ωⱼ` are exactly the transform's points, and `ωⱼ⁻¹` inverts. -/
theorem omega_dec : (List.range 512).all (fun j =>
    FnDsa512.omega j == (if j % 2 = 0 then FnDsa512.zetas[256 + j / 2]!
      else (q - FnDsa512.zetas[256 + j / 2]!) % q) &&
    FnDsa512.omega j * FnDsa512.omegaInv j % q == 1) = true := by
  decide +kernel

theorem omega_eq (j : Nat) (hj : j < 512) :
    toF (FnDsa512.omega j) = Zn FnDsa512.zetas (512 + j) := by
  have h := List.all_eq_true.mp omega_dec j (List.mem_range.mpr hj)
  have hlt := List.all_eq_true.mp fnd_tab_dec (256 + j / 2) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h hlt
  rw [h.1, Zn, show (512 + j) % 2 = j % 2 by omega, show (512 + j) / 2 = 256 + j / 2 by omega]
  split
  · rfl
  · exact toF_neg _ hlt.1

theorem omega_inv (j : Nat) (hj : j < 512) :
    toF (FnDsa512.omega j) * toF (FnDsa512.omegaInv j) = 1 := by
  have h := List.all_eq_true.mp omega_dec j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← toF_mul, ← toF_mod, h.2]; rfl

/-! ## `ℤ/q` has no zero divisors -/

def invq (a : Nat) : Nat := a ^ 12287 % 12289

theorem invq_dec : (List.range 12289).all (fun a => a == 0 || a * invq a % 12289 == 1) = true := by
  decide +kernel

theorem toF_val (x : F) : toF x.val = x := by
  apply Fin.ext; simp [toF, Nat.mod_eq_of_lt x.isLt]

theorem mul_eq_zero (a b : F) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have hv : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
  have hd := List.all_eq_true.mp invq_dec a.val (List.mem_range.mpr a.isLt)
  simp only [Bool.or_eq_true, beq_iff_eq] at hd
  have hinv : a * toF (invq a.val) = 1 := by
    rcases hd with hd | hd
    · exact absurd hd hv
    · have h2 : toF (a.val * invq a.val) = toF 1 := by
        rw [← toF_mod]; exact congrArg toF hd
      rw [toF_mul, toF_val] at h2
      exact h2
  calc b = (a * toF (invq a.val)) * b := by rw [hinv]; grind
    _ = toF (invq a.val) * (a * b) := by grind
    _ = 0 := by rw [h]; grind

/-! ## The 512 evaluation points are distinct -/

theorem Zn_ne_zero (zt : Array Nat)
    (htab : ∀ m, 1 ≤ m → m < 512 → toF zt[m]! * toF zt[m]! = Zn zt m)
    (h0 : toF zt[0]! = 1) (d : Nat) (hd : d ≤ 9) (m : Nat) (h1 : 2 ^ d ≤ m)
    (h2 : m < 2 ^ (d + 1)) : Zn zt m ≠ 0 := by
  intro hz
  have := Zn_pow zt htab h0 d hd m h1 h2
  rw [hz] at this
  have hp : 2 ^ d = (2 ^ d - 1) + 1 := by have := Nat.one_le_two_pow (n := d); omega
  rw [hp] at this
  grind

theorem Zn_sq (zt : Array Nat)
    (htab : ∀ m, 1 ≤ m → m < 512 → toF zt[m]! * toF zt[m]! = Zn zt m)
    (m : Nat) (h1 : 2 ≤ m) (h2 : m < 1024) : Zn zt m * Zn zt m = Zn zt (m / 2) := by
  have := htab (m / 2) (by omega) (by omega)
  rw [← this]; simp only [Zn]; split <;> grind

theorem Zn_inj (zt : Array Nat)
    (htab : ∀ m, 1 ≤ m → m < 512 → toF zt[m]! * toF zt[m]! = Zn zt m)
    (h0 : toF zt[0]! = 1) :
    ∀ d, d ≤ 9 → ∀ a b, 2 ^ d ≤ a → a < 2 ^ (d + 1) → 2 ^ d ≤ b → b < 2 ^ (d + 1) →
      Zn zt a = Zn zt b → a = b := by
  intro d
  induction d with
  | zero => intro _ a b h1 h2 h3 h4 _; simp at h1 h2 h3 h4; omega
  | succ d ih =>
    intro hd a b h1 h2 h3 h4 he
    have hP : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ ..
    have hP2 : 2 ^ (d + 1 + 1) = 2 ^ d * 2 * 2 := by rw [Nat.pow_succ, hP]
    have hd9 : 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases hab : a / 2 = b / 2
    · by_cases hpar : a % 2 = b % 2
      · omega
      exfalso
      have hnz := Zn_ne_zero zt htab h0 (d + 1) hd a h1 h2
      simp only [Zn, hab] at he hnz
      split at he <;> split at he <;> try omega
      · have : toF zt[b / 2]! = 0 := by grind
        apply hnz; rw [this]; split <;> grind
      · have : toF zt[b / 2]! = 0 := by grind
        apply hnz; rw [this]; split <;> grind
    · exfalso
      apply hab
      apply ih (by omega) (a / 2) (b / 2) (by omega) (by omega) (by omega) (by omega)
      rw [← Zn_sq zt htab a (by omega) (by omega), ← Zn_sq zt htab b (by omega) (by omega), he]

/-! ## Orthogonality -/

theorem toF_one : toF 1 = 1 := rfl

theorem sumF_one (m : Nat) : sumF m (fun _ => (1 : F)) = toF m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumF]; rw [ih, toF_add, toF_one]

theorem geom (x : F) (m : Nat) :
    x * sumF m (fun k => x ^ k) + 1 = sumF m (fun k => x ^ k) + x ^ m := by
  induction m with
  | zero => simp only [sumF]; grind
  | succ m ih =>
    simp only [sumF]
    have : x ^ (m + 1) = x ^ m * x := by grind
    rw [this]; grind

theorem mul_pow (a b : F) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => grind
  | succ k ih =>
    have e1 : (a * b) ^ (k + 1) = (a * b) ^ k * (a * b) := by grind
    have e2 : a ^ (k + 1) = a ^ k * a := by grind
    have e3 : b ^ (k + 1) = b ^ k * b := by grind
    rw [e1, e2, e3, ih]; grind

theorem one_pow' (k : Nat) : (1 : F) ^ k = 1 := by
  induction k with
  | zero => grind
  | succ k ih => have : (1 : F) ^ (k + 1) = 1 ^ k * 1 := by grind
                 rw [this, ih]; grind

theorem alg_assoc (a b c : F) : a * (b * c) = (a * b) * c := by grind
theorem alg_one_mul (a : F) : 1 * a = a := by grind
theorem alg_mul_one (a : F) : a * 1 = a := by grind
theorem alg_neg (w : F) (h : -1 * w = 1) : w = -1 := by grind
theorem alg_negneg : (-1 : F) * -1 = 1 := by decide
theorem alg_geom (x S : F) (h : x * S + 1 = S + 1) : (x - 1) * S = 0 := by grind
theorem alg_sub (x : F) (h : x - 1 = 0) : x = 1 := by grind

abbrev W (i : Nat) : F := toF (FnDsa512.omegaInv i)
abbrev R (j : Nat) : F := Zn FnDsa512.zetas (512 + j)

theorem R_pow (j : Nat) (hj : j < 512) : R j ^ 512 = -1 :=
  root_pow FnDsa512.zetas fnd_htab fnd_zt0 j hj

theorem RW (i : Nat) (hi : i < 512) : R i * W i = 1 := by
  rw [R, W, ← omega_eq i hi]; exact omega_inv i hi

theorem ortho (i j : Nat) (hi : i < 512) (hj : j < 512) :
    sumF 512 (fun k => (W i * R j) ^ k) = if i = j then toF 512 else 0 := by
  split
  · subst j
    rw [show W i * R i = 1 by rw [Fin.mul_comm]; exact RW i hi]
    rw [sumF_congr 512 _ (fun _ => 1) (fun k _ => one_pow' k), sumF_one]
  · rename_i hne
    have hWi : W i ^ 512 = -1 := by
      have h1 := congrArg (· ^ 512) (RW i hi)
      simp only [mul_pow, R_pow i hi, one_pow'] at h1
      exact alg_neg _ h1
    have hx : (W i * R j) ^ 512 = 1 := by
      rw [mul_pow, hWi, R_pow j hj]; exact alg_negneg
    have hx1 : W i * R j ≠ 1 := by
      intro h
      apply hne
      have hRR : R i = R j := by
        rw [← alg_mul_one (R i), ← h, alg_assoc, RW i hi, alg_one_mul]
      have := Zn_inj FnDsa512.zetas fnd_htab fnd_zt0 9 (Nat.le_refl _) (512 + i) (512 + j)
        (Nat.le_add_right 512 i) (by rw [show 2 ^ (9 + 1) = 1024 from rfl]; omega)
        (Nat.le_add_right 512 j) (by rw [show 2 ^ (9 + 1) = 1024 from rfl]; omega) hRR
      omega
    have hg := geom (W i * R j) 512
    rw [hx] at hg
    rcases mul_eq_zero _ _ (alg_geom _ _ hg) with h | h
    · exact absurd (alg_sub _ h) hx1
    · exact h

/-! ## The interpolation formula `keyPoly` -/

/-- One step of `keyPoly`'s inner loop. -/
def kStep (hh : Array Nat) (i : Nat) (b : Array Nat × Nat) (k : Nat) : Array Nat × Nat :=
  (b.fst.set! k ((b.fst[k]! + hh[i]! * b.snd) % q), b.snd * FnDsa512.omegaInv i % q)

def kOuter (hh : Array Nat) (acc : Array Nat) (i : Nat) : Array Nat :=
  ((List.range 512).foldl (kStep hh i) (acc, 1)).fst

theorem keyPoly_eq (hh : Array Nat) : FnDsa512.keyPoly hh =
    Id.run (pure (Array.map (fun x => x * FnDsa512.nInv % q)
      (List.foldl (fun b a => (List.foldl (fun b a_1 =>
          (b.fst.set! a_1 ((b.fst[a_1]! + hh[a]! * b.snd) % q), b.snd * FnDsa512.omegaInv a % q))
          (b, 1) (List.range' 0 ([:n] : Std.Legacy.Range).size)).fst)
        (Array.replicate n 0) (List.range' 0 ([:n] : Std.Legacy.Range).size)))) := by
  rw [FnDsa512.keyPoly.eq_1]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure]

theorem keyPoly_eq' (hh : Array Nat) : FnDsa512.keyPoly hh =
    Array.map (fun x => x * FnDsa512.nInv % q)
      (List.foldl (kOuter hh) (Array.replicate n 0) (List.range 512)) := by
  have hs : ([:n] : Std.Legacy.Range).size = 512 := rfl
  have hk : (fun b a => (List.foldl (kStep hh a) (b, 1) (List.range 512)).fst) = kOuter hh := rfl
  rw [keyPoly_eq, hs, ← List.range_eq_range', Id.run_pure, ← hk]
  rfl

theorem kInner (hh : Array Nat) (i : Nat) (acc : Array Nat) (hs : acc.size = 512) :
    ∀ K, K ≤ 512 →
      ((List.range K).foldl (kStep hh i) (acc, 1)).fst.size = 512 ∧
      toF ((List.range K).foldl (kStep hh i) (acc, 1)).snd = W i ^ K ∧
      ∀ k, k < 512 → toF ((List.range K).foldl (kStep hh i) (acc, 1)).fst[k]! =
        if k < K then toF acc[k]! + fv hh i * W i ^ k else toF acc[k]! := by
  intro K
  induction K with
  | zero =>
    intro _
    refine ⟨hs, by simp only [List.range_zero, List.foldl_nil]; rfl, fun k _ => ?_⟩
    simp
  | succ K ih =>
    intro hK
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range K).foldl (kStep hh i) (acc, 1) = r at h1 h2 h3
    refine ⟨by simp [kStep, h1], ?_, fun k hk => ?_⟩
    · simp only [kStep]
      rw [toF_mod, toF_mul, h2]
      have : W i ^ (K + 1) = W i ^ K * W i := by grind
      rw [this]
    · simp only [kStep]
      rw [get_set!]
      by_cases hkK : k = K
      · subst hkK
        rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left (by omega), toF_mod, toF_add, toF_mul,
          h3 k hk, ite_eq_right (by omega), h2]
        rfl
      · rw [ite_eq_right (by omega), h3 k hk]
        by_cases hkl : k < K
        · rw [ite_eq_left hkl, ite_eq_left (by omega)]
        · rw [ite_eq_right hkl, ite_eq_right (by omega)]

theorem kOuter_spec (hh : Array Nat) :
    ∀ I, I ≤ 512 →
      ((List.range I).foldl (kOuter hh) (Array.replicate n 0)).size = 512 ∧
      ∀ k, k < 512 → toF ((List.range I).foldl (kOuter hh) (Array.replicate n 0))[k]! =
        sumF I (fun i => fv hh i * W i ^ k) := by
  intro I
  induction I with
  | zero =>
    intro _
    refine ⟨by simp [n], fun k hk => ?_⟩
    simp only [List.range_zero, List.foldl_nil, sumF]
    rw [getElem!_pos (Array.replicate n 0) k (by simp [n]; omega)]
    simp; rfl
  | succ I ih =>
    intro hI
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range I).foldl (kOuter hh) (Array.replicate n 0) = acc at h1 h2
    obtain ⟨g1, _, g3⟩ := kInner hh I acc h1 512 (Nat.le_refl _)
    refine ⟨g1, fun k hk => ?_⟩
    simp only [kOuter]
    rw [g3 k hk, ite_eq_left hk, h2 k hk]
    rfl

/-- Coefficient `k` of `keyPoly ĥ` is `n⁻¹ Σᵢ ĥᵢ ωᵢ⁻ᵏ`. -/
theorem keyPoly_coeff (hh : Array Nat) (k : Nat) (hk : k < 512) :
    fv (FnDsa512.keyPoly hh) k = sumF 512 (fun i => fv hh i * W i ^ k) * toF FnDsa512.nInv := by
  obtain ⟨h1, h2⟩ := kOuter_spec hh 512 (Nat.le_refl _)
  rw [fv, keyPoly_eq', getElem!_pos _ k (by rw [Array.size_map, h1]; exact hk), Array.getElem_map,
    toF_mod, toF_mul, ← getElem!_pos _ k (by rw [h1]; exact hk), h2 k hk]

theorem keyPoly_size (hh : Array Nat) : (FnDsa512.keyPoly hh).size = 512 := by
  rw [keyPoly_eq', Array.size_map, (kOuter_spec hh 512 (Nat.le_refl _)).1]

theorem sumF_ind (m j : Nat) (f : Nat → F) (c : F) :
    sumF m (fun i => f i * (if i = j then c else 0)) = if j < m then f j * c else 0 := by
  induction m with
  | zero => simp only [sumF]; rw [ite_eq_right (by omega)]
  | succ m ih =>
    simp only [sumF]; rw [ih]
    by_cases hjm : j = m
    · subst hjm; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]; grind
    · rw [ite_eq_right (show ¬(m = j) by omega)]
      by_cases hj : j < m
      · rw [ite_eq_left hj, ite_eq_left (by omega)]; grind
      · rw [ite_eq_right hj, ite_eq_right (by omega)]; grind

theorem fnd_nInv : toF 512 * toF FnDsa512.nInv = 1 := by
  have h := congrArg toF FnDsa512.n_mul_nInv
  rw [toF_mod, toF_mul] at h
  exact h

/-- **Interpolation is correct**: `keyPoly ĥ` evaluates to `ĥⱼ` at the `j`-th point. -/
theorem keyPoly_eval (hh : Array Nat) (j : Nat) (hj : j < 512) :
    sumF 512 (fun k => fv (FnDsa512.keyPoly hh) k * R j ^ k) = fv hh j := by
  rw [sumF_congr 512 _ (fun k => toF FnDsa512.nInv *
      sumF 512 (fun i => fv hh i * (W i * R j) ^ k)) (fun k hk => by
        rw [keyPoly_coeff hh k hk, ← sumF_mul_right, ← sumF_mul_right, ← sumF_mul]
        apply sumF_congr; intro i _; rw [mul_pow]; grind),
    sumF_mul, sumF_swap]
  rw [sumF_congr 512 _ (fun i => fv hh i * (if i = j then toF 512 else 0)) (fun i hi => by
      rw [sumF_mul, ortho i j hi hj]), sumF_ind, ite_eq_left hj]
  have := fnd_nInv
  generalize toF FnDsa512.nInv = N at this ⊢
  generalize toF 512 = M at this ⊢
  grind

/-! ## NTT-domain product = interpolation + schoolbook product -/

theorem fnd_ntt (a : Array Nat) : FnDsa512.ntt a = nttG FnDsa512.zetas Falcon512.levels a := rfl

/-- **`mulKeyNtt ≡ mulKeySpec`** on every length-512 `a` and every NTT-domain key `ĥ`. -/
theorem mulKeyNtt_eq_mulKeySpec (a hh : Array Nat) (ha : a.size = 512) :
    FnDsa512.mulKeyNtt a hh = FnDsa512.mulKeySpec a hh := by
  let K := FnDsa512.keyPoly hh
  let S := mulSpec a K
  let P : Array Nat := (List.range n).toArray.map fun i => (FnDsa512.ntt a)[i]! * hh[i]! % q
  have hPs : P.size = 512 := by simp [P, n]
  have hPget : ∀ i, i < 512 → P[i]! = (FnDsa512.ntt a)[i]! * hh[i]! % q := by
    intro i hi
    rw [getElem!_pos _ _ (by rw [hPs]; exact hi)]
    simp [P]
  have hPlt : ∀ i, i < 512 → P[i]! < q := fun i hi => by
    rw [hPget i hi]; exact Nat.mod_lt _ (by decide)
  have hSs : S.size = 512 := mulSpec_size a K
  have hPS : ∀ i, i < 512 → fv P i = 1 * fv (nttG FnDsa512.zetas Falcon512.levels S) i := by
    intro i hi
    have hr := R_pow i hi
    rw [ntt_eval FnDsa512.zetas fnd_htab S hSs i hi, conv a K _ hr, keyPoly_eval hh i hi,
      ← ntt_eval FnDsa512.zetas fnd_htab a ha i hi, ← fnd_ntt]
    simp only [fv]; rw [hPget i hi, toF_mod, toF_mul]; grind
  have hch := inv_chain FnDsa512.zetas FnDsa512.izetas fnd_hinv Falcon512.levels
    (fun _ h => h) S P hSs hPs hPlt 1 hPS
  obtain ⟨hIs, _⟩ := inttG_ok FnDsa512.izetas Falcon512.levels.reverse
    (fun _ h => List.mem_reverse.mp h) P hPs hPlt
  have hmul : FnDsa512.mulKeyNtt a hh =
      (inttG FnDsa512.izetas Falcon512.levels.reverse P).map
        fun x => x * FnDsa512.nInv % q := rfl
  rw [hmul, show FnDsa512.mulKeySpec a hh = S from rfl]
  apply Array.ext
  · simp [hIs, hSs]
  · intro i h1 h2
    have hi : i < 512 := by simpa [hIs] using h1
    have e := hch i hi
    simp only [fv] at e
    apply toF_inj _ _ (by rw [Array.getElem_map]; exact Nat.mod_lt _ (by decide))
      (by have := mulSpec_lt a K i hi; rwa [getElem!_pos S i h2] at this)
    rw [Array.getElem_map, toF_mod, toF_mul,
      ← getElem!_pos (inttG FnDsa512.izetas Falcon512.levels.reverse P) i (by rw [hIs]; exact hi),
      ← getElem!_pos S i h2, e]
    have : (2 : F) ^ Falcon512.levels.length = toF 512 := by decide
    rw [this]
    have hn := fnd_nInv
    generalize toF S[i]! = x
    generalize toF FnDsa512.nInv = N at hn ⊢
    generalize toF 512 = M at hn ⊢
    grind

/-! ## `verify = verifySpec` (FN-DSA-512) -/

theorem decodeCoeffs_length : ∀ (k : Nat) (bits : List Bool) (cs : List Int) (rest : List Bool),
    FnDsa512.decodeCoeffs k bits = some (cs, rest) → cs.length = k := by
  intro k
  induction k with
  | zero => intro bits cs rest h; simp [FnDsa512.decodeCoeffs] at h; rw [h.1]; rfl
  | succ k ih =>
    intro bits cs rest h
    simp only [FnDsa512.decodeCoeffs] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i c r _ cs' r' hcs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, ih _ _ _ hcs]

theorem decodeSig_size (sig : List UInt8) (nonce : List UInt8) (s2 : Array Int)
    (h : FnDsa512.decodeSig sig = some (nonce, s2)) : s2.size = 512 := by
  unfold FnDsa512.decodeSig at h
  split at h
  · split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i s2' hs2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        unfold FnDsa512.decodeS2 at hs2
        split at hs2
        · contradiction
        · rename_i cs rest hcs
          split at hs2
          · contradiction
          · simp only [Option.some.injEq] at hs2
            rw [← hs2, List.size_toArray, decodeCoeffs_length _ _ _ _ hcs]; rfl
  · contradiction

/-- **The fast FN-DSA-512 verifier equals the specification verifier on every input.** -/
theorem verify_eq_verifySpec : FnDsa512.verify = FnDsa512.verifySpec := by
  funext pk sig ctx msg
  unfold FnDsa512.verify FnDsa512.verifySpec FnDsa512.verifyWith
  split
  · rfl
  · split
    · rename_i h nonce s2 hpk hsig
      rw [mulKeyNtt_eq_mulKeySpec _ _ (by simp [decodeSig_size sig nonce s2 hsig])]
    · rfl

end LeanSVM.FnDsaNttCorrect

-- Build-time audit: every theorem in this namespace uses only the standard axioms.
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.FnDsaNttCorrect.")
