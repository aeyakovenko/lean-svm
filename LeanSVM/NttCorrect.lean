/-
  LeanSVM.NttCorrect
  **The Falcon-512 NTT verifier equals its schoolbook specification, for every input.**

  Main results (zero `sorry`; kernel axioms only `propext`, `Classical.choice`, `Quot.sound`,
  enforced at build time by the audit at the end of this file):
  - `mulNtt_eq_mulSpec` : `Falcon512.mulNtt a b = Falcon512.mulSpec a b` for all length-512
                          `a`, `b` — the in-place Cooley–Tukey / Gentleman–Sande code equals
                          the schoolbook negacyclic convolution, exactly (not just mod `q`).
  - `verify_eq_verifySpec` : `Falcon512.verify = Falcon512.verifySpec`.

  Proof outline, generic in the twiddle tables (`zt`, `izt`) so it can be reused for other
  transforms with the same layout:
  1. Loops → formulas (`inner`, `outer`, `levelG_get`): one level of the imperative
     `foldl`/`set!` code equals the butterfly formula on every block.
  2. `inv_chain`: each Gentleman–Sande level undoes its Cooley–Tukey level up to a factor 2
     (`izt[m]·zt[m] ≡ 1`), so `INTT(NTT x) ≡ 2⁹·n⁻¹·x ≡ x`.
  3. `ntt_eval`: output `k` of the forward transform is the input polynomial evaluated at
     `Zn zt (512 + k)`. The invariant: block `c` of each level evaluates to the input at
     every root of its node's modulus `x^size − Zn zt node` (`eval_step`); the only table
     fact used is `zt[m]² ≡ Zn zt m` (node `m`'s twiddle squares to its parent's constant).
  4. `root_pow`: every evaluation point is a root of `x⁵¹² + 1`, and `conv`: at such a
     root the schoolbook product evaluates to the product of the evaluations.
  Hence `NTT(a)⊙NTT(b) ≡ NTT(mulSpec a b)`, and applying the inverse gives the result.
  The three table facts for Falcon's `zetas`/`izetas` are checked by `decide +kernel`.
-/
import LeanSVM.Falcon512
import LeanSVM.Verify.Hygiene

namespace LeanSVM.NttCorrect

open LeanSVM.Falcon512 (q n modq mulSpec)

/-! ## Arrays -/

theorem get_set! (a : Array Nat) (i k v : Nat) :
    (a.set! i v)[k]! = if i = k ∧ i < a.size then v else a[k]! := by
  simp only [Array.getElem!_eq_getD, Array.set!_eq_setIfInBounds, Array.getD]
  by_cases h : k < a.size
  · simp [h, Array.getElem_setIfInBounds]; grind
  · simp [h]; grind

/-! ## Generic levels (parameterised by the twiddle table) -/

/-- One butterfly at offset `base + j`: `(x, y) ↦ (f x y, g x y)` on `(a[i], a[i+len])`. -/
def bStep (f g : Nat → Nat → Nat) (len base : Nat) (a : Array Nat) (j : Nat) : Array Nat :=
  let i := base + j
  let x := a[i]!
  let y := a[i + len]!
  (a.set! i (f x y)).set! (i + len) (g x y)

/-- Cooley–Tukey butterfly with twiddle `z`. -/
def nF (z : Nat) (x y : Nat) : Nat := (x + z * y % q) % q
def nG (z : Nat) (x y : Nat) : Nat := (x + q - z * y % q) % q
/-- Gentleman–Sande butterfly with twiddle `z`. -/
def iF (_z : Nat) (x y : Nat) : Nat := (x + y) % q
def iG (z : Nat) (x y : Nat) : Nat := z * ((x + q - y) % q) % q

/-- A whole level: block `blk` uses the butterfly built from `zt[n/(2len) + blk]`. -/
def levelG (F G : Nat → Nat → Nat → Nat) (zt : Array Nat) (len : Nat) (a : Array Nat) :
    Array Nat :=
  (List.range (n / (2 * len))).foldl (fun a blk =>
    let z := zt[n / (2 * len) + blk]!
    (List.range len).foldl (bStep (F z) (G z) len (blk * 2 * len)) a) a

theorem falcon_nttLevel : Falcon512.nttLevel = levelG nF nG Falcon512.zetas := rfl
theorem falcon_inttLevel : Falcon512.inttLevel = levelG iF iG Falcon512.izetas := rfl

/-! ## Inner loop -/

theorem inner (f g : Nat → Nat → Nat) (len base : Nat) (a : Array Nat)
    (hsz : base + 2 * len ≤ a.size) :
    ∀ J, J ≤ len →
      ((List.range J).foldl (bStep f g len base) a).size = a.size ∧
      ∀ k, ((List.range J).foldl (bStep f g len base) a)[k]! =
        if base ≤ k ∧ k < base + J then f a[k]! a[k + len]!
        else if base + len ≤ k ∧ k < base + len + J then g a[k - len]! a[k]!
        else a[k]! := by
  intro J
  induction J with
  | zero =>
    intro _
    refine ⟨rfl, fun k => ?_⟩
    simp only [List.range_zero, List.foldl_nil]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ J ih =>
    intro hJ
    obtain ⟨hs, hv⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hb : (List.range J).foldl (bStep f g len base) a = b at hs hv
    have h1 : b[base + J]! = a[base + J]! := by
      rw [hv, ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2 : b[base + J + len]! = a[base + J + len]! := by
      rw [hv, ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨by simp [bStep, hs], fun k => ?_⟩
    simp only [bStep, get_set!, Array.size_set!, hs, h1, h2]
    rw [hv k]
    by_cases hk2 : base + J + len = k
    · subst hk2
      rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
        show base + J + len - len = base + J by omega]
    rw [ite_eq_right (by omega)]
    by_cases hk1 : base + J = k
    · subst hk1
      rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left ⟨by omega, by omega⟩]
    rw [ite_eq_right (by omega)]
    by_cases c1 : base ≤ k ∧ k < base + J
    · rw [ite_eq_left c1, ite_eq_left (show base ≤ k ∧ k < base + (J + 1) by omega)]
    rw [ite_eq_right c1, ite_eq_right (show ¬(base ≤ k ∧ k < base + (J + 1)) by omega)]
    by_cases c2 : base + len ≤ k ∧ k < base + len + J
    · rw [ite_eq_left c2, ite_eq_left (show base + len ≤ k ∧ k < base + len + (J + 1) by omega)]
    rw [ite_eq_right c2, ite_eq_right (show ¬(base + len ≤ k ∧ k < base + len + (J + 1)) by omega)]

theorem inner_full (f g : Nat → Nat → Nat) (len base : Nat) (a : Array Nat)
    (hsz : base + 2 * len ≤ a.size) :
    ((List.range len).foldl (bStep f g len base) a).size = a.size ∧
    ∀ k, ((List.range len).foldl (bStep f g len base) a)[k]! =
      if base ≤ k ∧ k < base + len then f a[k]! a[k + len]!
      else if base + len ≤ k ∧ k < base + 2 * len then g a[k - len]! a[k]!
      else a[k]! := by
  obtain ⟨h1, h2⟩ := inner f g len base a hsz len (Nat.le_refl _)
  exact ⟨h1, fun k => by rw [h2 k, show base + len + len = base + 2 * len by omega]⟩

/-! ## Outer loop -/

theorem outer (F G : Nat → Nat → Nat → Nat) (zt : Array Nat) (len nb : Nat) (a : Array Nat)
    (hsz : nb * (2 * len) ≤ a.size) :
    ∀ B, B ≤ nb →
      let c := (List.range B).foldl (fun a blk =>
        let z := zt[nb + blk]!
        (List.range len).foldl (bStep (F z) (G z) len (blk * 2 * len)) a) a
      c.size = a.size ∧
      (∀ blk j, blk < B → j < len →
        c[blk * 2 * len + j]! =
          F zt[nb + blk]! a[blk * 2 * len + j]! a[blk * 2 * len + j + len]! ∧
        c[blk * 2 * len + len + j]! =
          G zt[nb + blk]! a[blk * 2 * len + j]! a[blk * 2 * len + len + j]!) ∧
      (∀ k, B * (2 * len) ≤ k → c[k]! = a[k]!) := by
  intro B
  induction B with
  | zero => intro _; exact ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ B ih =>
    intro hB
    obtain ⟨hs, hdone, hrest⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range B).foldl (fun a blk =>
        let z := zt[nb + blk]!
        (List.range len).foldl (bStep (F z) (G z) len (blk * 2 * len)) a) a = c at hs hdone hrest
    have hbase : B * 2 * len = B * (2 * len) := Nat.mul_assoc _ _ _
    have hle : (B + 1) * (2 * len) ≤ nb * (2 * len) := Nat.mul_le_mul_right _ hB
    have hsucc : (B + 1) * (2 * len) = B * (2 * len) + 2 * len := Nat.succ_mul _ _
    obtain ⟨hs', hv⟩ := inner_full (F zt[nb + B]!) (G zt[nb + B]!) len (B * 2 * len) c
      (by omega)
    refine ⟨by rw [hs', hs], ?_, ?_⟩
    · intro blk j hblk hj
      by_cases hlt : blk < B
      · have hb2 : (blk + 1) * (2 * len) ≤ B * (2 * len) := Nat.mul_le_mul_right _ hlt
        have hb3 : (blk + 1) * (2 * len) = blk * (2 * len) + 2 * len := Nat.succ_mul _ _
        have hb4 : blk * 2 * len = blk * (2 * len) := Nat.mul_assoc _ _ _
        rw [hv, hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hdone blk j hlt hj
      · have : blk = B := by omega
        subst this
        rw [hv, hv, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega),
          ite_eq_left ⟨by omega, by omega⟩, hrest _ (by omega), hrest _ (by omega),
          hrest _ (by omega), show blk * 2 * len + len + j - len = blk * 2 * len + j by omega,
          show blk * 2 * len + j + len = blk * 2 * len + len + j by omega]
        exact ⟨rfl, by rw [hrest _ (by omega)]⟩
    · intro k hk
      rw [hv, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hrest k (by omega)

/-! ## A whole level -/

theorem levels_facts (L : Nat) (hL : L ∈ Falcon512.levels) :
    0 < L ∧ n / (2 * L) * (2 * L) = 512 := by
  simp only [Falcon512.levels, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every index `< 512` lies in the low or high half of exactly one block. -/
theorem decomp (L i : Nat) (hL : 0 < L) :
    ∃ blk j, j < L ∧ (i = blk * 2 * L + j ∨ i = blk * 2 * L + L + j) ∧
      blk * (2 * L) ≤ i := by
  refine ⟨i / (2 * L), if i % (2 * L) < L then i % (2 * L) else i % (2 * L) - L, ?_⟩
  have h1 := Nat.div_add_mod i (2 * L)
  have h2 : i % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
  have h3 : i / (2 * L) * 2 * L = 2 * L * (i / (2 * L)) := by
    rw [Nat.mul_assoc, Nat.mul_comm]
  have h4 : i / (2 * L) * (2 * L) = 2 * L * (i / (2 * L)) := Nat.mul_comm _ _
  split <;> refine ⟨by omega, by omega, by omega⟩

theorem levelG_get (F G : Nat → Nat → Nat → Nat) (zt : Array Nat) (L : Nat)
    (hL : L ∈ Falcon512.levels) (a : Array Nat) (hs : a.size = 512) :
    (levelG F G zt L a).size = 512 ∧
    ∀ blk j, blk < n / (2 * L) → j < L →
      (levelG F G zt L a)[blk * 2 * L + j]! =
        F zt[n / (2 * L) + blk]! a[blk * 2 * L + j]! a[blk * 2 * L + L + j]! ∧
      (levelG F G zt L a)[blk * 2 * L + L + j]! =
        G zt[n / (2 * L) + blk]! a[blk * 2 * L + j]! a[blk * 2 * L + L + j]! := by
  obtain ⟨_, hnb⟩ := levels_facts L hL
  obtain ⟨h1, h2, _⟩ := outer F G zt L (n / (2 * L)) a (by omega) (n / (2 * L)) (Nat.le_refl _)
  exact ⟨by rw [levelG]; rw [h1, hs], fun blk j hb hj => by
    have := h2 blk j hb hj
    rw [show blk * 2 * L + j + L = blk * 2 * L + L + j by omega] at this
    exact this⟩

/-! ## The field `ℤ/q` -/

abbrev F := Fin 12289

theorem q_eq : q = 12289 := rfl

def toF (x : Nat) : F := ⟨x % 12289, Nat.mod_lt _ (by decide)⟩

theorem toF_add (x y : Nat) : toF (x + y) = toF x + toF y := by
  apply Fin.ext; simp [toF, Fin.val_add, Nat.add_mod]
theorem toF_mul (x y : Nat) : toF (x * y) = toF x * toF y := by
  apply Fin.ext; simp [toF, Fin.val_mul, Nat.mul_mod]
theorem toF_mod (x : Nat) : toF (x % q) = toF x := by
  apply Fin.ext; simp [toF, q_eq]
theorem toF_q : toF q = 0 := by decide
theorem toF_sub (x y : Nat) (h : y ≤ x) : toF (x - y) = toF x - toF y := by
  have : toF x = toF (x - y) + toF y := by rw [← toF_add]; congr 1; omega
  rw [this]; grind
theorem toF_inj (x y : Nat) (hx : x < q) (hy : y < q) (h : toF x = toF y) : x = y := by
  have := congrArg Fin.val h
  simp only [toF, q_eq] at this hx hy
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
theorem toF_pow (x k : Nat) : toF (x ^ k) = toF x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, toF_mul, ih]; grind

/-- An array viewed as a function into `ℤ/q`. -/
def fv (a : Array Nat) (i : Nat) : F := toF a[i]!

theorem nF_toF (z x y : Nat) : toF (nF z x y) = toF x + toF z * toF y := by
  rw [nF, toF_mod, toF_add, toF_mod, toF_mul]
theorem nG_toF (z x y : Nat) : toF (nG z x y) = toF x - toF z * toF y := by
  have ht : z * y % q < q := Nat.mod_lt _ (by decide)
  rw [nG, toF_mod, toF_sub _ _ (by omega), toF_add, toF_q, toF_mod, toF_mul]; grind
theorem iF_toF (z x y : Nat) : toF (iF z x y) = toF x + toF y := by
  rw [iF, toF_mod, toF_add]
theorem iG_toF (z x y : Nat) (hy : y < q) : toF (iG z x y) = toF z * (toF x - toF y) := by
  rw [iG, toF_mod, toF_mul, toF_mod, toF_sub _ _ (by omega), toF_add, toF_q]; grind

theorem nF_lt (z x y : Nat) : nF z x y < q := Nat.mod_lt _ (by decide)
theorem nG_lt (z x y : Nat) : nG z x y < q := Nat.mod_lt _ (by decide)
theorem iF_lt (z x y : Nat) : iF z x y < q := Nat.mod_lt _ (by decide)
theorem iG_lt (z x y : Nat) : iG z x y < q := Nat.mod_lt _ (by decide)

/-- All entries of a level's output are reduced when the butterfly outputs are. -/
theorem levelG_lt (F G : Nat → Nat → Nat → Nat) (hF : ∀ z x y, F z x y < q)
    (hG : ∀ z x y, G z x y < q) (zt : Array Nat) (L : Nat)
    (hL : L ∈ Falcon512.levels) (a : Array Nat) (hs : a.size = 512) :
    ∀ i, i < 512 → (levelG F G zt L a)[i]! < q := by
  intro i hi
  obtain ⟨hL0, hnb⟩ := levels_facts L hL
  obtain ⟨_, hv⟩ := levelG_get F G zt L hL a hs
  obtain ⟨blk, j, hj, hij, hle⟩ := decomp L i hL0
  have hblk : blk < n / (2 * L) := by
    have : blk * (2 * L) < n / (2 * L) * (2 * L) := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  rcases hij with rfl | rfl
  · rw [(hv blk j hblk hj).1]; exact hF _ _ _
  · rw [(hv blk j hblk hj).2]; exact hG _ _ _

/-! ## Inverse levels undo forward levels -/

theorem blk_bound (L blk : Nat) (hL : L ∈ Falcon512.levels) (hb : blk < n / (2 * L)) :
    blk * 2 * L + L + L ≤ 512 ∧ n / (2 * L) + blk < 512 := by
  obtain ⟨hL0, hnb⟩ := levels_facts L hL
  have h1 : (blk + 1) * (2 * L) ≤ n / (2 * L) * (2 * L) := Nat.mul_le_mul_right _ hb
  have h2 : (blk + 1) * (2 * L) = blk * 2 * L + L + L := by
    rw [Nat.succ_mul, Nat.mul_assoc]; omega
  have h3 : n / (2 * L) ≤ 256 := by
    have : n / (2 * L) * 2 ≤ n / (2 * L) * (2 * L) := Nat.mul_le_mul_left _ (by omega)
    omega
  omega

theorem inv_level (zt izt : Array Nat) (hinv : ∀ m, m < 512 → toF zt[m]! * toF izt[m]! = 1)
    (L : Nat) (hL : L ∈ Falcon512.levels) (a a' : Array Nat) (hs : a.size = 512)
    (hs' : a'.size = 512) (hlt : ∀ i, i < 512 → a'[i]! < q) (s : F)
    (h : ∀ i, i < 512 → fv a' i = s * fv (levelG nF nG zt L a) i) :
    ∀ i, i < 512 → fv (levelG iF iG izt L a') i = 2 * s * fv a i := by
  intro i hi
  obtain ⟨hL0, hnb⟩ := levels_facts L hL
  obtain ⟨_, hN⟩ := levelG_get nF nG zt L hL a hs
  obtain ⟨_, hI⟩ := levelG_get iF iG izt L hL a' hs'
  obtain ⟨blk, j, hj, hij, hle⟩ := decomp L i hL0
  have hblk : blk < n / (2 * L) := by
    have : blk * (2 * L) < n / (2 * L) * (2 * L) := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  obtain ⟨hb1, hb2⟩ := blk_bound L blk hL hblk
  have hz := hinv _ hb2
  have hlo := h (blk * 2 * L + j) (by omega)
  have hhi := h (blk * 2 * L + L + j) (by omega)
  simp only [fv] at hlo hhi ⊢
  rw [(hN blk j hblk hj).1, nF_toF] at hlo
  rw [(hN blk j hblk hj).2, nG_toF] at hhi
  rcases hij with rfl | rfl
  · rw [(hI blk j hblk hj).1, iF_toF, hlo, hhi]; grind
  · rw [(hI blk j hblk hj).2, iG_toF _ _ _ (hlt _ (by omega)), hlo, hhi]; grind

def nttG (zt : Array Nat) (ls : List Nat) (a : Array Nat) : Array Nat :=
  ls.foldl (fun a L => levelG nF nG zt L a) a
def inttG (izt : Array Nat) (ls : List Nat) (a : Array Nat) : Array Nat :=
  ls.foldl (fun a L => levelG iF iG izt L a) a

theorem nttG_size (zt : Array Nat) (ls : List Nat) (hls : ∀ L ∈ ls, L ∈ Falcon512.levels) :
    ∀ a : Array Nat, a.size = 512 → (nttG zt ls a).size = 512 := by
  induction ls with
  | nil => intro a h; exact h
  | cons L ls ih =>
    intro a h
    exact ih (fun L' h' => hls L' (List.mem_cons_of_mem _ h')) _
      (levelG_get _ _ zt L (hls L (List.mem_cons_self ..)) a h).1

theorem inttG_ok (izt : Array Nat) (ls : List Nat) (hls : ∀ L ∈ ls, L ∈ Falcon512.levels) :
    ∀ a : Array Nat, a.size = 512 → (∀ i, i < 512 → a[i]! < q) →
      (inttG izt ls a).size = 512 ∧ ∀ i, i < 512 → (inttG izt ls a)[i]! < q := by
  induction ls with
  | nil => intro a h1 h2; exact ⟨h1, h2⟩
  | cons L ls ih =>
    intro a h1 h2
    have hL := hls L (List.mem_cons_self ..)
    exact ih (fun L' h' => hls L' (List.mem_cons_of_mem _ h')) _
      (levelG_get _ _ izt L hL a h1).1 (levelG_lt iF iG iF_lt iG_lt izt L hL a h1)

theorem inv_chain (zt izt : Array Nat) (hinv : ∀ m, m < 512 → toF zt[m]! * toF izt[m]! = 1)
    (ls : List Nat) (hls : ∀ L ∈ ls, L ∈ Falcon512.levels) :
    ∀ (a a' : Array Nat), a.size = 512 → a'.size = 512 → (∀ i, i < 512 → a'[i]! < q) →
      ∀ s : F, (∀ i, i < 512 → fv a' i = s * fv (nttG zt ls a) i) →
      ∀ i, i < 512 → fv (inttG izt ls.reverse a') i = 2 ^ ls.length * s * fv a i := by
  induction ls with
  | nil =>
    intro a a' _ _ _ s h i hi
    simp only [inttG, nttG, List.reverse_nil, List.foldl_nil, List.length_nil] at h ⊢
    rw [h i hi]; grind
  | cons L ls ih =>
    intro a a' hs hs' hlt s h i hi
    have hL := hls L (List.mem_cons_self ..)
    have hls' : ∀ L' ∈ ls, L' ∈ Falcon512.levels := fun L' h' => hls L' (List.mem_cons_of_mem _ h')
    have hN := (levelG_get nF nG zt L hL a hs).1
    have ih' := ih hls' (levelG nF nG zt L a) a' hN hs' hlt s h
    obtain ⟨hs2, hlt2⟩ := inttG_ok izt ls.reverse (fun L' h' => hls' L' (List.mem_reverse.mp h'))
      a' hs' hlt
    have := inv_level zt izt hinv L hL a (inttG izt ls.reverse a') hs hs2 hlt2
      (2 ^ ls.length * s) ih' i hi
    simp only [inttG, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [inttG] at this
    rw [this, List.length_cons]; grind

/-! ## Finite sums in `ℤ/q` -/

def sumF : Nat → (Nat → F) → F
  | 0, _ => 0
  | m + 1, f => sumF m f + f m

theorem sumF_congr (m : Nat) (f g : Nat → F) (h : ∀ j, j < m → f j = g j) :
    sumF m f = sumF m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumF]; rw [ih (fun j hj => h j (by omega)), h m (by omega)]

theorem sumF_add (m : Nat) (f g : Nat → F) :
    sumF m (fun j => f j + g j) = sumF m f + sumF m g := by
  induction m with
  | zero => simp [sumF]
  | succ m ih => simp only [sumF]; rw [ih]; grind

theorem sumF_sub (m : Nat) (f g : Nat → F) :
    sumF m (fun j => f j - g j) = sumF m f - sumF m g := by
  induction m with
  | zero => simp [sumF]
  | succ m ih => simp only [sumF]; rw [ih]; grind

theorem sumF_mul (m : Nat) (c : F) (f : Nat → F) :
    sumF m (fun j => c * f j) = c * sumF m f := by
  induction m with
  | zero => simp only [sumF]; grind
  | succ m ih => simp only [sumF]; rw [ih]; grind

theorem sumF_split (m k : Nat) (f : Nat → F) :
    sumF (m + k) f = sumF m f + sumF k (fun j => f (m + j)) := by
  induction k with
  | zero => simp [sumF]
  | succ k ih => rw [← Nat.add_assoc]; simp only [sumF]; rw [ih]; grind

/-! ## Forward levels evaluate at roots -/

/-- The constant of node `m` in the factor tree of `x⁵¹² + 1`: node `m` holds the
    residue modulo `x^size − Zn m`. -/
def Zn (zt : Array Nat) (m : Nat) : F :=
  if m % 2 = 0 then toF zt[m / 2]! else -toF zt[m / 2]!

/-- Block `c` (of `nbn` blocks of size `Lb`) of `w` evaluates, at every root `r` of
    `x^Lb − Zn (nbn + c)`, to `V r`. -/
def Inv (zt : Array Nat) (V : F → F) (w : Array Nat) (Lb nbn : Nat) : Prop :=
  ∀ c, c < nbn → ∀ r : F, r ^ Lb = Zn zt (nbn + c) →
    sumF Lb (fun j => fv w (c * Lb + j) * r ^ j) = V r

theorem eval_step (zt : Array Nat)
    (htab : ∀ m, 1 ≤ m → m < 512 → toF zt[m]! * toF zt[m]! = Zn zt m)
    (V : F → F) (L : Nat) (hL : L ∈ Falcon512.levels) (w : Array Nat) (hs : w.size = 512)
    (Lb nb : Nat) (hLb : Lb = L + L) (hnb : nb = n / (2 * L))
    (hinv : Inv zt V w Lb nb) : Inv zt V (levelG nF nG zt L w) L (2 * nb) := by
  subst hLb hnb
  intro c hc r hr
  obtain ⟨hL0, hnbL⟩ := levels_facts L hL
  obtain ⟨_, hN⟩ := levelG_get nF nG zt L hL w hs
  obtain ⟨p, hp⟩ : ∃ p, c = 2 * p ∨ c = 2 * p + 1 := ⟨c / 2, by omega⟩
  have hpb : p < n / (2 * L) := by omega
  obtain ⟨hb1, hb2⟩ := blk_bound L p hL hpb
  have hz := htab (n / (2 * L) + p) (by omega) hb2
  have hpow : ∀ j, r ^ (L + j) = r ^ L * r ^ j := fun j => by grind
  have hparent := hinv p hpb r (by
    have : r ^ (L + L) = r ^ L * r ^ L := hpow L
    rw [this, hr, ← hz]
    rcases hp with rfl | rfl
    · simp only [Zn, show (2 * (n / (2 * L)) + 2 * p) % 2 = 0 by omega,
        show (2 * (n / (2 * L)) + 2 * p) / 2 = n / (2 * L) + p by omega, ite_true]
    · simp only [Zn, show ¬((2 * (n / (2 * L)) + (2 * p + 1)) % 2 = 0) by omega,
        show (2 * (n / (2 * L)) + (2 * p + 1)) / 2 = n / (2 * L) + p by omega, ite_false]
      grind)
  have hpL : p * (L + L) = p * 2 * L := by rw [Nat.mul_assoc, Nat.two_mul]
  rw [hpL, sumF_split] at hparent
  have hsplit : sumF L (fun j => fv w (p * 2 * L + (L + j)) * r ^ (L + j)) =
      r ^ L * sumF L (fun j => fv w (p * 2 * L + L + j) * r ^ j) := by
    rw [← sumF_mul]; apply sumF_congr; intro j _
    rw [hpow, show p * 2 * L + (L + j) = p * 2 * L + L + j by omega]; grind
  rw [hsplit] at hparent
  rcases hp with rfl | rfl
  · have hcL : 2 * p * L = p * 2 * L := by rw [Nat.mul_comm 2 p]
    have hrz : r ^ L = toF zt[n / (2 * L) + p]! := by
      rw [hr]; simp only [Zn, show (2 * (n / (2 * L)) + 2 * p) % 2 = 0 by omega,
        show (2 * (n / (2 * L)) + 2 * p) / 2 = n / (2 * L) + p by omega, ite_true]
    rw [← hparent, hcL]
    rw [sumF_congr L _ (fun j => fv w (p * 2 * L + j) * r ^ j +
        r ^ L * (fv w (p * 2 * L + L + j) * r ^ j)) (fun j hj => by
          simp only [fv]; rw [(hN p j hpb hj).1, nF_toF, ← hrz]; grind),
      sumF_add, sumF_mul]
  · have hcL : (2 * p + 1) * L = p * 2 * L + L := by
      rw [Nat.succ_mul, Nat.mul_comm 2 p]
    have hrz : r ^ L = -toF zt[n / (2 * L) + p]! := by
      rw [hr]; simp only [Zn, show ¬((2 * (n / (2 * L)) + (2 * p + 1)) % 2 = 0) by omega,
        show (2 * (n / (2 * L)) + (2 * p + 1)) / 2 = n / (2 * L) + p by omega, ite_false]
    rw [← hparent, hcL]
    rw [sumF_congr L _ (fun j => fv w (p * 2 * L + j) * r ^ j +
        r ^ L * (fv w (p * 2 * L + L + j) * r ^ j)) (fun j hj => by
          simp only [fv]; rw [show p * 2 * L + L + j = p * 2 * L + L + j from rfl,
            (hN p j hpb hj).2, nG_toF, hrz]; grind),
      sumF_add, sumF_mul]

set_option maxRecDepth 100000 in
theorem ntt_eval (zt : Array Nat)
    (htab : ∀ m, 1 ≤ m → m < 512 → toF zt[m]! * toF zt[m]! = Zn zt m)
    (a : Array Nat) (hs0 : a.size = 512) :
    ∀ k, k < 512 → fv (nttG zt Falcon512.levels a) k =
      sumF 512 (fun i => fv a i * Zn zt (512 + k) ^ i) := by
  let V : F → F := fun r => sumF 512 (fun i => fv a i * r ^ i)
  have i0 : Inv zt V a 512 1 := by
    intro c hc r _
    have : c = 0 := by omega
    subst this
    exact sumF_congr _ _ _ (fun j _ => by rw [Nat.zero_mul, Nat.zero_add])
  have hs1 := (levelG_get nF nG zt 256 (by decide) a hs0).1
  have i1 := eval_step zt htab V 256 (by decide) a hs0 512 1 (by decide) (by decide) i0
  have hs2 := (levelG_get nF nG zt 128 (by decide) (levelG nF nG zt 256 a) hs1).1
  have i2 := eval_step zt htab V 128 (by decide) (levelG nF nG zt 256 a) hs1 256 2 (by decide) (by decide) i1
  have hs3 := (levelG_get nF nG zt 64 (by decide) (levelG nF nG zt 128 (levelG nF nG zt 256 a)) hs2).1
  have i3 := eval_step zt htab V 64 (by decide) (levelG nF nG zt 128 (levelG nF nG zt 256 a)) hs2 128 4 (by decide) (by decide) i2
  have hs4 := (levelG_get nF nG zt 32 (by decide) (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a))) hs3).1
  have i4 := eval_step zt htab V 32 (by decide) (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a))) hs3 64 8 (by decide) (by decide) i3
  have hs5 := (levelG_get nF nG zt 16 (by decide) (levelG nF nG zt 32 (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a)))) hs4).1
  have i5 := eval_step zt htab V 16 (by decide) (levelG nF nG zt 32 (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a)))) hs4 32 16 (by decide) (by decide) i4
  have hs6 := (levelG_get nF nG zt 8 (by decide) (levelG nF nG zt 16 (levelG nF nG zt 32 (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a))))) hs5).1
  have i6 := eval_step zt htab V 8 (by decide) (levelG nF nG zt 16 (levelG nF nG zt 32 (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a))))) hs5 16 32 (by decide) (by decide) i5
  have hs7 := (levelG_get nF nG zt 4 (by decide) (levelG nF nG zt 8 (levelG nF nG zt 16 (levelG nF nG zt 32 (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a)))))) hs6).1
  have i7 := eval_step zt htab V 4 (by decide) (levelG nF nG zt 8 (levelG nF nG zt 16 (levelG nF nG zt 32 (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a)))))) hs6 8 64 (by decide) (by decide) i6
  have hs8 := (levelG_get nF nG zt 2 (by decide) (levelG nF nG zt 4 (levelG nF nG zt 8 (levelG nF nG zt 16 (levelG nF nG zt 32 (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a))))))) hs7).1
  have i8 := eval_step zt htab V 2 (by decide) (levelG nF nG zt 4 (levelG nF nG zt 8 (levelG nF nG zt 16 (levelG nF nG zt 32 (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a))))))) hs7 4 128 (by decide) (by decide) i7
  have hs9 := (levelG_get nF nG zt 1 (by decide) (levelG nF nG zt 2 (levelG nF nG zt 4 (levelG nF nG zt 8 (levelG nF nG zt 16 (levelG nF nG zt 32 (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a)))))))) hs8).1
  have i9 := eval_step zt htab V 1 (by decide) (levelG nF nG zt 2 (levelG nF nG zt 4 (levelG nF nG zt 8 (levelG nF nG zt 16 (levelG nF nG zt 32 (levelG nF nG zt 64 (levelG nF nG zt 128 (levelG nF nG zt 256 a)))))))) hs8 2 256 (by decide) (by decide) i8
  intro k hk
  have := i9 k hk (Zn zt (512 + k)) (by grind)
  show _ = V (Zn zt (512 + k))
  rw [← this]
  simp only [nttG, Falcon512.levels, List.foldl_cons, List.foldl_nil, sumF, Nat.mul_one,
    Nat.add_zero]
  grind

/-! ## The evaluation points are roots of `x⁵¹² + 1` -/

theorem pow_mul2 (x : F) (P : Nat) : x ^ (P * 2) = (x * x) ^ P := by
  induction P with
  | zero => grind
  | succ P ih =>
    rw [show (P + 1) * 2 = P * 2 + 2 by omega]
    have h1 : x ^ (P * 2 + 2) = x ^ (P * 2) * (x * x) := by grind
    rw [h1, ih]; grind

theorem Zn_pow (zt : Array Nat)
    (htab : ∀ m, 1 ≤ m → m < 512 → toF zt[m]! * toF zt[m]! = Zn zt m)
    (h0 : toF zt[0]! = 1) :
    ∀ d, d ≤ 9 → ∀ m, 2 ^ d ≤ m → m < 2 ^ (d + 1) → Zn zt m ^ (2 ^ d) = -1 := by
  intro d
  induction d with
  | zero =>
    intro _ m h1 h2
    have : m = 1 := by simp at h1 h2; omega
    subst this
    simp only [Zn, show ¬(1 % 2 = 0) by decide, ite_false, show 1 / 2 = 0 by decide, h0]
    grind
  | succ d ih =>
    intro hd m h1 h2
    have hP : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ ..
    have hP2 : 2 ^ (d + 1 + 1) = 2 ^ d * 2 * 2 := by rw [Nat.pow_succ, hP]
    have hd9 : 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have hsq : Zn zt m * Zn zt m = Zn zt (m / 2) := by
      have := htab (m / 2) (by omega) (by omega)
      rw [← this]; simp only [Zn]; split <;> grind
    rw [hP, pow_mul2, hsq]
    exact ih (by omega) (m / 2) (by omega) (by omega)

theorem root_pow (zt : Array Nat)
    (htab : ∀ m, 1 ≤ m → m < 512 → toF zt[m]! * toF zt[m]! = Zn zt m)
    (h0 : toF zt[0]! = 1) (k : Nat) (hk : k < 512) : Zn zt (512 + k) ^ 512 = -1 :=
  Zn_pow zt htab h0 9 (Nat.le_refl _) (512 + k) (Nat.le_add_right 512 k)
    (by rw [show 2 ^ (9 + 1) = 1024 from rfl]; omega)

/-! ## Falcon-512 tables -/

theorem falcon_tab_dec : (List.range 512).all (fun m =>
    (Falcon512.zetas[m]! < q) &&
    (m == 0 || Falcon512.zetas[m]! * Falcon512.zetas[m]! % q ==
      (if m % 2 = 0 then Falcon512.zetas[m / 2]! else (q - Falcon512.zetas[m / 2]!) % q))) = true := by
  decide +kernel

theorem falcon_zt0 : toF Falcon512.zetas[0]! = 1 := by decide +kernel

theorem toF_neg (x : Nat) (hx : x < q) : toF ((q - x) % q) = -toF x := by
  rw [toF_mod, toF_sub _ _ (by omega), toF_q]; grind

theorem falcon_htab : ∀ m, 1 ≤ m → m < 512 →
    toF Falcon512.zetas[m]! * toF Falcon512.zetas[m]! = Zn Falcon512.zetas m := by
  intro m h1 h2
  have h := List.all_eq_true.mp falcon_tab_dec m (List.mem_range.mpr h2)
  have hlt := List.all_eq_true.mp falcon_tab_dec (m / 2) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h hlt
  obtain ⟨_, h | h⟩ := h
  · omega
  rw [← toF_mul, ← toF_mod, h, Zn]
  split
  · rfl
  · exact toF_neg _ hlt.1

theorem falcon_hinv : ∀ m, m < 512 → toF Falcon512.zetas[m]! * toF Falcon512.izetas[m]! = 1 := by
  intro m hm
  have h := List.all_eq_true.mp Falcon512.tables_inverse m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [← toF_mul, ← toF_mod, h.1]; rfl

/-! ## Integers into `ℤ/q` -/

def intF (x : Int) : F := toF (x % 12289).toNat

theorem intF_add (x y : Int) : intF (x + y) = intF x + intF y := by
  apply Fin.ext; simp only [intF, toF, Fin.val_add]; omega
theorem intF_sub (x y : Int) : intF (x - y) = intF x - intF y := by
  have : intF x = intF (x - y) + intF y := by rw [← intF_add]; congr 1; omega
  rw [this]; grind
theorem intF_nat (m : Nat) : intF (m : Int) = toF m := by
  apply Fin.ext; simp only [intF, toF]; omega
theorem intF_natmul (x y : Nat) : intF ((x : Int) * (y : Int)) = toF x * toF y := by
  rw [← Int.natCast_mul, intF_nat, toF_mul]
theorem modq_toF (x : Int) : toF (modq x) = intF x := rfl

/-! ## More sums -/

theorem sumF_swap (m m' : Nat) (f : Nat → Nat → F) :
    sumF m (fun k => sumF m' (fun i => f k i)) = sumF m' (fun i => sumF m (fun k => f k i)) := by
  induction m with
  | zero =>
    simp only [sumF]
    induction m' with
    | zero => rfl
    | succ m' ih => simp only [sumF]; rw [← ih]; grind
  | succ m ih => simp only [sumF]; rw [ih, ← sumF_add]

theorem sumF_mul_right (m : Nat) (c : F) (f : Nat → F) :
    sumF m (fun j => f j * c) = sumF m f * c := by
  rw [sumF_congr m _ (fun j => c * f j) (fun j _ => by grind), sumF_mul]; grind

/-- Coefficient `k` of the schoolbook product, as a sum in `ℤ/q`. -/
theorem mulSpec_coeff (a b : Array Nat) (k : Nat) (hk : k < 512) :
    fv (mulSpec a b) k = sumF 512 (fun i =>
      if i ≤ k then fv a i * fv b (k - i) else -(fv a i * fv b (k + 512 - i))) := by
  have hget : (mulSpec a b)[k]! = modq ((List.range n).foldl (fun acc i =>
      let ai : Int := ((a[i]! : Nat) : Int)
      if i ≤ k then acc + ai * ((b[k - i]! : Nat) : Int)
      else acc - ai * ((b[k + n - i]! : Nat) : Int)) 0) := by
    simp only [mulSpec]
    rw [getElem!_pos _ _ (by simp [n]; omega)]
    simp [n]
  simp only [fv]
  rw [hget, modq_toF]
  generalize hg : (fun acc i =>
      let ai : Int := ((a[i]! : Nat) : Int)
      if i ≤ k then acc + ai * ((b[k - i]! : Nat) : Int)
      else acc - ai * ((b[k + n - i]! : Nat) : Int)) = g
  have key : ∀ m, intF ((List.range m).foldl g 0) = sumF m (fun i =>
      if i ≤ k then toF a[i]! * toF b[k - i]! else -(toF a[i]! * toF b[k + 512 - i]!)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sumF, ← ih, ← hg]
      simp only
      split
      · rw [intF_add, intF_natmul]
      · rw [intF_sub, intF_natmul, show n = 512 from rfl]; grind
  exact key 512

/-! ## The convolution theorem -/

theorem conv_inner (A : F) (B : Nat → F) (r : F) (hr : r ^ 512 = -1) (i : Nat) (hi : i < 512) :
    sumF 512 (fun k => (if i ≤ k then A * B (k - i) else -(A * B (k + 512 - i))) * r ^ k) =
      A * r ^ i * sumF 512 (fun t => B t * r ^ t) := by
  have e1 : (512 : Nat) = i + (512 - i) := by omega
  rw [e1, sumF_split]
  rw [sumF_congr i _ (fun k => A * r ^ i * (B (512 - i + k) * r ^ (512 - i + k)))
    (fun k hk => by
      rw [ite_eq_right (by omega), show k + (i + (512 - i)) - i = 512 - i + k by omega]
      have : r ^ (i + (512 - i + k)) = r ^ 512 * r ^ k := by
        rw [show i + (512 - i + k) = 512 + k by omega]; grind
      have h2 : r ^ i * r ^ (512 - i + k) = r ^ (i + (512 - i + k)) := by grind
      rw [show A * r ^ i * (B (512 - i + k) * r ^ (512 - i + k)) =
        A * B (512 - i + k) * (r ^ i * r ^ (512 - i + k)) by grind, h2, this, hr]
      grind)]
  rw [sumF_congr (512 - i) _ (fun t => A * r ^ i * (B t * r ^ t)) (fun t ht => by
      rw [ite_eq_left (by omega), show i + t - i = t by omega]
      have : r ^ (i + t) = r ^ i * r ^ t := by grind
      rw [this]; grind)]
  rw [sumF_mul, sumF_mul, show i + (512 - i) = (512 - i) + i by omega, sumF_split]
  grind

theorem conv (a b : Array Nat) (r : F) (hr : r ^ 512 = -1) :
    sumF 512 (fun k => fv (mulSpec a b) k * r ^ k) =
      sumF 512 (fun i => fv a i * r ^ i) * sumF 512 (fun j => fv b j * r ^ j) := by
  rw [sumF_congr 512 _ (fun k => sumF 512 (fun i =>
      (if i ≤ k then fv a i * fv b (k - i) else -(fv a i * fv b (k + 512 - i))) * r ^ k))
    (fun k hk => by rw [mulSpec_coeff a b k hk, ← sumF_mul_right])]
  rw [sumF_swap, ← sumF_mul_right]
  exact sumF_congr _ _ _ (fun i hi => by rw [conv_inner (fv a i) (fv b) r hr i hi])

/-! ## NTT product = schoolbook product (Falcon-512) -/

theorem falcon_ntt_eval (a : Array Nat) (hs : a.size = 512) (k : Nat) (hk : k < 512) :
    fv (Falcon512.ntt a) k =
      sumF 512 (fun i => fv a i * Zn Falcon512.zetas (512 + k) ^ i) :=
  ntt_eval Falcon512.zetas falcon_htab a hs k hk

theorem falcon_ntt_size (a : Array Nat) (hs : a.size = 512) : (Falcon512.ntt a).size = 512 :=
  nttG_size Falcon512.zetas Falcon512.levels (fun _ h => h) a hs

theorem mulSpec_size (a b : Array Nat) : (mulSpec a b).size = 512 := by
  simp [mulSpec, n]

theorem mulSpec_lt (a b : Array Nat) (i : Nat) (hi : i < 512) : (mulSpec a b)[i]! < q := by
  simp only [mulSpec]
  rw [getElem!_pos _ _ (by simp [n]; omega)]
  simp only [Array.getElem_map, modq, q_eq]
  omega

/-- **NTT ≡ schoolbook**: the fast negacyclic product equals the specification product on
    every pair of length-512 inputs. -/
theorem mulNtt_eq_mulSpec (a b : Array Nat) (ha : a.size = 512) (hb : b.size = 512) :
    Falcon512.mulNtt a b = mulSpec a b := by
  let S := mulSpec a b
  let P : Array Nat := (List.range n).toArray.map fun i =>
    (Falcon512.ntt a)[i]! * (Falcon512.ntt b)[i]! % q
  have hPs : P.size = 512 := by simp [P, n]
  have hPget : ∀ i, i < 512 → P[i]! = (Falcon512.ntt a)[i]! * (Falcon512.ntt b)[i]! % q := by
    intro i hi
    rw [getElem!_pos _ _ (by rw [hPs]; exact hi)]
    simp [P]
  have hPlt : ∀ i, i < 512 → P[i]! < q := fun i hi => by
    rw [hPget i hi]; exact Nat.mod_lt _ (by decide)
  have hSs : S.size = 512 := mulSpec_size a b
  -- `P` is the forward transform of `S`.
  have hPS : ∀ i, i < 512 → fv P i = 1 * fv (nttG Falcon512.zetas Falcon512.levels S) i := by
    intro i hi
    have hr := root_pow Falcon512.zetas falcon_htab falcon_zt0 i hi
    have e := falcon_ntt_eval S hSs i hi
    simp only [Falcon512.ntt, falcon_nttLevel] at e
    simp only [nttG]
    rw [e, conv a b _ hr, ← falcon_ntt_eval a ha i hi, ← falcon_ntt_eval b hb i hi]
    simp only [fv]; rw [hPget i hi, toF_mod, toF_mul]; grind
  have hch := inv_chain Falcon512.zetas Falcon512.izetas falcon_hinv Falcon512.levels
    (fun _ h => h) S P hSs hPs hPlt 1 hPS
  obtain ⟨hIs, _⟩ := inttG_ok Falcon512.izetas Falcon512.levels.reverse
    (fun _ h => List.mem_reverse.mp h) P hPs hPlt
  have hnInv : toF 512 * toF Falcon512.nInv = 1 := by
    have h := congrArg toF Falcon512.n_mul_nInv
    rw [toF_mod, toF_mul] at h
    exact h
  have hmul : Falcon512.mulNtt a b =
      (inttG Falcon512.izetas Falcon512.levels.reverse P).map fun x => x * Falcon512.nInv % q := by
    rfl
  rw [hmul]
  apply Array.ext
  · simp [hIs, mulSpec_size]
  · intro i h1 h2
    have hi : i < 512 := by simpa [hIs] using h1
    have e := hch i hi
    simp only [fv] at e
    apply toF_inj _ _ (by rw [Array.getElem_map]; exact Nat.mod_lt _ (by decide))
      (by have := mulSpec_lt a b i hi; rwa [getElem!_pos (mulSpec a b) i h2] at this)
    rw [Array.getElem_map, toF_mod, toF_mul,
      ← getElem!_pos (inttG Falcon512.izetas Falcon512.levels.reverse P) i (by rw [hIs]; exact hi),
      ← getElem!_pos (mulSpec a b) i h2, e]
    have : (2 : F) ^ Falcon512.levels.length = toF 512 := by decide
    rw [this]
    calc toF 512 * 1 * toF (mulSpec a b)[i]! * toF Falcon512.nInv
        = (toF 512 * toF Falcon512.nInv) * toF (mulSpec a b)[i]! := by grind
      _ = toF (mulSpec a b)[i]! := by rw [hnInv]; grind

/-! ## `verify = verifySpec` (Falcon-512) -/

theorem decodeCoeffs_length : ∀ (k : Nat) (bits : List Bool) (cs : List Int) (rest : List Bool),
    Falcon512.decodeCoeffs k bits = some (cs, rest) → cs.length = k := by
  intro k
  induction k with
  | zero => intro bits cs rest h; simp [Falcon512.decodeCoeffs] at h; rw [h.1]; rfl
  | succ k ih =>
    intro bits cs rest h
    simp only [Falcon512.decodeCoeffs] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i c r _ cs' r' hcs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, ih _ _ _ hcs]

theorem decodeSig_size (sig : List UInt8) (nonce : List UInt8) (s2 : Array Int)
    (h : Falcon512.decodeSig sig = some (nonce, s2)) : s2.size = 512 := by
  unfold Falcon512.decodeSig at h
  split at h
  · split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i s2' hs2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        unfold Falcon512.decodeS2 at hs2
        split at hs2
        · contradiction
        · rename_i cs rest hcs
          split at hs2
          · contradiction
          · split at hs2
            · contradiction
            · simp only [Option.some.injEq] at hs2
              rw [← hs2, List.size_toArray, decodeCoeffs_length _ _ _ _ hcs]; rfl
  · contradiction

/-- **The fast Falcon-512 verifier equals the specification verifier on every input.** -/
theorem verify_eq_verifySpec : Falcon512.verify = Falcon512.verifySpec := by
  funext pk msg sig
  unfold Falcon512.verify Falcon512.verifySpec Falcon512.verifyWith
  split
  · rename_i h nonce s2 hpk hsig
    rw [mulNtt_eq_mulSpec _ _ (by simp [decodeSig_size sig nonce s2 hsig])
      (by rw [Falcon512.decodePk_size pk h hpk]; rfl)]
  · rfl

end LeanSVM.NttCorrect

-- Build-time audit: every theorem in this namespace uses only the standard axioms.
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.NttCorrect.")
