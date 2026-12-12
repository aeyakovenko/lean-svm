/-
  Examples.Falcon512Refine
  Refinement of the on-chain Falcon-512 verifier's memory-level loops against the pure
  reference `LeanSVM.Falcon512` / `LeanSVM.NttCorrect` (work in progress).

  Done: `ctInner_spec` — running the program's Cooley–Tukey butterfly loop `ctInner` on any
  `SvmState` whose `u64` array (at scratch offset `base`, 512 words) holds reduced values
  produces exactly the pure butterfly formula (`LeanSVM.NttCorrect.nF` / `nG`) on every word,
  leaves all words reduced, and touches nothing else of the array. No assumptions beyond the
  region fitting in the address space and reduced inputs.

  Also done: the block and level loops. `ctBlocks_spec` (pointwise, mirrors `NttCorrect.outer`),
  `nttLevel_spec` (one level of `nttLevels` leaves memory holding `levelG nF nG zt L a`), and
  `nttLevels_spec` (all nine levels: memory holds `nttFrom zt 0 a`, which `ntt_eq_nttFrom` ties to
  `Falcon512.ntt` for the Falcon twiddle table). Frame lemmas show the twiddle table and every
  byte outside the array are untouched. Hypotheses: reduced inputs, and the twiddle table in
  memory equals `zt` (to be discharged by proving the on-chain `tables` routine).

  Inverse side (Gentleman–Sande): `gsInner_spec`/`gsInner_frame`, `gsBlocks_spec`,
  `inttLevel_spec` and `iinttLevels_spec` show memory ends up holding `inttFrom izt 0 a`, tied to
  `Falcon512.inttLevel` by `intt_levels_eq_inttFrom`. (The `n⁻¹` scaling the spec applies at the
  end is fused into the on-chain `normS1` via `N_INV`, so it belongs to that proof.)

  Pointwise product and norm: `pointwise_spec` / `pointwise_rep` (memory then holds
  `pointwiseProd fa fb`, exactly `Falcon512.mulNtt`'s middle step), and `normS1_spec`
  (the accumulator ends at its start plus `normSum (sqd s scr) i`, the sum of squared centred
  distances of `C[k] − S2[k]·n⁻¹`, with no wraparound under a stated bound).

  Table set-up: `powTable_spec`, `tables_spec` and `tables_setup` show that running `powTable`
  then `tables` from any state leaves exactly `Falcon512.zetas` / `izetas` in the `Z` / `IZ`
  regions (the `brv9`, `ψ⁻ᵉ = −ψ⁵¹²⁻ᵉ` and per-entry facts are kernel-checked), discharging the
  twiddle-table hypotheses of the NTT-level specs.

  Public-key decoding is in `Examples/Falcon512DecodeRefine.lean` (`decodePk_refines`), and
  signature decoding in `Examples/Falcon512SigRefine.lean` (`sigPhase_refines`).

  Planned (not yet done): Keccak and HashToPoint, and the final composition for the entrypoint.
-/
import Examples.Falcon512Verify
import LeanSVM.Verify.Memory
import LeanSVM.NttCorrect
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify
open Examples.Falcon512Verify

namespace Examples.Falcon512Refine

/-- Byte address of word `i` of the `u64` array at scratch offset `base`. -/
def ia (scr base : UInt64) (i : UInt64) : UInt64 := scr + (base + i * 8)

/-- Word `n` (as a natural number) of the array, read from memory. -/
def A (s : SvmState) (scr base : UInt64) (n : Nat) : Nat :=
  (s.readU64 (ia scr base (UInt64.ofNat n))).toNat

/-- The region fits in the address space. -/
def Fits (scr base : UInt64) : Prop := scr.toNat + base.toNat + 4096 ≤ 2 ^ 64

theorem ia_toNat (scr base : UInt64) (h : Fits scr base) (n : Nat) (hn : n < 512) :
    (ia scr base (UInt64.ofNat n)).toNat = scr.toNat + base.toNat + 8 * n := by
  unfold Fits at h
  have h1 : (UInt64.ofNat n).toNat = n := by
    simp; omega
  have h2 : (UInt64.ofNat n * 8).toNat = 8 * n := by
    rw [UInt64.toNat_mul, h1]; show n * (8 : UInt64).toNat % _ = _
    have : (8 : UInt64).toNat = 8 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  unfold ia
  have h3 : (base + UInt64.ofNat n * 8).toNat = base.toNat + 8 * n := by
    rw [UInt64.toNat_add, h2, Nat.mod_eq_of_lt (by have := base.toNat_lt; omega)]
  rw [UInt64.toNat_add, h3, Nat.mod_eq_of_lt (by omega)]; omega

/-- Writing word `i'` leaves every other word of the region unchanged. -/
theorem A_write (s : SvmState) (scr base : UInt64) (h : Fits scr base) (i' : Nat) (hi' : i' < 512)
    (v : UInt64) (n : Nat) (hn : n < 512) :
    A (s.writeU64 (ia scr base (UInt64.ofNat i')) v) scr base n =
      if n = i' then v.toNat else A s scr base n := by
  unfold A
  have h' := h; unfold Fits at h'
  by_cases hne : n = i'
  · subst hne
    rw [ite_eq_left rfl, SvmState.readU64_writeU64_same]
  · rw [ite_eq_right hne]
    congr 1
    apply readU64_writeU64_disjoint_span
    · rw [ia_toNat scr base h i' hi']; omega
    · rw [ia_toNat scr base h n hn]; omega
    · unfold spansDisjoint
      rw [ia_toNat scr base h i' hi', ia_toNat scr base h n hn]
      have : (8 : UInt64).toNat = 8 := rfl
      rw [this]; omega

theorem u_add_ofNat (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    a + b = UInt64.ofNat (a.toNat + b.toNat) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]; simp; omega

theorem ofNat_toNat_small (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simp; omega

/-- The two stored butterfly outputs, as naturals. -/
theorem bfly_vals (z x y : UInt64) (hz : z.toNat < 12289) (hx : x.toNat < 12289)
    (hy : y.toNat < 12289) :
    ((x + z * y % Q) % Q).toNat = (x.toNat + z.toNat * y.toNat % 12289) % 12289 ∧
    ((x + Q - z * y % Q) % Q).toNat = (x.toNat + 12289 - z.toNat * y.toNat % 12289) % 12289 := by
  have hQ : Q.toNat = 12289 := rfl
  have hzy : (z * y).toNat = z.toNat * y.toNat := by
    rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
    have : z.toNat * y.toNat < 12289 * 12289 := Nat.mul_lt_mul'' hz hy
    omega
  have ht : (z * y % Q).toNat = z.toNat * y.toNat % 12289 := by
    rw [UInt64.toNat_mod, hzy, hQ]
  have htl : (z * y % Q).toNat < 12289 := by rw [ht]; exact Nat.mod_lt _ (by decide)
  constructor
  · have hs : (x + z * y % Q).toNat = x.toNat + z.toNat * y.toNat % 12289 := by
      rw [UInt64.toNat_add, ht]; apply Nat.mod_eq_of_lt; omega
    rw [UInt64.toNat_mod, hs, hQ]
  · have hxq : (x + Q).toNat = x.toNat + 12289 := by
      rw [UInt64.toNat_add, hQ]; apply Nat.mod_eq_of_lt; omega
    have hle : (z * y % Q) ≤ x + Q := by
      rw [UInt64.le_iff_toNat_le, hxq]; omega
    rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hle, hxq, ht, hQ]

theorem ia_eq (scr base x : UInt64) : scr + (base + x * 8) = ia scr base x := rfl

set_option maxRecDepth 8000 in
theorem ctInner_spec (scr base z start len : UInt64) (hF : Fits scr base)
    (hz : z.toNat < 12289) (hse : start.toNat + 2 * len.toNat ≤ 512) :
    ∀ F (j : UInt64), len.toNat - j.toNat = F → j.toNat ≤ len.toNat →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState), (∀ n, n < 512 → A s scr base n < 12289) →
      ctInner scr base z start len j s = .ok r s' →
      (∀ n, n < 512 → A s' scr base n =
         if start.toNat + j.toNat ≤ n ∧ n < start.toNat + len.toNat then
           (A s scr base n + z.toNat * A s scr base (n + len.toNat) % 12289) % 12289
         else if start.toNat + len.toNat + j.toNat ≤ n ∧ n < start.toNat + 2 * len.toNat then
           (A s scr base (n - len.toNat) + 12289 - z.toNat * A s scr base n % 12289) % 12289
         else A s scr base n) ∧
      (∀ n, n < 512 → A s' scr base n < 12289) := by
  intro F
  induction F with
  | zero =>
    intro j hF0 hjl s r s' hinv h
    have hjge : ¬ j < len := by
      rw [UInt64.lt_iff_toNat_lt]; omega
    rw [ctInner.eq_1] at h
    simp only [hjge, ite_false] at h
    have hs : s' = s := by
      have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
      exact (SvmStep.ok.inj h2).2.symm
    subst hs
    refine ⟨fun n hn => ?_, hinv⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ F ih =>
    intro j hF0 hjl s r s' hinv h
    have hjlt : j < len := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hsj : start + j = UInt64.ofNat (start.toNat + j.toNat) :=
      u_add_ofNat _ _ (by omega)
    have hsjl : start + j + len = UInt64.ofNat (start.toNat + j.toNat + len.toNat) := by
      rw [hsj, u_add_ofNat _ _ (by rw [ofNat_toNat_small _ (by omega)]; omega),
        ofNat_toNat_small _ (by omega)]
    rw [ctInner.eq_1] at h
    simp only [hjlt, ite_true, bind, SolanaM.bind, ldw, stw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    have hjn : j.toNat < len.toNat := UInt64.lt_iff_toNat_lt.mp hjlt
    have hlt1 : start.toNat + j.toNat < 512 := by omega
    have hlt2 : start.toNat + j.toNat + len.toNat < 512 := by omega
    have hxA : (s.readU64 (ia scr base (start + j))).toNat = A s scr base (start.toNat + j.toNat) := by
      rw [hsj]; rfl
    have hyA : (s.readU64 (ia scr base (start + j + len))).toNat =
        A s scr base (start.toNat + j.toNat + len.toNat) := by
      rw [hsjl]; rfl
    have hx12 := hinv _ hlt1
    have hy12 := hinv _ hlt2
    obtain ⟨hv1, hv2⟩ := bfly_vals z (s.readU64 (ia scr base (start + j)))
      (s.readU64 (ia scr base (start + j + len))) hz (by rw [hxA]; exact hx12)
      (by rw [hyA]; exact hy12)
    rw [hxA, hyA] at hv1 hv2
    generalize hV1 : (s.readU64 (ia scr base (start + j)) +
      z * s.readU64 (ia scr base (start + j + len)) % Q) % Q = V1 at h hv1
    generalize hV2 : (s.readU64 (ia scr base (start + j)) + Q -
      z * s.readU64 (ia scr base (start + j + len)) % Q) % Q = V2 at h hv2
    rw [hsjl, hsj] at h
    generalize hs1 : (s.writeU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat))) V1).writeU64
      (ia scr base (UInt64.ofNat (start.toNat + j.toNat + len.toNat))) V2 = s1 at h
    have hA1 : ∀ n, n < 512 → A s1 scr base n =
        if n = start.toNat + j.toNat + len.toNat then V2.toNat
        else if n = start.toNat + j.toNat then V1.toNat else A s scr base n := by
      intro n hn
      rw [← hs1, A_write _ _ _ hF _ hlt2 _ _ hn, A_write _ _ _ hF _ hlt1 _ _ hn]
    have hinv1 : ∀ n, n < 512 → A s1 scr base n < 12289 := by
      intro n hn
      rw [hA1 n hn]
      split
      · rw [hv2]; exact Nat.mod_lt _ (by decide)
      · split
        · rw [hv1]; exact Nat.mod_lt _ (by decide)
        · exact hinv n hn
    obtain ⟨hform, hlt'⟩ := ih (j + 1) (by omega) (by omega) s1 r s' hinv1 h
    refine ⟨fun n hn => ?_, hlt'⟩
    rw [hform n hn, hj1]
    have hcase : n = start.toNat + j.toNat ∨ n = start.toNat + j.toNat + len.toNat ∨
        (start.toNat + j.toNat < n ∧ n < start.toNat + len.toNat) ∨
        (start.toNat + len.toNat + j.toNat < n ∧ n < start.toNat + 2 * len.toNat) ∨
        (n < start.toNat + j.toNat ∨
          (start.toNat + len.toNat ≤ n ∧ n < start.toNat + len.toNat + j.toNat) ∨
          start.toNat + 2 * len.toNat ≤ n) := by omega
    have key : ∀ m, m < 512 → m ≠ start.toNat + j.toNat → m ≠ start.toNat + j.toNat + len.toNat →
        A s1 scr base m = A s scr base m := by
      intro m hm h1 h2
      rw [hA1 m hm]
      simp only [h1, h2, ite_false]
    have k1 : A s1 scr base (start.toNat + j.toNat) = V1.toNat := by
      rw [hA1 _ hlt1]; simp only [show ¬(start.toNat + j.toNat = start.toNat + j.toNat + len.toNat)
        by omega, ite_false, ite_true]
    have k2 : A s1 scr base (start.toNat + j.toNat + len.toNat) = V2.toNat := by
      rw [hA1 _ hlt2]; simp only [ite_true]
    by_cases c1 : start.toNat + (j.toNat + 1) ≤ n ∧ n < start.toNat + len.toNat <;>
    by_cases c2 : start.toNat + len.toNat + (j.toNat + 1) ≤ n ∧ n < start.toNat + 2 * len.toNat <;>
    by_cases d1 : start.toNat + j.toNat ≤ n ∧ n < start.toNat + len.toNat <;>
    by_cases d2 : start.toNat + len.toNat + j.toNat ≤ n ∧ n < start.toNat + 2 * len.toNat <;>
    simp only [c1, c2, d1, d2, and_self, and_true, ↓reduceIte] <;>
    first | (exfalso; omega) | skip
    · rw [key n hn (by omega) (by omega),
        key (n + len.toNat) (by omega) (by omega) (by omega)]
    · rw [key (n - len.toNat) (by omega) (by omega) (by omega), key n hn (by omega) (by omega)]
    · obtain rfl : n = start.toNat + j.toNat := by omega
      rw [ite_eq_right (by omega), k1, hv1]
    · obtain rfl : n = start.toNat + j.toNat + len.toNat := by omega
      rw [ite_eq_right (by omega), k2, hv2]
      simp only [show start.toNat + j.toNat + len.toNat - len.toNat = start.toNat + j.toNat by omega]
    · exact key n hn (by omega) (by omega)

set_option maxRecDepth 8000 in
/-- Bytes outside the 4096-byte array region are untouched by `ctInner`. -/
theorem ctInner_frame (scr base z start len : UInt64) (hF : Fits scr base)
    (hse : start.toNat + 2 * len.toNat ≤ 512) :
    ∀ F (j : UInt64), len.toNat - j.toNat = F → j.toNat ≤ len.toNat →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      ctInner scr base z start len j s = .ok r s' →
      ∀ x : UInt64, ¬ inSpan (scr + base) 4096 x → s'.mem x = s.mem x := by
  intro F
  induction F with
  | zero =>
    intro j hF0 hjl s r s' h x hx
    have hjge : ¬ j < len := by
      rw [UInt64.lt_iff_toNat_lt]; omega
    rw [ctInner.eq_1] at h
    simp only [hjge, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    rw [(SvmStep.ok.inj h2).2.symm]
  | succ F ih =>
    intro j hF0 hjl s r s' h x hx
    have hjlt : j < len := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hsj : start + j = UInt64.ofNat (start.toNat + j.toNat) :=
      u_add_ofNat _ _ (by omega)
    have hsjl : start + j + len = UInt64.ofNat (start.toNat + j.toNat + len.toNat) := by
      rw [hsj, u_add_ofNat _ _ (by rw [ofNat_toNat_small _ (by omega)]; omega),
        ofNat_toNat_small _ (by omega)]
    rw [ctInner.eq_1] at h
    simp only [hjlt, ite_true, bind, SolanaM.bind, ldw, stw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    have hjn : j.toNat < len.toNat := UInt64.lt_iff_toNat_lt.mp hjlt
    have hlt1 : start.toNat + j.toNat < 512 := by omega
    have hlt2 : start.toNat + j.toNat + len.toNat < 512 := by omega
    rw [hsjl, hsj] at h
    generalize hV1 : (s.readU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat))) +
      z * s.readU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat + len.toNat))) % Q) % Q = V1 at h
    generalize hV2 : (s.readU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat))) + Q -
      z * s.readU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat + len.toNat))) % Q) % Q = V2 at h
    generalize hs1 : (s.writeU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat))) V1).writeU64
      (ia scr base (UInt64.ofNat (start.toNat + j.toNat + len.toNat))) V2 = s1 at h
    have ih' := ih (j + 1) (by omega) (by omega) s1 r s' h x hx
    rw [ih', ← hs1]
    have hF' := hF; unfold Fits at hF'
    have hx' : ¬ inSpan (scr + base) 4096 x := hx
    have hsb : (scr + base).toNat = scr.toNat + base.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; have := base.toNat_lt; omega
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hxo : ∀ i, i < 512 → ¬ inSpan (ia scr base (UInt64.ofNat i)) 8 x := by
      intro i hi hin
      apply hx'
      unfold inSpan at hin ⊢
      rw [ia_toNat scr base hF i hi, h8] at hin
      rw [hsb]
      have : (4096 : UInt64).toNat = 4096 := rfl
      rw [this]; omega
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [ia_toNat scr base hF _ hlt2]; omega) (hxo _ hlt2),
      mem_writeU64_outside_span _ _ _ _ (by rw [ia_toNat scr base hF _ hlt1]; omega) (hxo _ hlt1)]


theorem u_mul_ofNat (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) :
    a * b = UInt64.ofNat (a.toNat * b.toNat) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]; simp; omega

/-- Words of a second array region are unchanged when only bytes of a disjoint region change. -/
theorem A_frame (s s' : SvmState) (scr base base' : UInt64) (hF : Fits scr base)
    (hF' : Fits scr base')
    (hD : base.toNat + 4096 ≤ base'.toNat ∨ base'.toNat + 4096 ≤ base.toNat)
    (hfr : ∀ x : UInt64, ¬ inSpan (scr + base) 4096 x → s'.mem x = s.mem x)
    (k : Nat) (hk : k < 512) : A s' scr base' k = A s scr base' k := by
  unfold A
  have hF1 := hF; have hF2 := hF'; unfold Fits at hF1 hF2
  have hsb : (scr + base).toNat = scr.toNat + base.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; have := base.toNat_lt; omega
  have hk8 := ia_toNat scr base' hF' k hk
  congr 1
  apply readU64_eq_of_memEqRange (by rw [hk8]; omega)
  apply memEqRange_of_memEqOutside_span (wBase := scr + base) (wLen := 4096)
  · exact fun x hx => hfr x hx
  · unfold spansDisjoint
    rw [hsb, hk8]
    have h1 : (4096 : UInt64).toNat = 4096 := rfl
    have h2 : (8 : UInt64).toNat = 8 := rfl
    rw [h1, h2]; omega

set_option maxRecDepth 8000 in
theorem ctBlocks_spec (scr base len nb : UInt64) (hF : Fits scr base) (hFz : Fits scr Z_OFF)
    (hD : base.toNat + 4096 ≤ Z_OFF.toNat ∨ Z_OFF.toNat + 4096 ≤ base.toNat)
    (hL : 0 < len.toNat) (hnb : nb.toNat * (2 * len.toNat) ≤ 512) :
    ∀ F (blk : UInt64), nb.toNat - blk.toNat = F → blk.toNat ≤ nb.toNat →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      (∀ n, n < 512 → A s scr base n < 12289) → (∀ k, k < 512 → A s scr Z_OFF k < 12289) →
      ctBlocks scr base len nb blk s = .ok r s' →
      (∀ b j, blk.toNat ≤ b → b < nb.toNat → j < len.toNat →
        A s' scr base (b * 2 * len.toNat + j) =
          (A s scr base (b * 2 * len.toNat + j) +
            A s scr Z_OFF (nb.toNat + b) * A s scr base (b * 2 * len.toNat + j + len.toNat) % 12289)
            % 12289 ∧
        A s' scr base (b * 2 * len.toNat + len.toNat + j) =
          (A s scr base (b * 2 * len.toNat + j) + 12289 -
            A s scr Z_OFF (nb.toNat + b) * A s scr base (b * 2 * len.toNat + len.toNat + j) % 12289)
            % 12289) ∧
      (∀ k, k < 512 → (k < blk.toNat * (2 * len.toNat) ∨ nb.toNat * (2 * len.toNat) ≤ k) →
        A s' scr base k = A s scr base k) ∧
      (∀ n, n < 512 → A s' scr base n < 12289) ∧
      (∀ k, k < 512 → A s' scr Z_OFF k = A s scr Z_OFF k) := by
  intro F
  induction F with
  | zero =>
    intro blk hF0 hbl s r s' hinv hz h
    have hbge : ¬ blk < nb := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [ctBlocks.eq_1] at h
    simp only [hbge, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs
    exact ⟨fun b j h1 h2 _ => by omega, fun _ _ _ => rfl, hinv, fun _ _ => rfl⟩
  | succ F ih =>
    intro blk hF0 hbl s r s' hinv hz h
    have hblt : blk < nb := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hb : blk.toNat < nb.toNat := UInt64.lt_iff_toNat_lt.mp hblt
    have hnb' : nb.toNat ≤ 256 := by
      have : nb.toNat * 2 ≤ nb.toNat * (2 * len.toNat) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hb1 : (blk.toNat + 1) * (2 * len.toNat) ≤ nb.toNat * (2 * len.toNat) :=
      Nat.mul_le_mul_right _ hb
    have hb2 : (blk.toNat + 1) * (2 * len.toNat) = blk.toNat * (2 * len.toNat) + 2 * len.toNat :=
      Nat.succ_mul _ _
    have hb3 : blk.toNat * 2 * len.toNat = blk.toNat * (2 * len.toNat) := Nat.mul_assoc _ _ _
    have hbj1 : (blk + 1).toNat = blk.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hnbb : nb + blk = UInt64.ofNat (nb.toNat + blk.toNat) := u_add_ofNat _ _ (by omega)
    have hzA : (s.readU64 (ia scr Z_OFF (nb + blk))).toNat =
        A s scr Z_OFF (nb.toNat + blk.toNat) := by rw [hnbb]; rfl
    have hz1 : (s.readU64 (ia scr Z_OFF (nb + blk))).toNat < 12289 := by
      rw [hzA]; exact hz _ (by omega)
    have e1 : (blk * 2).toNat = blk.toNat * 2 := by
      rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    have e2 : (blk * 2 * len).toNat = blk.toNat * 2 * len.toNat := by
      rw [UInt64.toNat_mul, e1, Nat.mod_eq_of_lt (by omega)]
    have hse : (blk * 2 * len).toNat + 2 * len.toNat ≤ 512 := by omega
    rw [ctBlocks.eq_1] at h
    simp only [hblt, ite_true, bind, SolanaM.bind, ldw, loadU64, rawLoadU64, ia_eq] at h
    rcases hc : ctInner scr base (s.readU64 (ia scr Z_OFF (nb + blk))) (blk * 2 * len) len 0 s
      with ⟨a, s1⟩ | ⟨c, s1⟩
    · rw [hc] at h
      simp only at h
      have h0 : (0 : UInt64).toNat = 0 := rfl
      obtain ⟨hform, hlt1⟩ := ctInner_spec scr base _ (blk * 2 * len) len hF hz1 hse
        _ 0 rfl (by omega) s a s1 hinv hc
      have hfr := ctInner_frame scr base _ (blk * 2 * len) len hF hse _ 0 rfl (by omega) s a s1 hc
      have hZ1 : ∀ k, k < 512 → A s1 scr Z_OFF k = A s scr Z_OFF k :=
        fun k hk => A_frame s s1 scr base Z_OFF hF hFz hD hfr k hk
      obtain ⟨hI1, hI2, hI3, hI4⟩ := ih (blk + 1) (by omega) (by omega) s1 r s' hlt1
        (fun k hk => by rw [hZ1 k hk]; exact hz k hk) h
      simp only [h0, Nat.add_zero] at hform
      rw [hbj1] at hI1 hI2
      simp only [e2] at hform
      rw [hzA] at hform
      have hfree : ∀ n, n < 512 → (n < blk.toNat * (2 * len.toNat) ∨
          blk.toNat * (2 * len.toNat) + 2 * len.toNat ≤ n) → A s1 scr base n = A s scr base n := by
        intro n hn hc'
        rw [hform n hn, ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨fun b' j hb1' hb2' hj => ?_, fun k hk hk2 => ?_, hI3, fun k hk => ?_⟩
      · rcases Nat.eq_or_lt_of_le hb1' with rfl | hgt
        · refine ⟨?_, ?_⟩
          · rw [hI2 _ (by omega) (Or.inl (by omega)), hform _ (by omega),
              ite_eq_left ⟨by omega, by omega⟩]
          · rw [hI2 _ (by omega) (Or.inl (by omega)), hform _ (by omega),
              ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
              show blk.toNat * 2 * len.toNat + len.toNat + j - len.toNat
                = blk.toNat * 2 * len.toNat + j by omega]
        · have hge : (blk.toNat + 1) * (2 * len.toNat) ≤ b' * (2 * len.toNat) :=
            Nat.mul_le_mul_right _ hgt
          have hb'1 : (b' + 1) * (2 * len.toNat) ≤ nb.toNat * (2 * len.toNat) :=
            Nat.mul_le_mul_right _ hb2'
          have hb'2 : (b' + 1) * (2 * len.toNat) = b' * (2 * len.toNat) + 2 * len.toNat :=
            Nat.succ_mul _ _
          have hb'3 : b' * 2 * len.toNat = b' * (2 * len.toNat) := Nat.mul_assoc _ _ _
          obtain ⟨i1, i2⟩ := hI1 b' j (by omega) hb2' hj
          rw [hZ1 _ (by omega), hfree (b' * 2 * len.toNat + j) (by omega) (Or.inr (by omega)),
            hfree (b' * 2 * len.toNat + j + len.toNat) (by omega) (Or.inr (by omega))] at i1
          rw [hZ1 _ (by omega), hfree (b' * 2 * len.toNat + j) (by omega) (Or.inr (by omega)),
            hfree (b' * 2 * len.toNat + len.toNat + j) (by omega) (Or.inr (by omega))] at i2
          exact ⟨i1, i2⟩
      · rw [hI2 k hk (by omega)]
        exact hfree k hk (by omega)
      · rw [hI4 k hk, hZ1 k hk]
    · rw [hc] at h
      simp only at h
      cases h

/-- The two stored Gentleman-Sande butterfly outputs, as naturals. -/
theorem gs_vals (z x y : UInt64) (hz : z.toNat < 12289) (hx : x.toNat < 12289)
    (hy : y.toNat < 12289) :
    ((x + y) % Q).toNat = (x.toNat + y.toNat) % 12289 ∧
    ((z * ((x + Q - y) % Q)) % Q).toNat =
      z.toNat * ((x.toNat + 12289 - y.toNat) % 12289) % 12289 := by
  have hQ : Q.toNat = 12289 := rfl
  constructor
  · have hs : (x + y).toNat = x.toNat + y.toNat := by
      rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt; omega
    rw [UInt64.toNat_mod, hs, hQ]
  · have hxq : (x + Q).toNat = x.toNat + 12289 := by
      rw [UInt64.toNat_add, hQ]; apply Nat.mod_eq_of_lt; omega
    have hle : y ≤ x + Q := by rw [UInt64.le_iff_toNat_le, hxq]; omega
    have hd : ((x + Q - y) % Q).toNat = (x.toNat + 12289 - y.toNat) % 12289 := by
      rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hle, hxq, hQ]
    have hdl : ((x + Q - y) % Q).toNat < 12289 := by rw [hd]; exact Nat.mod_lt _ (by decide)
    have hzy : (z * ((x + Q - y) % Q)).toNat = z.toNat * ((x + Q - y) % Q).toNat := by
      rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
      have : z.toNat * ((x + Q - y) % Q).toNat < 12289 * 12289 := Nat.mul_lt_mul'' hz hdl
      omega
    rw [UInt64.toNat_mod, hzy, hd, hQ]

set_option maxRecDepth 8000 in
theorem gsInner_spec (scr base z start len : UInt64) (hF : Fits scr base)
    (hz : z.toNat < 12289) (hse : start.toNat + 2 * len.toNat ≤ 512) :
    ∀ F (j : UInt64), len.toNat - j.toNat = F → j.toNat ≤ len.toNat →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState), (∀ n, n < 512 → A s scr base n < 12289) →
      gsInner scr base z start len j s = .ok r s' →
      (∀ n, n < 512 → A s' scr base n =
         if start.toNat + j.toNat ≤ n ∧ n < start.toNat + len.toNat then
           (A s scr base n + A s scr base (n + len.toNat)) % 12289
         else if start.toNat + len.toNat + j.toNat ≤ n ∧ n < start.toNat + 2 * len.toNat then
           z.toNat * ((A s scr base (n - len.toNat) + 12289 - A s scr base n) % 12289) % 12289
         else A s scr base n) ∧
      (∀ n, n < 512 → A s' scr base n < 12289) := by
  intro F
  induction F with
  | zero =>
    intro j hF0 hjl s r s' hinv h
    have hjge : ¬ j < len := by
      rw [UInt64.lt_iff_toNat_lt]; omega
    rw [gsInner.eq_1] at h
    simp only [hjge, ite_false] at h
    have hs : s' = s := by
      have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
      exact (SvmStep.ok.inj h2).2.symm
    subst hs
    refine ⟨fun n hn => ?_, hinv⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ F ih =>
    intro j hF0 hjl s r s' hinv h
    have hjlt : j < len := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hsj : start + j = UInt64.ofNat (start.toNat + j.toNat) :=
      u_add_ofNat _ _ (by omega)
    have hsjl : start + j + len = UInt64.ofNat (start.toNat + j.toNat + len.toNat) := by
      rw [hsj, u_add_ofNat _ _ (by rw [ofNat_toNat_small _ (by omega)]; omega),
        ofNat_toNat_small _ (by omega)]
    rw [gsInner.eq_1] at h
    simp only [hjlt, ite_true, bind, SolanaM.bind, ldw, stw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    have hjn : j.toNat < len.toNat := UInt64.lt_iff_toNat_lt.mp hjlt
    have hlt1 : start.toNat + j.toNat < 512 := by omega
    have hlt2 : start.toNat + j.toNat + len.toNat < 512 := by omega
    have hxA : (s.readU64 (ia scr base (start + j))).toNat = A s scr base (start.toNat + j.toNat) := by
      rw [hsj]; rfl
    have hyA : (s.readU64 (ia scr base (start + j + len))).toNat =
        A s scr base (start.toNat + j.toNat + len.toNat) := by
      rw [hsjl]; rfl
    have hx12 := hinv _ hlt1
    have hy12 := hinv _ hlt2
    obtain ⟨hv1, hv2⟩ := gs_vals z (s.readU64 (ia scr base (start + j)))
      (s.readU64 (ia scr base (start + j + len))) hz (by rw [hxA]; exact hx12)
      (by rw [hyA]; exact hy12)
    rw [hxA, hyA] at hv1 hv2
    generalize hV1 : (s.readU64 (ia scr base (start + j)) +
      s.readU64 (ia scr base (start + j + len))) % Q = V1 at h hv1
    generalize hV2 : z * ((s.readU64 (ia scr base (start + j)) + Q -
      s.readU64 (ia scr base (start + j + len))) % Q) % Q = V2 at h hv2
    rw [hsjl, hsj] at h
    generalize hs1 : (s.writeU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat))) V1).writeU64
      (ia scr base (UInt64.ofNat (start.toNat + j.toNat + len.toNat))) V2 = s1 at h
    have hA1 : ∀ n, n < 512 → A s1 scr base n =
        if n = start.toNat + j.toNat + len.toNat then V2.toNat
        else if n = start.toNat + j.toNat then V1.toNat else A s scr base n := by
      intro n hn
      rw [← hs1, A_write _ _ _ hF _ hlt2 _ _ hn, A_write _ _ _ hF _ hlt1 _ _ hn]
    have hinv1 : ∀ n, n < 512 → A s1 scr base n < 12289 := by
      intro n hn
      rw [hA1 n hn]
      split
      · rw [hv2]; exact Nat.mod_lt _ (by decide)
      · split
        · rw [hv1]; exact Nat.mod_lt _ (by decide)
        · exact hinv n hn
    obtain ⟨hform, hlt'⟩ := ih (j + 1) (by omega) (by omega) s1 r s' hinv1 h
    refine ⟨fun n hn => ?_, hlt'⟩
    rw [hform n hn, hj1]
    have hcase : n = start.toNat + j.toNat ∨ n = start.toNat + j.toNat + len.toNat ∨
        (start.toNat + j.toNat < n ∧ n < start.toNat + len.toNat) ∨
        (start.toNat + len.toNat + j.toNat < n ∧ n < start.toNat + 2 * len.toNat) ∨
        (n < start.toNat + j.toNat ∨
          (start.toNat + len.toNat ≤ n ∧ n < start.toNat + len.toNat + j.toNat) ∨
          start.toNat + 2 * len.toNat ≤ n) := by omega
    have key : ∀ m, m < 512 → m ≠ start.toNat + j.toNat → m ≠ start.toNat + j.toNat + len.toNat →
        A s1 scr base m = A s scr base m := by
      intro m hm h1 h2
      rw [hA1 m hm]
      simp only [h1, h2, ite_false]
    have k1 : A s1 scr base (start.toNat + j.toNat) = V1.toNat := by
      rw [hA1 _ hlt1]; simp only [show ¬(start.toNat + j.toNat = start.toNat + j.toNat + len.toNat)
        by omega, ite_false, ite_true]
    have k2 : A s1 scr base (start.toNat + j.toNat + len.toNat) = V2.toNat := by
      rw [hA1 _ hlt2]; simp only [ite_true]
    by_cases c1 : start.toNat + (j.toNat + 1) ≤ n ∧ n < start.toNat + len.toNat <;>
    by_cases c2 : start.toNat + len.toNat + (j.toNat + 1) ≤ n ∧ n < start.toNat + 2 * len.toNat <;>
    by_cases d1 : start.toNat + j.toNat ≤ n ∧ n < start.toNat + len.toNat <;>
    by_cases d2 : start.toNat + len.toNat + j.toNat ≤ n ∧ n < start.toNat + 2 * len.toNat <;>
    simp only [c1, c2, d1, d2, and_self, and_true, ↓reduceIte] <;>
    first | (exfalso; omega) | skip
    · rw [key n hn (by omega) (by omega),
        key (n + len.toNat) (by omega) (by omega) (by omega)]
    · rw [key (n - len.toNat) (by omega) (by omega) (by omega), key n hn (by omega) (by omega)]
    · obtain rfl : n = start.toNat + j.toNat := by omega
      rw [ite_eq_right (by omega), k1, hv1]
    · obtain rfl : n = start.toNat + j.toNat + len.toNat := by omega
      rw [ite_eq_right (by omega), k2, hv2]
      simp only [show start.toNat + j.toNat + len.toNat - len.toNat = start.toNat + j.toNat by omega]
    · exact key n hn (by omega) (by omega)

set_option maxRecDepth 8000 in
/-- Bytes outside the 4096-byte array region are untouched by `gsInner`. -/
theorem gsInner_frame (scr base z start len : UInt64) (hF : Fits scr base)
    (hse : start.toNat + 2 * len.toNat ≤ 512) :
    ∀ F (j : UInt64), len.toNat - j.toNat = F → j.toNat ≤ len.toNat →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      gsInner scr base z start len j s = .ok r s' →
      ∀ x : UInt64, ¬ inSpan (scr + base) 4096 x → s'.mem x = s.mem x := by
  intro F
  induction F with
  | zero =>
    intro j hF0 hjl s r s' h x hx
    have hjge : ¬ j < len := by
      rw [UInt64.lt_iff_toNat_lt]; omega
    rw [gsInner.eq_1] at h
    simp only [hjge, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    rw [(SvmStep.ok.inj h2).2.symm]
  | succ F ih =>
    intro j hF0 hjl s r s' h x hx
    have hjlt : j < len := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hsj : start + j = UInt64.ofNat (start.toNat + j.toNat) :=
      u_add_ofNat _ _ (by omega)
    have hsjl : start + j + len = UInt64.ofNat (start.toNat + j.toNat + len.toNat) := by
      rw [hsj, u_add_ofNat _ _ (by rw [ofNat_toNat_small _ (by omega)]; omega),
        ofNat_toNat_small _ (by omega)]
    rw [gsInner.eq_1] at h
    simp only [hjlt, ite_true, bind, SolanaM.bind, ldw, stw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    have hjn : j.toNat < len.toNat := UInt64.lt_iff_toNat_lt.mp hjlt
    have hlt1 : start.toNat + j.toNat < 512 := by omega
    have hlt2 : start.toNat + j.toNat + len.toNat < 512 := by omega
    rw [hsjl, hsj] at h
    generalize hV1 : (s.readU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat))) +
      s.readU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat + len.toNat)))) % Q = V1 at h
    generalize hV2 : z * ((s.readU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat))) + Q -
      s.readU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat + len.toNat)))) % Q) % Q = V2 at h
    generalize hs1 : (s.writeU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat))) V1).writeU64
      (ia scr base (UInt64.ofNat (start.toNat + j.toNat + len.toNat))) V2 = s1 at h
    have ih' := ih (j + 1) (by omega) (by omega) s1 r s' h x hx
    rw [ih', ← hs1]
    have hF' := hF; unfold Fits at hF'
    have hx' : ¬ inSpan (scr + base) 4096 x := hx
    have hsb : (scr + base).toNat = scr.toNat + base.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; have := base.toNat_lt; omega
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hxo : ∀ i, i < 512 → ¬ inSpan (ia scr base (UInt64.ofNat i)) 8 x := by
      intro i hi hin
      apply hx'
      unfold inSpan at hin ⊢
      rw [ia_toNat scr base hF i hi, h8] at hin
      rw [hsb]
      have : (4096 : UInt64).toNat = 4096 := rfl
      rw [this]; omega
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [ia_toNat scr base hF _ hlt2]; omega) (hxo _ hlt2),
      mem_writeU64_outside_span _ _ _ _ (by rw [ia_toNat scr base hF _ hlt1]; omega) (hxo _ hlt1)]


set_option maxRecDepth 8000 in
theorem gsBlocks_spec (scr base len nb : UInt64) (hF : Fits scr base) (hFz : Fits scr IZ_OFF)
    (hD : base.toNat + 4096 ≤ IZ_OFF.toNat ∨ IZ_OFF.toNat + 4096 ≤ base.toNat)
    (hL : 0 < len.toNat) (hnb : nb.toNat * (2 * len.toNat) ≤ 512) :
    ∀ F (blk : UInt64), nb.toNat - blk.toNat = F → blk.toNat ≤ nb.toNat →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      (∀ n, n < 512 → A s scr base n < 12289) → (∀ k, k < 512 → A s scr IZ_OFF k < 12289) →
      gsBlocks scr base len nb blk s = .ok r s' →
      (∀ b j, blk.toNat ≤ b → b < nb.toNat → j < len.toNat →
        A s' scr base (b * 2 * len.toNat + j) =
          (A s scr base (b * 2 * len.toNat + j) +
            A s scr base (b * 2 * len.toNat + j + len.toNat)) % 12289 ∧
        A s' scr base (b * 2 * len.toNat + len.toNat + j) =
          A s scr IZ_OFF (nb.toNat + b) *
            ((A s scr base (b * 2 * len.toNat + j) + 12289 -
              A s scr base (b * 2 * len.toNat + len.toNat + j)) % 12289) % 12289) ∧
      (∀ k, k < 512 → (k < blk.toNat * (2 * len.toNat) ∨ nb.toNat * (2 * len.toNat) ≤ k) →
        A s' scr base k = A s scr base k) ∧
      (∀ n, n < 512 → A s' scr base n < 12289) ∧
      (∀ k, k < 512 → A s' scr IZ_OFF k = A s scr IZ_OFF k) := by
  intro F
  induction F with
  | zero =>
    intro blk hF0 hbl s r s' hinv hz h
    have hbge : ¬ blk < nb := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [gsBlocks.eq_1] at h
    simp only [hbge, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs
    exact ⟨fun b j h1 h2 _ => by omega, fun _ _ _ => rfl, hinv, fun _ _ => rfl⟩
  | succ F ih =>
    intro blk hF0 hbl s r s' hinv hz h
    have hblt : blk < nb := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hb : blk.toNat < nb.toNat := UInt64.lt_iff_toNat_lt.mp hblt
    have hnb' : nb.toNat ≤ 256 := by
      have : nb.toNat * 2 ≤ nb.toNat * (2 * len.toNat) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hb1 : (blk.toNat + 1) * (2 * len.toNat) ≤ nb.toNat * (2 * len.toNat) :=
      Nat.mul_le_mul_right _ hb
    have hb2 : (blk.toNat + 1) * (2 * len.toNat) = blk.toNat * (2 * len.toNat) + 2 * len.toNat :=
      Nat.succ_mul _ _
    have hb3 : blk.toNat * 2 * len.toNat = blk.toNat * (2 * len.toNat) := Nat.mul_assoc _ _ _
    have hbj1 : (blk + 1).toNat = blk.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hnbb : nb + blk = UInt64.ofNat (nb.toNat + blk.toNat) := u_add_ofNat _ _ (by omega)
    have hzA : (s.readU64 (ia scr IZ_OFF (nb + blk))).toNat =
        A s scr IZ_OFF (nb.toNat + blk.toNat) := by rw [hnbb]; rfl
    have hz1 : (s.readU64 (ia scr IZ_OFF (nb + blk))).toNat < 12289 := by
      rw [hzA]; exact hz _ (by omega)
    have e1 : (blk * 2).toNat = blk.toNat * 2 := by
      rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    have e2 : (blk * 2 * len).toNat = blk.toNat * 2 * len.toNat := by
      rw [UInt64.toNat_mul, e1, Nat.mod_eq_of_lt (by omega)]
    have hse : (blk * 2 * len).toNat + 2 * len.toNat ≤ 512 := by omega
    rw [gsBlocks.eq_1] at h
    simp only [hblt, ite_true, bind, SolanaM.bind, ldw, loadU64, rawLoadU64, ia_eq] at h
    rcases hc : gsInner scr base (s.readU64 (ia scr IZ_OFF (nb + blk))) (blk * 2 * len) len 0 s
      with ⟨a, s1⟩ | ⟨c, s1⟩
    · rw [hc] at h
      simp only at h
      have h0 : (0 : UInt64).toNat = 0 := rfl
      obtain ⟨hform, hlt1⟩ := gsInner_spec scr base _ (blk * 2 * len) len hF hz1 hse
        _ 0 rfl (by omega) s a s1 hinv hc
      have hfr := gsInner_frame scr base _ (blk * 2 * len) len hF hse _ 0 rfl (by omega) s a s1 hc
      have hZ1 : ∀ k, k < 512 → A s1 scr IZ_OFF k = A s scr IZ_OFF k :=
        fun k hk => A_frame s s1 scr base IZ_OFF hF hFz hD hfr k hk
      obtain ⟨hI1, hI2, hI3, hI4⟩ := ih (blk + 1) (by omega) (by omega) s1 r s' hlt1
        (fun k hk => by rw [hZ1 k hk]; exact hz k hk) h
      simp only [h0, Nat.add_zero] at hform
      rw [hbj1] at hI1 hI2
      simp only [e2] at hform
      rw [hzA] at hform
      have hfree : ∀ n, n < 512 → (n < blk.toNat * (2 * len.toNat) ∨
          blk.toNat * (2 * len.toNat) + 2 * len.toNat ≤ n) → A s1 scr base n = A s scr base n := by
        intro n hn hc'
        rw [hform n hn, ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨fun b' j hb1' hb2' hj => ?_, fun k hk hk2 => ?_, hI3, fun k hk => ?_⟩
      · rcases Nat.eq_or_lt_of_le hb1' with rfl | hgt
        · refine ⟨?_, ?_⟩
          · rw [hI2 _ (by omega) (Or.inl (by omega)), hform _ (by omega),
              ite_eq_left ⟨by omega, by omega⟩]
          · rw [hI2 _ (by omega) (Or.inl (by omega)), hform _ (by omega),
              ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
              show blk.toNat * 2 * len.toNat + len.toNat + j - len.toNat
                = blk.toNat * 2 * len.toNat + j by omega]
        · have hge : (blk.toNat + 1) * (2 * len.toNat) ≤ b' * (2 * len.toNat) :=
            Nat.mul_le_mul_right _ hgt
          have hb'1 : (b' + 1) * (2 * len.toNat) ≤ nb.toNat * (2 * len.toNat) :=
            Nat.mul_le_mul_right _ hb2'
          have hb'2 : (b' + 1) * (2 * len.toNat) = b' * (2 * len.toNat) + 2 * len.toNat :=
            Nat.succ_mul _ _
          have hb'3 : b' * 2 * len.toNat = b' * (2 * len.toNat) := Nat.mul_assoc _ _ _
          obtain ⟨i1, i2⟩ := hI1 b' j (by omega) hb2' hj
          rw [hfree (b' * 2 * len.toNat + j) (by omega) (Or.inr (by omega)),
            hfree (b' * 2 * len.toNat + j + len.toNat) (by omega) (Or.inr (by omega))] at i1
          rw [hZ1 _ (by omega), hfree (b' * 2 * len.toNat + j) (by omega) (Or.inr (by omega)),
            hfree (b' * 2 * len.toNat + len.toNat + j) (by omega) (Or.inr (by omega))] at i2
          exact ⟨i1, i2⟩
      · rw [hI2 k hk (by omega)]
        exact hfree k hk (by omega)
      · rw [hI4 k hk, hZ1 k hk]
    · rw [hc] at h
      simp only at h
      cases h

/-- Memory holds the array `a` (512 words) at scratch offset `base`. -/
def Rep (s : SvmState) (scr base : UInt64) (a : Array Nat) : Prop :=
  a.size = 512 ∧ ∀ n, n < 512 → A s scr base n = a[n]!

open LeanSVM.NttCorrect in
/-- The pure forward NTT from level `m` onward (levels `m, m+1, …, 8`). -/
def nttFrom (zt : Array Nat) (m : Nat) (a : Array Nat) : Array Nat :=
  (List.range' m (9 - m)).foldl (fun a i => levelG nF nG zt (256 >>> i) a) a

open LeanSVM.NttCorrect in
theorem nttFrom_succ (zt : Array Nat) (m : Nat) (hm : m < 9) (a : Array Nat) :
    nttFrom zt m a = nttFrom zt (m + 1) (levelG nF nG zt (256 >>> m) a) := by
  unfold nttFrom
  rw [show 9 - m = (9 - (m + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

theorem nttFrom_nine (zt : Array Nat) (a : Array Nat) : nttFrom zt 9 a = a := by
  simp [nttFrom]

theorem shift_facts : ∀ m, m < 9 →
    (256 >>> UInt64.ofNat m).toNat = 256 >>> m ∧ (1 <<< UInt64.ofNat m).toNat = 1 <<< m ∧
    (256 >>> m) ∈ Falcon512.levels ∧ Falcon512.n / (2 * (256 >>> m)) = 1 <<< m ∧
    (1 <<< m) * (2 * (256 >>> m)) = 512 := by decide

theorem lvl_ofNat (lvl : UInt64) : lvl = UInt64.ofNat lvl.toNat := by
  apply UInt64.toNat_inj.mp; simp

open LeanSVM.NttCorrect in
set_option maxRecDepth 8000 in
theorem nttLevel_spec (scr base : UInt64) (hF : Fits scr base) (hFz : Fits scr Z_OFF)
    (hD : base.toNat + 4096 ≤ Z_OFF.toNat ∨ Z_OFF.toNat + 4096 ≤ base.toNat)
    (zt : Array Nat) (m : Nat) (hm : m < 9)
    (s : SvmState) (r : Unit) (s' : SvmState) (a : Array Nat)
    (hrep : Rep s scr base a) (hinv : ∀ n, n < 512 → A s scr base n < 12289)
    (hzrep : ∀ k, k < 512 → A s scr Z_OFF k = zt[k]!)
    (hzt : ∀ k, k < 512 → zt[k]! < 12289)
    (h : ctBlocks scr base (256 >>> UInt64.ofNat m) (1 <<< UInt64.ofNat m) 0 s = .ok r s') :
    Rep s' scr base (levelG nF nG zt (256 >>> m) a) ∧ (∀ n, n < 512 → A s' scr base n < 12289) ∧
      (∀ k, k < 512 → A s' scr Z_OFF k = A s scr Z_OFF k) := by
  obtain ⟨e1, e2, hlev, hnq, hprod⟩ := shift_facts m hm
  generalize hLd : 256 >>> m = L at *
  generalize hNd : 1 <<< m = N at *
  have hnqf : N = Falcon512.n / (2 * L) := hnq.symm
  clear hnq
  have h0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨hL0, _⟩ := levels_facts _ hlev
  obtain ⟨hI1, hI2, hI3, hI4⟩ := ctBlocks_spec scr base (256 >>> UInt64.ofNat m)
    (1 <<< UInt64.ofNat m) hF hFz hD (by rw [e1]; exact hL0) (by rw [e1, e2]; omega) _ 0 rfl
    (by omega) s r s' hinv (fun k hk => by rw [hzrep k hk]; exact hzt k hk) h
  rw [e1, e2] at hI1 hI2
  obtain ⟨hsz, hv⟩ := levelG_get nF nG zt L hlev a hrep.1
  refine ⟨⟨hsz, fun n hn => ?_⟩, hI3, hI4⟩
  obtain ⟨blk, j, hj, hij, hle⟩ := decomp L n hL0
  have hblk : blk < N := by
    have : blk * (2 * L) < N * (2 * L) := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hv' := hv blk j (by rw [← hnqf]; exact hblk) hj
  rw [← hnqf] at hv'
  have hN : N ≤ 256 := by
    have : N * 2 ≤ N * (2 * L) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hz : A s scr Z_OFF (N + blk) = zt[N + blk]! := hzrep _ (by omega)
  have hr : ∀ i, i < 512 → A s scr base i = a[i]! := hrep.2
  obtain ⟨o1, o2⟩ := hI1 blk j (by omega) hblk hj
  have hbl : blk * (2 * L) + 2 * L ≤ 512 := by
    have : (blk + 1) * (2 * L) ≤ N * (2 * L) := Nat.mul_le_mul_right _ hblk
    rw [Nat.succ_mul] at this; omega
  have hb3 : blk * 2 * L = blk * (2 * L) := Nat.mul_assoc _ _ _
  rw [hz, hr _ (by omega), hr _ (by omega)] at o1
  rw [hz, hr _ (by omega), hr _ (by omega)] at o2
  rcases hij with rfl | rfl
  · rw [o1, show blk * 2 * L + j + L = blk * 2 * L + L + j by omega, (hv'.1)]; rfl
  · rw [o2, (hv'.2)]; rfl

theorem ofNat_succ (m : Nat) (_h : m < 2 ^ 64 - 1) : UInt64.ofNat m + 1 = UInt64.ofNat (m + 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add]; simp

open LeanSVM.NttCorrect in
set_option maxRecDepth 8000 in
theorem nttLevels_spec (scr base : UInt64) (hF : Fits scr base) (hFz : Fits scr Z_OFF)
    (hD : base.toNat + 4096 ≤ Z_OFF.toNat ∨ Z_OFF.toNat + 4096 ≤ base.toNat)
    (zt : Array Nat) (hzt : ∀ k, k < 512 → zt[k]! < 12289) :
    ∀ F (m : Nat), 9 - m = F → m ≤ 9 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState) (a : Array Nat),
      Rep s scr base a → (∀ n, n < 512 → A s scr base n < 12289) →
      (∀ k, k < 512 → A s scr Z_OFF k = zt[k]!) →
      nttLevels scr base (UInt64.ofNat m) s = .ok r s' →
      Rep s' scr base (nttFrom zt m a) ∧ (∀ n, n < 512 → A s' scr base n < 12289) ∧
      (∀ k, k < 512 → A s' scr Z_OFF k = A s scr Z_OFF k) := by
  intro F
  induction F with
  | zero =>
    intro m hF0 hm9 s r s' a hrep hinv hz h
    have hm : m = 9 := by omega
    subst hm
    rw [nttLevels.eq_1] at h
    simp only [show ¬ (UInt64.ofNat 9 < 9) by decide, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs
    rw [nttFrom_nine]
    exact ⟨hrep, hinv, fun _ _ => rfl⟩
  | succ F ih =>
    intro m hF0 hm9 s r s' a hrep hinv hz h
    have hm : m < 9 := by omega
    have hlt : UInt64.ofNat m < 9 := by
      rw [UInt64.lt_iff_toNat_lt, ofNat_toNat_small _ (by omega)]; exact hm
    rw [nttLevels.eq_1] at h
    simp only [hlt, ite_true, bind, SolanaM.bind] at h
    rcases hc : ctBlocks scr base (256 >>> UInt64.ofNat m) (1 <<< UInt64.ofNat m) 0 s
      with ⟨a1, s1⟩ | ⟨c, s1⟩
    · rw [hc] at h
      simp only at h
      rw [ofNat_succ m (by omega)] at h
      obtain ⟨hr1, hi1, hz1⟩ := nttLevel_spec scr base hF hFz hD zt m hm s a1 s1 a hrep hinv hz hzt hc
      obtain ⟨hr2, hi2, hz2⟩ := ih (m + 1) (by omega) (by omega) s1 r s' _ hr1 hi1
        (fun k hk => by rw [hz1 k hk]; exact hz k hk) h
      rw [nttFrom_succ zt m hm]
      exact ⟨hr2, hi2, fun k hk => by rw [hz2 k hk, hz1 k hk]⟩
    · rw [hc] at h
      simp only at h
      cases h

theorem ntt_eq_nttFrom (a : Array Nat) : Falcon512.ntt a = nttFrom Falcon512.zetas 0 a := by
  unfold Falcon512.ntt nttFrom
  have hl : Falcon512.levels = (List.range' 0 (9 - 0)).map (fun i => 256 >>> i) := by decide
  rw [hl, List.foldl_map]
  simp only [LeanSVM.NttCorrect.falcon_nttLevel]


open LeanSVM.NttCorrect in
/-- The pure inverse NTT butterflies (no final scaling) from level `m` onward (`1 <<< m` …). -/
def inttFrom (zt : Array Nat) (m : Nat) (a : Array Nat) : Array Nat :=
  (List.range' m (9 - m)).foldl (fun a i => levelG iF iG zt (1 <<< i) a) a

open LeanSVM.NttCorrect in
theorem inttFrom_succ (zt : Array Nat) (m : Nat) (hm : m < 9) (a : Array Nat) :
    inttFrom zt m a = inttFrom zt (m + 1) (levelG iF iG zt (1 <<< m) a) := by
  unfold inttFrom
  rw [show 9 - m = (9 - (m + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

theorem inttFrom_nine (zt : Array Nat) (a : Array Nat) : inttFrom zt 9 a = a := by
  simp [inttFrom]

theorem ishift_facts : ∀ m, m < 9 →
    (1 <<< UInt64.ofNat m).toNat = 1 <<< m ∧ (256 >>> UInt64.ofNat m).toNat = 256 >>> m ∧
    (1 <<< m) ∈ Falcon512.levels ∧ Falcon512.n / (2 * (1 <<< m)) = 256 >>> m ∧
    (256 >>> m) * (2 * (1 <<< m)) = 512 := by decide

open LeanSVM.NttCorrect in
set_option maxRecDepth 8000 in
theorem inttLevel_spec (scr base : UInt64) (hF : Fits scr base) (hFz : Fits scr IZ_OFF)
    (hD : base.toNat + 4096 ≤ IZ_OFF.toNat ∨ IZ_OFF.toNat + 4096 ≤ base.toNat)
    (zt : Array Nat) (m : Nat) (hm : m < 9)
    (s : SvmState) (r : Unit) (s' : SvmState) (a : Array Nat)
    (hrep : Rep s scr base a) (hinv : ∀ n, n < 512 → A s scr base n < 12289)
    (hzrep : ∀ k, k < 512 → A s scr IZ_OFF k = zt[k]!)
    (hzt : ∀ k, k < 512 → zt[k]! < 12289)
    (h : gsBlocks scr base (1 <<< UInt64.ofNat m) (256 >>> UInt64.ofNat m) 0 s = .ok r s') :
    Rep s' scr base (levelG iF iG zt (1 <<< m) a) ∧ (∀ n, n < 512 → A s' scr base n < 12289) ∧
      (∀ k, k < 512 → A s' scr IZ_OFF k = A s scr IZ_OFF k) := by
  obtain ⟨e1, e2, hlev, hnq, hprod⟩ := ishift_facts m hm
  generalize hLd : 1 <<< m = L at *
  generalize hNd : 256 >>> m = N at *
  have hnqf : N = Falcon512.n / (2 * L) := hnq.symm
  clear hnq
  have h0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨hL0, _⟩ := levels_facts _ hlev
  obtain ⟨hI1, hI2, hI3, hI4⟩ := gsBlocks_spec scr base (1 <<< UInt64.ofNat m)
    (256 >>> UInt64.ofNat m) hF hFz hD (by rw [e1]; exact hL0) (by rw [e1, e2]; omega) _ 0 rfl
    (by omega) s r s' hinv (fun k hk => by rw [hzrep k hk]; exact hzt k hk) h
  rw [e1, e2] at hI1 hI2
  obtain ⟨hsz, hv⟩ := levelG_get iF iG zt L hlev a hrep.1
  refine ⟨⟨hsz, fun n hn => ?_⟩, hI3, hI4⟩
  obtain ⟨blk, j, hj, hij, hle⟩ := decomp L n hL0
  have hblk : blk < N := by
    have : blk * (2 * L) < N * (2 * L) := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hv' := hv blk j (by rw [← hnqf]; exact hblk) hj
  rw [← hnqf] at hv'
  have hN : N ≤ 256 := by
    have : N * 2 ≤ N * (2 * L) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hz : A s scr IZ_OFF (N + blk) = zt[N + blk]! := hzrep _ (by omega)
  have hr : ∀ i, i < 512 → A s scr base i = a[i]! := hrep.2
  obtain ⟨o1, o2⟩ := hI1 blk j (by omega) hblk hj
  have hbl : blk * (2 * L) + 2 * L ≤ 512 := by
    have : (blk + 1) * (2 * L) ≤ N * (2 * L) := Nat.mul_le_mul_right _ hblk
    rw [Nat.succ_mul] at this; omega
  have hb3 : blk * 2 * L = blk * (2 * L) := Nat.mul_assoc _ _ _
  rw [hr _ (by omega), hr _ (by omega)] at o1
  rw [hz, hr _ (by omega), hr _ (by omega)] at o2
  rcases hij with rfl | rfl
  · rw [o1, show blk * 2 * L + j + L = blk * 2 * L + L + j by omega, (hv'.1)]; rfl
  · rw [o2, (hv'.2)]; rfl
open LeanSVM.NttCorrect in
set_option maxRecDepth 8000 in
theorem iinttLevels_spec (scr base : UInt64) (hF : Fits scr base) (hFz : Fits scr IZ_OFF)
    (hD : base.toNat + 4096 ≤ IZ_OFF.toNat ∨ IZ_OFF.toNat + 4096 ≤ base.toNat)
    (zt : Array Nat) (hzt : ∀ k, k < 512 → zt[k]! < 12289) :
    ∀ F (m : Nat), 9 - m = F → m ≤ 9 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState) (a : Array Nat),
      Rep s scr base a → (∀ n, n < 512 → A s scr base n < 12289) →
      (∀ k, k < 512 → A s scr IZ_OFF k = zt[k]!) →
      inttLevels scr base (UInt64.ofNat m) s = .ok r s' →
      Rep s' scr base (inttFrom zt m a) ∧ (∀ n, n < 512 → A s' scr base n < 12289) ∧
      (∀ k, k < 512 → A s' scr IZ_OFF k = A s scr IZ_OFF k) := by
  intro F
  induction F with
  | zero =>
    intro m hF0 hm9 s r s' a hrep hinv hz h
    have hm : m = 9 := by omega
    subst hm
    rw [inttLevels.eq_1] at h
    simp only [show ¬ (UInt64.ofNat 9 < 9) by decide, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs
    rw [inttFrom_nine]
    exact ⟨hrep, hinv, fun _ _ => rfl⟩
  | succ F ih =>
    intro m hF0 hm9 s r s' a hrep hinv hz h
    have hm : m < 9 := by omega
    have hlt : UInt64.ofNat m < 9 := by
      rw [UInt64.lt_iff_toNat_lt, ofNat_toNat_small _ (by omega)]; exact hm
    rw [inttLevels.eq_1] at h
    simp only [hlt, ite_true, bind, SolanaM.bind] at h
    rcases hc : gsBlocks scr base (1 <<< UInt64.ofNat m) (256 >>> UInt64.ofNat m) 0 s
      with ⟨a1, s1⟩ | ⟨c, s1⟩
    · rw [hc] at h
      simp only at h
      rw [ofNat_succ m (by omega)] at h
      obtain ⟨hr1, hi1, hz1⟩ := inttLevel_spec scr base hF hFz hD zt m hm s a1 s1 a hrep hinv hz hzt hc
      obtain ⟨hr2, hi2, hz2⟩ := ih (m + 1) (by omega) (by omega) s1 r s' _ hr1 hi1
        (fun k hk => by rw [hz1 k hk]; exact hz k hk) h
      rw [inttFrom_succ zt m hm]
      exact ⟨hr2, hi2, fun k hk => by rw [hz2 k hk, hz1 k hk]⟩
    · rw [hc] at h
      simp only at h
      cases h

theorem intt_levels_eq_inttFrom (a : Array Nat) :
    Falcon512.levels.reverse.foldl (fun a len => Falcon512.inttLevel len a) a =
      inttFrom Falcon512.izetas 0 a := by
  unfold inttFrom
  have hl : Falcon512.levels.reverse = (List.range' 0 (9 - 0)).map (fun i => 1 <<< i) := by decide
  rw [hl, List.foldl_map]
  simp only [LeanSVM.NttCorrect.falcon_inttLevel]

/-- A single word write inside the region changes no byte outside it. -/
theorem write_frame (s : SvmState) (scr base : UInt64) (hF : Fits scr base) (i : Nat) (hi : i < 512)
    (v : UInt64) : ∀ x : UInt64, ¬ inSpan (scr + base) 4096 x →
      (s.writeU64 (ia scr base (UInt64.ofNat i)) v).mem x = s.mem x := by
  intro x hx
  have hF' := hF; unfold Fits at hF'
  have hsb : (scr + base).toNat = scr.toNat + base.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; have := base.toNat_lt; omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  apply mem_writeU64_outside_span _ _ _ _ (by rw [ia_toNat scr base hF _ hi]; omega)
  intro hin
  apply hx
  unfold inSpan at hin ⊢
  rw [ia_toNat scr base hF i hi, h8] at hin
  rw [hsb]
  have : (4096 : UInt64).toNat = 4096 := rfl
  rw [this]; omega

set_option maxRecDepth 8000 in
theorem pointwise_spec (scr : UInt64) (hF1 : Fits scr S2_OFF) (hF2 : Fits scr H_OFF) :
    ∀ F (i : UInt64), 512 - i.toNat = F → i.toNat ≤ 512 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      (∀ n, n < 512 → A s scr S2_OFF n < 12289) → (∀ n, n < 512 → A s scr H_OFF n < 12289) →
      pointwise scr i s = .ok r s' →
      (∀ n, n < 512 → A s' scr S2_OFF n =
        if i.toNat ≤ n then A s scr S2_OFF n * A s scr H_OFF n % 12289 else A s scr S2_OFF n) ∧
      (∀ n, n < 512 → A s' scr S2_OFF n < 12289) ∧
      (∀ n, n < 512 → A s' scr H_OFF n = A s scr H_OFF n) := by
  have hD : S2_OFF.toNat + 4096 ≤ H_OFF.toNat ∨ H_OFF.toNat + 4096 ≤ S2_OFF.toNat := by
    right; decide
  intro F
  induction F with
  | zero =>
    intro i hF0 hi s r s' hs hh h
    have hige : ¬ i < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    rw [pointwise.eq_1] at h
    simp only [hige, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs' : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs'
    exact ⟨fun n hn => by rw [ite_eq_right (by omega)], hs, fun _ _ => rfl⟩
  | succ F ih =>
    intro i hF0 hi s r s' hs hh h
    have hilt : i < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    have hi512 : i.toNat < 512 := by
      have := UInt64.lt_iff_toNat_lt.mp hilt; exact this
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [pointwise.eq_1] at h
    simp only [hilt, ite_true, bind, SolanaM.bind, ldw, stw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    have ha : (s.readU64 (ia scr S2_OFF i)).toNat = A s scr S2_OFF i.toNat := by
      unfold A; rw [← lvl_ofNat i]
    have hb : (s.readU64 (ia scr H_OFF i)).toNat = A s scr H_OFF i.toNat := by
      unfold A; rw [← lvl_ofNat i]
    have hw : ia scr S2_OFF i = ia scr S2_OFF (UInt64.ofNat i.toNat) := by
      rw [← lvl_ofNat i]
    have hQ : Q.toNat = 12289 := rfl
    have hv : ((s.readU64 (ia scr S2_OFF i) * s.readU64 (ia scr H_OFF i)) % Q).toNat =
        A s scr S2_OFF i.toNat * A s scr H_OFF i.toNat % 12289 := by
      have hlt1 := hs _ hi512
      have hlt2 := hh _ hi512
      have hm : (s.readU64 (ia scr S2_OFF i) * s.readU64 (ia scr H_OFF i)).toNat =
          A s scr S2_OFF i.toNat * A s scr H_OFF i.toNat := by
        rw [UInt64.toNat_mul, ha, hb]; apply Nat.mod_eq_of_lt
        have : A s scr S2_OFF i.toNat * A s scr H_OFF i.toNat < 12289 * 12289 :=
          Nat.mul_lt_mul'' hlt1 hlt2
        omega
      rw [UInt64.toNat_mod, hm, hQ]
    generalize (s.readU64 (ia scr S2_OFF i) * s.readU64 (ia scr H_OFF i)) % Q = V at h hv
    rw [hw] at h
    generalize hs1 : s.writeU64 (ia scr S2_OFF (UInt64.ofNat i.toNat)) V = s1 at h
    have hA1 : ∀ n, n < 512 → A s1 scr S2_OFF n =
        if n = i.toNat then V.toNat else A s scr S2_OFF n := by
      intro n hn; rw [← hs1]; exact A_write _ _ _ hF1 _ hi512 _ _ hn
    have hfr : ∀ x : UInt64, ¬ inSpan (scr + S2_OFF) 4096 x → s1.mem x = s.mem x := by
      intro x hx; rw [← hs1]; exact write_frame s scr S2_OFF hF1 _ hi512 _ x hx
    have hH1 : ∀ n, n < 512 → A s1 scr H_OFF n = A s scr H_OFF n :=
      fun n hn => A_frame s s1 scr S2_OFF H_OFF hF1 hF2 hD hfr n hn
    have hs1inv : ∀ n, n < 512 → A s1 scr S2_OFF n < 12289 := by
      intro n hn; rw [hA1 n hn]; split
      · rw [hv]; exact Nat.mod_lt _ (by decide)
      · exact hs n hn
    obtain ⟨hform, hlt', hHfr⟩ := ih (i + 1) (by omega) (by omega) s1 r s' hs1inv
      (fun n hn => by rw [hH1 n hn]; exact hh n hn) h
    refine ⟨fun n hn => ?_, hlt', fun n hn => by rw [hHfr n hn, hH1 n hn]⟩
    rw [hform n hn, hi1, hA1 n hn, hH1 n hn]
    by_cases c1 : i.toNat + 1 ≤ n
    · rw [ite_eq_left c1, ite_eq_left (show i.toNat ≤ n by omega),
        ite_eq_right (show ¬ n = i.toNat by omega)]
    · by_cases c2 : n = i.toNat
      · subst c2
        rw [ite_eq_right c1, ite_eq_left rfl, ite_eq_left (Nat.le_refl _), hv]
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (show ¬ i.toNat ≤ n by omega)]

/-- The pure pointwise product of two NTT-domain arrays (as in `Falcon512.mulNtt`). -/
def pointwiseProd (fa fb : Array Nat) : Array Nat :=
  (List.range Falcon512.n).toArray.map fun i => fa[i]! * fb[i]! % Falcon512.q

theorem pointwiseProd_size (fa fb : Array Nat) : (pointwiseProd fa fb).size = 512 := by
  simp [pointwiseProd, Falcon512.n]

theorem pointwiseProd_get (fa fb : Array Nat) (n : Nat) (hn : n < 512) :
    (pointwiseProd fa fb)[n]! = fa[n]! * fb[n]! % 12289 := by
  have h1 : n < (pointwiseProd fa fb).size := by rw [pointwiseProd_size]; exact hn
  rw [getElem!_pos (pointwiseProd fa fb) n h1]
  simp [pointwiseProd, Falcon512.q, Falcon512.n]

theorem pointwise_rep (scr : UInt64) (hF1 : Fits scr S2_OFF) (hF2 : Fits scr H_OFF)
    (s : SvmState) (r : Unit) (s' : SvmState) (fa fb : Array Nat)
    (hA : Rep s scr S2_OFF fa) (hB : Rep s scr H_OFF fb)
    (hAi : ∀ n, n < 512 → A s scr S2_OFF n < 12289) (hBi : ∀ n, n < 512 → A s scr H_OFF n < 12289)
    (h : pointwise scr 0 s = .ok r s') :
    Rep s' scr S2_OFF (pointwiseProd fa fb) ∧ Rep s' scr H_OFF fb ∧
      (∀ n, n < 512 → A s' scr S2_OFF n < 12289) := by
  obtain ⟨hform, hlt, hH⟩ := pointwise_spec scr hF1 hF2 _ 0 rfl (by simp) s r s' hAi hBi h
  have h0 : (0 : UInt64).toNat = 0 := rfl
  refine ⟨⟨pointwiseProd_size _ _, fun n hn => ?_⟩, ⟨hB.1, fun n hn => ?_⟩, hlt⟩
  · rw [hform n hn, h0, ite_eq_left (Nat.zero_le _), hA.2 n hn, hB.2 n hn,
      pointwiseProd_get _ _ n hn]
  · rw [hH n hn, hB.2 n hn]

/-- `∑_{k = i}^{511} f k`. -/
def normSum (f : Nat → Nat) (i : Nat) : Nat := ((List.range' i (512 - i)).map f).sum

theorem normSum_succ (f : Nat → Nat) (i : Nat) (hi : i < 512) :
    normSum f i = f i + normSum f (i + 1) := by
  unfold normSum
  rw [show 512 - i = (512 - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons]

theorem normSum_nil (f : Nat → Nat) : normSum f 512 = 0 := by simp [normSum]

theorem normSum_congr (f g : Nat → Nat) (i : Nat) (h : ∀ k, k < 512 → f k = g k) :
    normSum f i = normSum g i := by
  unfold normSum
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range'] at hk
  exact h k (by omega)

/-- Squared centred distance of word `k` of `C` and the `n⁻¹`-scaled word `k` of `S2`. -/
def sqd (s : SvmState) (scr : UInt64) (k : Nat) : Nat :=
  let d := (A s scr C_OFF k + 12289 - A s scr S2_OFF k * 12265 % 12289) % 12289
  let a := if d > 6144 then 12289 - d else d
  a * a

/-- Address of the `‖s₁‖²` accumulator. -/
def accAddr (scr : UInt64) : UInt64 := scr + (META_OFF + M_ACC)

set_option maxRecDepth 8000 in
/-- Writing the accumulator leaves the array words alone. -/
theorem A_acc_write (s : SvmState) (scr base : UInt64) (hF : Fits scr base)
    (hm : scr.toNat + 21504 + 32 + 8 ≤ 2 ^ 64)
    (hd : base.toNat + 4096 ≤ 21536 ∨ 21544 ≤ base.toNat) (v : UInt64) (n : Nat) (hn : n < 512) :
    A (s.writeU64 (accAddr scr) v) scr base n = A s scr base n := by
  unfold A
  have hF' := hF; unfold Fits at hF'
  have hk8 := ia_toNat scr base hF n hn
  have hacc : (accAddr scr).toNat = scr.toNat + 21536 := by
    unfold accAddr
    have : (META_OFF + M_ACC).toNat = 21536 := rfl
    rw [UInt64.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
  have key : (s.writeU64 (accAddr scr) v).readU64 (ia scr base (UInt64.ofNat n)) =
      s.readU64 (ia scr base (UInt64.ofNat n)) := by
    apply readU64_writeU64_disjoint_span
    · rw [hacc]; omega
    · rw [hk8]; omega
    · unfold spansDisjoint
      rw [hacc, hk8]
      have h2 : (8 : UInt64).toNat = 8 := rfl
      rw [h2]; omega
  rw [key]

theorem sqd_congr (s s1 : SvmState) (scr : UInt64)
    (h1 : ∀ n, n < 512 → A s1 scr S2_OFF n = A s scr S2_OFF n)
    (h2 : ∀ n, n < 512 → A s1 scr C_OFF n = A s scr C_OFF n) :
    ∀ k, k < 512 → sqd s1 scr k = sqd s scr k := by
  intro k hk; unfold sqd; rw [h1 k hk, h2 k hk]

set_option maxRecDepth 8000 in
theorem normS1_spec (scr : UInt64) (hF1 : Fits scr S2_OFF) (hF3 : Fits scr C_OFF)
    (hm : scr.toNat + 21504 + 32 + 8 ≤ 2 ^ 64) :
    ∀ F (i : UInt64), 512 - i.toNat = F → i.toNat ≤ 512 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      (∀ n, n < 512 → A s scr S2_OFF n < 12289) → (∀ n, n < 512 → A s scr C_OFF n < 12289) →
      (s.readU64 (accAddr scr)).toNat + normSum (sqd s scr) i.toNat < 2 ^ 64 →
      normS1 scr i s = .ok r s' →
      (s'.readU64 (accAddr scr)).toNat =
        (s.readU64 (accAddr scr)).toNat + normSum (sqd s scr) i.toNat := by
  intro F
  induction F with
  | zero =>
    intro i hF0 hi s r s' hs hc hnw h
    have hige : ¬ i < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    rw [normS1.eq_1] at h
    simp only [hige, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs' : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs'
    have : i.toNat = 512 := by omega
    rw [this, normSum_nil]; rfl
  | succ F ih =>
    intro i hF0 hi s r s' hs hc hnw h
    have hilt : i < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    have hi512 : i.toNat < 512 := UInt64.lt_iff_toNat_lt.mp hilt
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [normS1.eq_1] at h
    simp only [hilt, ite_true, bind, SolanaM.bind, ldw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    have hSA : (s.readU64 (ia scr S2_OFF i)).toNat = A s scr S2_OFF i.toNat := by
      unfold A; rw [← lvl_ofNat i]
    have hCA : (s.readU64 (ia scr C_OFF i)).toNat = A s scr C_OFF i.toNat := by
      unfold A; rw [← lvl_ofNat i]
    have hQ : Q.toNat = 12289 := rfl
    have hNI : N_INV.toNat = 12265 := rfl
    have ht := hs _ hi512
    have hcc := hc _ hi512
    -- the centred distance
    have hd : ((s.readU64 (ia scr C_OFF i) + Q - s.readU64 (ia scr S2_OFF i) * N_INV % Q) % Q).toNat =
        (A s scr C_OFF i.toNat + 12289 - A s scr S2_OFF i.toNat * 12265 % 12289) % 12289 := by
      have hm1 : (s.readU64 (ia scr S2_OFF i) * N_INV).toNat = A s scr S2_OFF i.toNat * 12265 := by
        rw [UInt64.toNat_mul, hSA, hNI]; apply Nat.mod_eq_of_lt; omega
      have hm2 : (s.readU64 (ia scr S2_OFF i) * N_INV % Q).toNat =
          A s scr S2_OFF i.toNat * 12265 % 12289 := by
        rw [UInt64.toNat_mod, hm1, hQ]
      have hxq : (s.readU64 (ia scr C_OFF i) + Q).toNat = A s scr C_OFF i.toNat + 12289 := by
        rw [UInt64.toNat_add, hQ, hCA]; apply Nat.mod_eq_of_lt; omega
      have hle : (s.readU64 (ia scr S2_OFF i) * N_INV % Q) ≤ s.readU64 (ia scr C_OFF i) + Q := by
        rw [UInt64.le_iff_toNat_le, hxq, hm2]
        have := Nat.mod_lt (A s scr S2_OFF i.toNat * 12265) (show 12289 > 0 by decide)
        omega
      rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hle, hxq, hm2, hQ]
    generalize hdd : (s.readU64 (ia scr C_OFF i) + Q - s.readU64 (ia scr S2_OFF i) * N_INV % Q) % Q = d
      at h hd
    have hdl : d.toNat < 12289 := by rw [hd]; exact Nat.mod_lt _ (by decide)
    have ha : (if d > 6144 then Q - d else d).toNat =
        (if d.toNat > 6144 then 12289 - d.toNat else d.toNat) := by
      by_cases hg : d.toNat > 6144
      · have hg' : d > 6144 := by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; exact hg
        rw [ite_eq_left hg', ite_eq_left hg]
        have hle : d ≤ Q := by rw [UInt64.le_iff_toNat_le, hQ]; omega
        rw [UInt64.toNat_sub_of_le _ _ hle, hQ]
      · have hg' : ¬ d > 6144 := by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; exact hg
        rw [ite_eq_right hg', ite_eq_right hg]
    generalize haa : (if d > 6144 then Q - d else d) = a at h ha
    have hal : a.toNat ≤ 6144 := by rw [ha]; split <;> omega
    have hsq : (a * a).toNat = a.toNat * a.toNat := by
      rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
      have : a.toNat * a.toNat ≤ 6144 * 6144 := Nat.mul_le_mul hal hal
      omega
    have hsqd : sqd s scr i.toNat = a.toNat * a.toNat := by
      unfold sqd; simp only []; rw [ha, hd]
    have hnw1 := hnw
    rw [normSum_succ _ _ hi512, hsqd] at hnw1
    have hV : (s.readU64 (accAddr scr) + a * a).toNat =
        (s.readU64 (accAddr scr)).toNat + a.toNat * a.toNat := by
      rw [UInt64.toNat_add, hsq]; apply Nat.mod_eq_of_lt; omega
    have hacc : scr + (META_OFF + M_ACC) = accAddr scr := rfl
    rw [hacc] at h
    generalize hVV : s.readU64 (accAddr scr) + a * a = V at h hV
    generalize hs1 : s.writeU64 (accAddr scr) V = s1 at h
    have hd1 : 4096 + 4096 ≤ 21536 ∨ 21544 ≤ 4096 := Or.inl (by decide)
    have hS1 : ∀ n, n < 512 → A s1 scr S2_OFF n = A s scr S2_OFF n := by
      intro n hn; rw [← hs1]
      exact A_acc_write s scr S2_OFF hF1 hm (Or.inl (by decide)) V n hn
    have hC1 : ∀ n, n < 512 → A s1 scr C_OFF n = A s scr C_OFF n := by
      intro n hn; rw [← hs1]
      exact A_acc_write s scr C_OFF hF3 hm (Or.inl (by decide)) V n hn
    have hr1 : (s1.readU64 (accAddr scr)).toNat = V.toNat := by
      rw [← hs1]; unfold accAddr
      rw [SvmState.readU64_writeU64_same]
    have hcong : normSum (sqd s1 scr) (i.toNat + 1) = normSum (sqd s scr) (i.toNat + 1) :=
      normSum_congr _ _ _ (sqd_congr s s1 scr hS1 hC1)
    have := ih (i + 1) (by omega) (by omega) s1 r s'
      (fun n hn => by rw [hS1 n hn]; exact hs n hn)
      (fun n hn => by rw [hC1 n hn]; exact hc n hn)
      (by rw [hr1, hV, hi1, hcong]; omega) h
    rw [this, hr1, hV, hi1, hcong, normSum_succ _ _ hi512, hsqd]
    omega

set_option maxRecDepth 8000 in
theorem powTable_spec (scr : UInt64) (hF : Fits scr P_OFF) :
    ∀ F (k cur : UInt64), 512 - k.toNat = F → k.toNat ≤ 512 →
    cur.toNat = Falcon512.psi ^ k.toNat % Falcon512.q →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      powTable scr k cur s = .ok r s' →
      ∀ n, n < 512 → A s' scr P_OFF n =
        if k.toNat ≤ n then Falcon512.psi ^ n % Falcon512.q else A s scr P_OFF n := by
  intro F
  induction F with
  | zero =>
    intro k cur hF0 hk hcur s r s' h n hn
    have hkge : ¬ k < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    rw [powTable.eq_1] at h
    simp only [hkge, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs
    rw [ite_eq_right (by omega)]
  | succ F ih =>
    intro k cur hF0 hk hcur s r s' h n hn
    have hklt : k < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    have hk512 : k.toNat < 512 := UInt64.lt_iff_toNat_lt.mp hklt
    have hk1 : (k + 1).toNat = k.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [powTable.eq_1] at h
    simp only [hklt, ite_true, bind, SolanaM.bind, stw, storeU64, rawStoreU64, ia_eq] at h
    have hw : ia scr P_OFF k = ia scr P_OFF (UInt64.ofNat k.toNat) := by rw [← lvl_ofNat k]
    rw [hw] at h
    generalize hs1 : s.writeU64 (ia scr P_OFF (UInt64.ofNat k.toNat)) cur = s1 at h
    have hA1 : ∀ n, n < 512 → A s1 scr P_OFF n = if n = k.toNat then cur.toNat else A s scr P_OFF n := by
      intro n hn; rw [← hs1]; exact A_write _ _ _ hF _ hk512 _ _ hn
    have hcl : cur.toNat < 12289 := by rw [hcur]; exact Nat.mod_lt _ (by decide)
    have hnext : (cur * PSI % Q).toNat = Falcon512.psi ^ (k.toNat + 1) % Falcon512.q := by
      have hm : (cur * PSI).toNat = cur.toNat * 10302 := by
        rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
        have : cur.toNat * 10302 < 12289 * 10302 := Nat.mul_lt_mul_of_pos_right hcl (by decide)
        have h64 : (PSI).toNat = 10302 := rfl
        rw [h64]; omega
      rw [UInt64.toNat_mod, hm, hcur]
      show _ % 12289 = _
      simp only [Falcon512.psi, Falcon512.q, Nat.pow_succ, Nat.mul_mod, Nat.mod_mod]
    have := ih (k + 1) (cur * PSI % Q) (by omega) (by omega) (by rw [hk1]; exact hnext) s1 r s' h n hn
    rw [this, hk1, hA1 n hn]
    by_cases c1 : k.toNat + 1 ≤ n
    · rw [ite_eq_left c1, ite_eq_left (show k.toNat ≤ n by omega)]
    · rw [ite_eq_right c1]
      by_cases c2 : n = k.toNat
      · subst c2; rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl _), hcur]
      · rw [ite_eq_right c2, ite_eq_right (show ¬ k.toNat ≤ n by omega)]

theorem brv_facts : ∀ k, k < 512 →
    (brv9 (UInt64.ofNat k)).toNat = Falcon512.brv9 k ∧ Falcon512.brv9 k < 512 := by
  decide +kernel

theorem inv_fact : ∀ e, e < 512 →
    (if e = 0 then 1 else 12289 - Falcon512.psi ^ (512 - e) % 12289) =
      Falcon512.psiInv ^ e % Falcon512.q := by
  decide +kernel

theorem zetas_get (k : Nat) (hk : k < 512) :
    Falcon512.zetas[k]! = Falcon512.psi ^ Falcon512.brv9 k % Falcon512.q := by
  have h1 : k < Falcon512.zetas.size := by simp [Falcon512.zetas, Falcon512.n]; exact hk
  rw [getElem!_pos Falcon512.zetas k h1]
  simp [Falcon512.zetas]

theorem izetas_get (k : Nat) (hk : k < 512) :
    Falcon512.izetas[k]! = Falcon512.psiInv ^ Falcon512.brv9 k % Falcon512.q := by
  have h1 : k < Falcon512.izetas.size := by simp [Falcon512.izetas, Falcon512.n]; exact hk
  rw [getElem!_pos Falcon512.izetas k h1]
  simp [Falcon512.izetas]

set_option maxRecDepth 8000 in
theorem tables_spec (scr : UInt64) (hP : Fits scr P_OFF) (hZ : Fits scr Z_OFF)
    (hI : Fits scr IZ_OFF) :
    ∀ F (k : UInt64), 512 - k.toNat = F → k.toNat ≤ 512 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      (∀ j, j < 512 → A s scr P_OFF j = Falcon512.psi ^ j % Falcon512.q) →
      tables scr k s = .ok r s' →
      (∀ n, n < 512 → A s' scr Z_OFF n =
        if k.toNat ≤ n then Falcon512.zetas[n]! else A s scr Z_OFF n) ∧
      (∀ n, n < 512 → A s' scr IZ_OFF n =
        if k.toNat ≤ n then Falcon512.izetas[n]! else A s scr IZ_OFF n) ∧
      (∀ n, n < 512 → A s' scr P_OFF n = A s scr P_OFF n) := by
  have hDPZ : P_OFF.toNat + 4096 ≤ Z_OFF.toNat ∨ Z_OFF.toNat + 4096 ≤ P_OFF.toNat := by
    right; decide
  have hDPI : P_OFF.toNat + 4096 ≤ IZ_OFF.toNat ∨ IZ_OFF.toNat + 4096 ≤ P_OFF.toNat := by
    right; decide
  have hDZI : Z_OFF.toNat + 4096 ≤ IZ_OFF.toNat ∨ IZ_OFF.toNat + 4096 ≤ Z_OFF.toNat := by
    left; decide
  have hDIZ : IZ_OFF.toNat + 4096 ≤ Z_OFF.toNat ∨ Z_OFF.toNat + 4096 ≤ IZ_OFF.toNat := by
    right; decide
  have hDZP : Z_OFF.toNat + 4096 ≤ P_OFF.toNat ∨ P_OFF.toNat + 4096 ≤ Z_OFF.toNat := by
    left; decide
  have hDIP : IZ_OFF.toNat + 4096 ≤ P_OFF.toNat ∨ P_OFF.toNat + 4096 ≤ IZ_OFF.toNat := by
    left; decide
  intro F
  induction F with
  | zero =>
    intro k hF0 hk s r s' hPs h
    have hkge : ¬ k < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    rw [tables.eq_1] at h
    simp only [hkge, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs
    exact ⟨fun n hn => by rw [ite_eq_right (by omega)], fun n hn => by rw [ite_eq_right (by omega)],
      fun _ _ => rfl⟩
  | succ F ih =>
    intro k hF0 hk s r s' hPs h
    have hklt : k < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    have hk512 : k.toNat < 512 := UInt64.lt_iff_toNat_lt.mp hklt
    have hk1 : (k + 1).toNat = k.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hbk := brv_facts k.toNat hk512
    rw [← lvl_ofNat k] at hbk
    rw [tables.eq_1] at h
    simp only [hklt, ite_true, bind, SolanaM.bind, ldw, stw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    have hwZ : ia scr Z_OFF k = ia scr Z_OFF (UInt64.ofNat k.toNat) := by rw [← lvl_ofNat k]
    have hwI : ia scr IZ_OFF k = ia scr IZ_OFF (UInt64.ofNat k.toNat) := by rw [← lvl_ofNat k]
    generalize he : brv9 k = e at h hbk
    have hel : e.toNat < 512 := by rw [hbk.1]; exact hbk.2
    have hzval : (s.readU64 (ia scr P_OFF e)).toNat = Falcon512.zetas[k.toNat]! := by
      have : (s.readU64 (ia scr P_OFF e)).toNat = A s scr P_OFF e.toNat := by
        unfold A; rw [← lvl_ofNat e]
      rw [this, hPs _ hel, hbk.1, zetas_get _ hk512]
    generalize hzv : s.readU64 (ia scr P_OFF e) = zv at h hzval
    rw [hwZ] at h
    generalize hs1 : s.writeU64 (ia scr Z_OFF (UInt64.ofNat k.toNat)) zv = s1 at h
    have hA1Z : ∀ n, n < 512 → A s1 scr Z_OFF n =
        if n = k.toNat then zv.toNat else A s scr Z_OFF n := by
      intro n hn; rw [← hs1]; exact A_write _ _ _ hZ _ hk512 _ _ hn
    have hfr1 : ∀ x : UInt64, ¬ inSpan (scr + Z_OFF) 4096 x → s1.mem x = s.mem x := by
      intro x hx; rw [← hs1]; exact write_frame s scr Z_OFF hZ _ hk512 _ x hx
    have hA1P : ∀ n, n < 512 → A s1 scr P_OFF n = A s scr P_OFF n :=
      fun n hn => A_frame s s1 scr Z_OFF P_OFF hZ hP hDZP hfr1 n hn
    have hA1I : ∀ n, n < 512 → A s1 scr IZ_OFF n = A s scr IZ_OFF n :=
      fun n hn => A_frame s s1 scr Z_OFF IZ_OFF hZ hI hDZI hfr1 n hn
    have key : ∀ (V : UInt64) (s2 : SvmState),
        s2 = s1.writeU64 (ia scr IZ_OFF (UInt64.ofNat k.toNat)) V →
        V.toNat = Falcon512.izetas[k.toNat]! →
        tables scr (k + 1) s2 = .ok r s' →
        (∀ n, n < 512 → A s' scr Z_OFF n =
          if k.toNat ≤ n then Falcon512.zetas[n]! else A s scr Z_OFF n) ∧
        (∀ n, n < 512 → A s' scr IZ_OFF n =
          if k.toNat ≤ n then Falcon512.izetas[n]! else A s scr IZ_OFF n) ∧
        (∀ n, n < 512 → A s' scr P_OFF n = A s scr P_OFF n) := by
      intro V s2 hs2 hV h2
      have hA2I : ∀ n, n < 512 → A s2 scr IZ_OFF n =
          if n = k.toNat then V.toNat else A s scr IZ_OFF n := by
        intro n hn; rw [hs2, A_write _ _ _ hI _ hk512 _ _ hn, hA1I n hn]
      have hfr2 : ∀ x : UInt64, ¬ inSpan (scr + IZ_OFF) 4096 x → s2.mem x = s1.mem x := by
        intro x hx; rw [hs2]; exact write_frame s1 scr IZ_OFF hI _ hk512 _ x hx
      have hA2Z : ∀ n, n < 512 → A s2 scr Z_OFF n = A s1 scr Z_OFF n :=
        fun n hn => A_frame s1 s2 scr IZ_OFF Z_OFF hI hZ hDIZ hfr2 n hn
      have hA2P : ∀ n, n < 512 → A s2 scr P_OFF n = A s scr P_OFF n :=
        fun n hn => by rw [A_frame s1 s2 scr IZ_OFF P_OFF hI hP hDIP hfr2 n hn, hA1P n hn]
      obtain ⟨f1, f2, f3⟩ := ih (k + 1) (by omega) (by omega) s2 r s'
        (fun j hj => by rw [hA2P j hj]; exact hPs j hj) h2
      refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => by rw [f3 n hn, hA2P n hn]⟩
      · rw [f1 n hn, hk1, hA2Z n hn, hA1Z n hn]
        by_cases c1 : k.toNat + 1 ≤ n
        · rw [ite_eq_left c1, ite_eq_left (show k.toNat ≤ n by omega)]
        · rw [ite_eq_right c1]
          by_cases c2 : n = k.toNat
          · subst c2; rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl _), hzval]
          · rw [ite_eq_right c2, ite_eq_right (show ¬ k.toNat ≤ n by omega)]
      · rw [f2 n hn, hk1, hA2I n hn]
        by_cases c1 : k.toNat + 1 ≤ n
        · rw [ite_eq_left c1, ite_eq_left (show k.toNat ≤ n by omega)]
        · rw [ite_eq_right c1]
          by_cases c2 : n = k.toNat
          · subst c2; rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl _), hV]
          · rw [ite_eq_right c2, ite_eq_right (show ¬ k.toNat ≤ n by omega)]
    by_cases he0 : (e == 0) = true
    · rw [ite_eq_left he0] at h
      simp only [SolanaM.bind, rawStoreU64] at h
      rw [hwI] at h
      have hfz : e.toNat = 0 := by
        have := beq_iff_eq.mp he0
        rw [this]; rfl
      refine key 1 _ rfl ?_ h
      rw [izetas_get _ hk512, ← hbk.1, hfz, Nat.pow_zero]
      decide
    · rw [ite_eq_right he0] at h
      simp only [SolanaM.bind, rawLoadU64, rawStoreU64] at h
      rw [hwI] at h
      have hene : e.toNat ≠ 0 := by
        intro h0; apply he0
        have : e = 0 := UInt64.toNat_inj.mp (by rw [h0]; rfl)
        rw [this]; rfl
      have hNe : (N - e).toNat = 512 - e.toNat := by
        have hle : e ≤ N := by rw [UInt64.le_iff_toNat_le]; show _ ≤ 512; omega
        rw [UInt64.toNat_sub_of_le _ _ hle]; rfl
      have hwval : (s1.readU64 (ia scr P_OFF (N - e))).toNat =
          Falcon512.psi ^ (512 - e.toNat) % Falcon512.q := by
        have : (s1.readU64 (ia scr P_OFF (N - e))).toNat = A s1 scr P_OFF (N - e).toNat := by
          unfold A; rw [← lvl_ofNat (N - e)]
        rw [this, hNe, hA1P _ (by omega), hPs _ (by omega)]
      generalize hwv : s1.readU64 (ia scr P_OFF (N - e)) = wv at h hwval
      refine key (Q - wv) _ rfl ?_ h
      have hwl : wv.toNat < 12289 := by
        rw [hwval]; exact Nat.mod_lt _ (by decide)
      have hle : wv ≤ Q := by rw [UInt64.le_iff_toNat_le]; show _ ≤ 12289; omega
      rw [UInt64.toNat_sub_of_le _ _ hle, izetas_get _ hk512, ← hbk.1, hwval]
      have := inv_fact e.toNat hel
      rw [ite_eq_right hene] at this
      exact this

theorem zetas_lt (k : Nat) (hk : k < 512) : Falcon512.zetas[k]! < 12289 := by
  rw [zetas_get k hk]; exact Nat.mod_lt _ (by decide)

theorem izetas_lt (k : Nat) (hk : k < 512) : Falcon512.izetas[k]! < 12289 := by
  rw [izetas_get k hk]; exact Nat.mod_lt _ (by decide)

/-- The program's table set-up (`powTable` then `tables`) leaves exactly the reference twiddle
    tables `Falcon512.zetas` / `Falcon512.izetas` in memory, from any starting state. -/
theorem tables_setup (scr : UInt64) (hP : Fits scr P_OFF) (hZ : Fits scr Z_OFF)
    (hI : Fits scr IZ_OFF) (s s1 s2 : SvmState) (r1 r2 : Unit)
    (h1 : powTable scr 0 1 s = .ok r1 s1) (h2 : tables scr 0 s1 = .ok r2 s2) :
    (∀ k, k < 512 → A s2 scr Z_OFF k = Falcon512.zetas[k]!) ∧
    (∀ k, k < 512 → A s2 scr IZ_OFF k = Falcon512.izetas[k]!) := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hp := powTable_spec scr hP _ 0 1 rfl (by simp) (by rw [h0]; decide) s r1 s1 h1
  have hPs : ∀ j, j < 512 → A s1 scr P_OFF j = Falcon512.psi ^ j % Falcon512.q := by
    intro j hj; rw [hp j hj, h0, ite_eq_left (Nat.zero_le _)]
  obtain ⟨f1, f2, _⟩ := tables_spec scr hP hZ hI _ 0 rfl (by simp) s1 r2 s2 hPs h2
  exact ⟨fun k hk => by rw [f1 k hk, h0, ite_eq_left (Nat.zero_le _)],
    fun k hk => by rw [f2 k hk, h0, ite_eq_left (Nat.zero_le _)]⟩

end Examples.Falcon512Refine

-- Build-time audit: every theorem in this namespace uses only the standard axioms.
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512Refine.")
