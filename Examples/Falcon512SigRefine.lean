/-
  Examples.Falcon512SigRefine
  Refinement of the on-chain Falcon-512 signature decoder against the pure reference
  (`sigPhase_refines`): the bit view of the body (`bitsOf_get`, `getBit_spec`), the unary
  high part (`unary_spec`), the coefficient loop (`decodeS2_spec`), the zero tail
  (`zeroTail_spec`), and their composition with the padding rule.
-/
import Examples.Falcon512DecodeRefine

set_option autoImplicit false

open LeanSVM LeanSVM.Verify
open Examples.Falcon512Verify Examples.Falcon512Refine

namespace Examples.Falcon512SigRefine
open Falcon512

/-- The bit at position `p` (big-endian within each byte) of a byte list. -/
def bitAt (body : List UInt8) (p : Nat) : Bool :=
  (body[p / 8]!).toNat.testBit (7 - p % 8)

theorem bitsOf_cons (b : UInt8) (bs : List UInt8) :
    bitsOf (b :: bs) =
      [b.toNat.testBit 7, b.toNat.testBit 6, b.toNat.testBit 5, b.toNat.testBit 4,
       b.toNat.testBit 3, b.toNat.testBit 2, b.toNat.testBit 1, b.toNat.testBit 0] ++ bitsOf bs := by
  simp [bitsOf]

theorem bitsOf_length (body : List UInt8) : (bitsOf body).length = 8 * body.length := by
  induction body with
  | nil => simp [bitsOf]
  | cons b bs ih => rw [bitsOf_cons, List.length_append, ih]; simp; omega

theorem bitsOf_get (body : List UInt8) (p : Nat) (hp : p < 8 * body.length) :
    (bitsOf body)[p]! = bitAt body p := by
  induction body generalizing p with
  | nil => simp at hp
  | cons b bs ih =>
    rw [bitsOf_cons]
    by_cases h8 : p < 8
    · have hp0 : p / 8 = 0 := by omega
      have hpm : p % 8 = p := by omega
      unfold bitAt
      rw [hp0, hpm]
      have : (b :: bs)[0]! = b := rfl
      rw [this]
      rw [getElem!_pos _ p (by simp; omega), List.getElem_append_left (by simp; omega)]
      have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have h1 : (8 : Nat) ≤ p := by omega
      have e : [b.toNat.testBit 7, b.toNat.testBit 6, b.toNat.testBit 5, b.toNat.testBit 4,
          b.toNat.testBit 3, b.toNat.testBit 2, b.toNat.testBit 1, b.toNat.testBit 0].length = 8 := rfl
      rw [getElem!_pos _ p (by simp [bitsOf_length]; simp at hp; omega),
        List.getElem_append_right (by rw [e]; exact h1)]
      simp only [e]
      have := ih (p - 8) (by simp at hp; omega)
      rw [getElem!_pos _ (p - 8) (by simp [bitsOf_length]; simp at hp; omega)] at this
      rw [this]
      unfold bitAt
      have hq : p / 8 = (p - 8) / 8 + 1 := by omega
      have hm : p % 8 = (p - 8) % 8 := by omega
      rw [hq, hm]
      rfl

/-- The body bytes sit at `bp ..`. -/
def SigMem (s : SvmState) (bp : UInt64) (body : List UInt8) : Prop :=
  ∀ j, j < body.length → s.readU8 (bp + UInt64.ofNat j) = body[j]!

theorem bit_extract (b : UInt8) (k : UInt64) (hk : k.toNat ≤ 7) :
    ((b.toUInt64 >>> k) &&& 1) = if b.toNat.testBit k.toNat then 1 else 0 := by
  have hk' : k.toNat % 64 = k.toNat := by omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, hk']
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod]
  unfold Nat.testBit
  rw [Nat.and_comm 1]
  have h2 : b.toNat >>> k.toNat % 2 = 0 ∨ b.toNat >>> k.toNat % 2 = 1 := by omega
  rcases h2 with h2 | h2
  · rw [h2]; simp [Nat.and_one_is_mod, h2]
  · rw [h2]; simp [Nat.and_one_is_mod, h2]

theorem getBit_spec (s : SvmState) (bp p : UInt64) (body : List UInt8)
    (hmem : SigMem s bp body) (hp : p.toNat < 8 * body.length) :
    getBit bp p s = .ok (if bitAt body p.toNat then 1 else 0) s := by
  have hq : (p >>> 3).toNat = p.toNat / 8 := by
    rw [UInt64.toNat_shiftRight]; show p.toNat >>> (3 % 64) = _
    rw [Nat.shiftRight_eq_div_pow]
  have hr : (p &&& 7).toNat = p.toNat % 8 := by
    rw [UInt64.toNat_and]; show p.toNat &&& 2 ^ 3 - 1 = _
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  have hb : s.readU8 (bp + (p >>> 3)) = body[p.toNat / 8]! := by
    have := hmem (p >>> 3).toNat (by rw [hq]; omega)
    rwa [← lvl_ofNat (p >>> 3), hq] at this
  have hk : (7 - (p &&& 7)).toNat = 7 - p.toNat % 8 := by
    have h7 : p &&& 7 ≤ 7 := by rw [UInt64.le_iff_toNat_le, hr]; show _ ≤ 7; omega
    rw [UInt64.toNat_sub_of_le _ _ h7, hr]; rfl
  unfold getBit
  simp only [bind, SolanaM.bind, loadU8, rawLoadU8, pure, SolanaM.pure]
  rw [hb, bit_extract _ _ (by rw [hk]; omega), hk]
  rfl

theorem readUnary_drop : ∀ (l : List Bool) (k z : Nat) (rest : List Bool),
    readUnary l k = some (z, rest) → k ≤ z ∧ rest = l.drop (z - k + 1) := by
  intro l
  induction l with
  | nil => intro k z rest h; simp [readUnary] at h
  | cons b l ih =>
    intro k z rest h
    cases b with
    | true =>
      simp [readUnary] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | false =>
      simp only [readUnary] at h
      obtain ⟨h1, h2⟩ := ih (k + 1) z rest h
      refine ⟨by omega, ?_⟩
      rw [h2]
      have : z - k + 1 = (z - (k + 1) + 1) + 1 := by omega
      rw [this]; rfl

theorem readUnary_len : ∀ (l : List Bool) (k z : Nat) (rest : List Bool),
    readUnary l k = some (z, rest) → z - k + 1 ≤ l.length := by
  intro l
  induction l with
  | nil => intro k z rest h; simp [readUnary] at h
  | cons b l ih =>
    intro k z rest h
    cases b with
    | true =>
      simp [readUnary] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | false =>
      simp only [readUnary] at h
      have := ih (k + 1) z rest h
      have := (readUnary_drop _ _ _ _ h).1
      simp; omega

theorem SigMem_write (s : SvmState) (bp a v : UInt64) (body : List UInt8)
    (hnw : bp.toNat + body.length ≤ 2 ^ 64) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ bp.toNat ∨ bp.toNat + body.length ≤ a.toNat) (h : SigMem s bp body) :
    SigMem (s.writeU64 a v) bp body := by
  intro j hj
  have hj' : (bp + UInt64.ofNat j).toNat = bp.toNat + j := by
    rw [UInt64.toNat_add, ofNat_toNat_small j (by omega), Nat.mod_eq_of_lt (by omega)]
  have := mem_writeU64_outside_span s a (bp + UInt64.ofNat j) v ha (by
    intro hin; unfold inSpan at hin
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hj', h8] at hin; omega)
  exact (show (s.writeU64 a v).readU8 (bp + UInt64.ofNat j) = _ from this).trans (h j hj)

set_option maxRecDepth 8000 in
theorem unary_spec (scr bp tb : UInt64) (body : List UInt8) (htb : tb.toNat = 8 * body.length)
    (hm : scr.toNat + 21504 + 16 ≤ 2 ^ 64) (hnw : bp.toNat + body.length ≤ 2 ^ 64)
    (hd : bp.toNat + body.length ≤ scr.toNat + 21504 ∨ scr.toNat + 21520 ≤ bp.toNat)
    (low : UInt64) (hl : low.toNat ≤ 127) :
    ∀ F (k : UInt64), 17 - k.toNat = F → k.toNat ≤ 17 → low.toNat + 128 * k.toNat ≤ 2047 →
      ∀ s : SvmState, SigMem s bp body →
      (∀ (r : Unit) (s' : SvmState), Falcon512Verify.unary scr bp tb low k s = .ok r s' →
        ∃ z' rest',
          readUnary ((bitsOf body).drop (s.readU64 (scr + (META_OFF + M_P))).toNat) k.toNat =
            some (z', rest') ∧
          low.toNat + 128 * z' ≤ 2047 ∧
          (s'.readU64 (scr + (META_OFF + M_Z))).toNat = z' ∧
          (s'.readU64 (scr + (META_OFF + M_P))).toNat =
            (s.readU64 (scr + (META_OFF + M_P))).toNat + (z' - k.toNat) + 1 ∧
          ∀ x : UInt64, ¬ inSpan (scr + (META_OFF + M_P)) 16 x → s'.mem x = s.mem x) ∧
      ((∃ z' rest',
          readUnary ((bitsOf body).drop (s.readU64 (scr + (META_OFF + M_P))).toNat) k.toNat =
            some (z', rest') ∧ low.toNat + 128 * z' ≤ 2047) →
        ∃ s', Falcon512Verify.unary scr bp tb low k s = .ok () s') := by
  have hPn : (scr + (META_OFF + M_P)).toNat = scr.toNat + 21504 := by
    rw [UInt64.toNat_add]
    show (scr.toNat + 21504) % _ = _
    exact Nat.mod_eq_of_lt (by omega)
  have hZn : (scr + (META_OFF + M_Z)).toNat = scr.toNat + 21512 := by
    rw [UInt64.toNat_add]
    show (scr.toNat + 21512) % _ = _
    exact Nat.mod_eq_of_lt (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  intro F
  induction F with
  | zero =>
    intro k hF0 hk hlow s hmem
    omega
  | succ F ih =>
    intro k hF0 hk hlow s hmem
    have hk17 : k < 17 := by rw [UInt64.lt_iff_toNat_lt]; show _ < 17; omega
    -- frame facts for writes to the two metadata words
    have hfr : ∀ (st : SvmState) (a v : UInt64), (a.toNat = scr.toNat + 21504 ∨ a.toNat = scr.toNat + 21512) →
        ∀ x : UInt64, ¬ inSpan (scr + (META_OFF + M_P)) 16 x → (st.writeU64 a v).mem x = st.mem x := by
      intro st a v ha x hx
      apply mem_writeU64_outside_span st a x v (by omega)
      intro hin; apply hx
      unfold inSpan at hin ⊢
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h16 : (16 : UInt64).toNat = 16 := rfl
      rw [h8] at hin; rw [h16, hPn]; omega
    rw [Falcon512Verify.unary.eq_1]
    simp only [hk17, ite_true, bind, SolanaM.bind, loadU64, rawLoadU64, SolanaM.require, SolanaM.pure]
    generalize hP : s.readU64 (scr + (META_OFF + M_P)) = p
    by_cases hp : p < tb
    · have hq : (if decide (p < tb) = true then SolanaM.pure () else SolanaM.fail E_SIG) s =
          SvmStep.ok () s := by simp [hp, SolanaM.pure]
      have hpn : p.toNat < 8 * body.length := by
        rw [← htb]; exact UInt64.lt_iff_toNat_lt.mp hp
      have hp1 : (p + 1).toNat = p.toNat + 1 := by
        rw [UInt64.toNat_add]; show (p.toNat + 1) % _ = _
        have := tb.toNat_lt; exact Nat.mod_eq_of_lt (by omega)
      have hdrop : (bitsOf body).drop p.toNat =
          bitAt body p.toNat :: (bitsOf body).drop (p.toNat + 1) := by
        have hlt : p.toNat < (bitsOf body).length := by rw [bitsOf_length]; exact hpn
        rw [List.drop_eq_getElem_cons hlt, ← getElem!_pos (bitsOf body) p.toNat hlt,
          bitsOf_get body p.toNat hpn]
      simp only [hq]
      rw [getBit_spec s bp p body hmem hpn]
      simp only [storeU64, rawStoreU64]
      generalize hs1 : s.writeU64 (scr + (META_OFF + M_P)) (p + 1) = s1
      have hP1 : s1.readU64 (scr + (META_OFF + M_P)) = p + 1 := by rw [← hs1]; simp
      have hm1 : SigMem s1 bp body := by
        rw [← hs1]
        apply SigMem_write s bp _ _ body hnw (by rw [hPn]; omega) _ hmem
        rw [hPn]; omega
      have hf1 : ∀ x : UInt64, ¬ inSpan (scr + (META_OFF + M_P)) 16 x → s1.mem x = s.mem x := by
        intro x hx; rw [← hs1]; exact hfr s _ _ (Or.inl hPn) x hx
      by_cases hb : bitAt body p.toNat = true
      · rw [hb]
        simp only [ite_true, beq_self_eq_true]
        generalize hs2 : s1.writeU64 (scr + (META_OFF + M_Z)) k = s2
        have hZ2 : s2.readU64 (scr + (META_OFF + M_Z)) = k := by rw [← hs2]; simp
        have hP2 : s2.readU64 (scr + (META_OFF + M_P)) = p + 1 := by
          rw [← hs2, readU64_writeU64_disjoint_span _ _ _ _ (by rw [hZn]; omega) (by rw [hPn]; omega)
            (by unfold spansDisjoint; rw [hZn, hPn]; show _ ≤ _ ∨ _ ≤ _; omega), hP1]
        have hf2 : ∀ x : UInt64, ¬ inSpan (scr + (META_OFF + M_P)) 16 x → s2.mem x = s.mem x := by
          intro x hx; rw [← hs2, hfr s1 _ _ (Or.inr hZn) x hx]; exact hf1 x hx
        have hru : readUnary ((bitsOf body).drop p.toNat) k.toNat =
            some (k.toNat, (bitsOf body).drop (p.toNat + 1)) := by
          rw [hdrop, hb]; simp [readUnary]
        refine ⟨fun r s' h => ?_, fun _ => ⟨s2, by rw [← hs2]; rfl⟩⟩
        have h2 : SvmStep.ok () s2 = SvmStep.ok r s' := by rw [← hs2]; exact h
        have hs' : s' = s2 := (SvmStep.ok.inj h2).2.symm
        subst hs'
        refine ⟨k.toNat, _, hru, by omega, ?_, ?_, hf2⟩
        · rw [hZ2]
        · rw [hP2, hp1]; omega
      · have hb' : bitAt body p.toNat = false := by simpa using hb
        have hk1 : (k + 1).toNat = k.toNat + 1 := by
          rw [UInt64.toNat_add]; show (k.toNat + 1) % _ = _
          exact Nat.mod_eq_of_lt (by omega)
        have hcn : (low + 128 * (k + 1) ≤ 2047) ↔ low.toNat + 128 * (k.toNat + 1) ≤ 2047 := by
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_mul, hk1]
          have e1 : (128 : UInt64).toNat = 128 := rfl
          have e2 : (2047 : UInt64).toNat = 2047 := rfl
          rw [e1, e2]
          have : 128 * (k.toNat + 1) % 2 ^ 64 = 128 * (k.toNat + 1) := Nat.mod_eq_of_lt (by omega)
          rw [this, Nat.mod_eq_of_lt (show low.toNat + 128 * (k.toNat + 1) < 2 ^ 64 by omega)]
        have hru : readUnary ((bitsOf body).drop p.toNat) k.toNat =
            readUnary ((bitsOf body).drop (p.toNat + 1)) (k.toNat + 1) := by
          rw [hdrop, hb']; simp [readUnary]
        rw [hb']
        simp only [Bool.false_eq_true, ite_false]
        have h01 : ((0 : UInt64) == 1) = false := rfl
        simp only [h01, Bool.false_eq_true, ite_false]
        by_cases hc : low + 128 * (k + 1) ≤ 2047
        · have hcN := hcn.mp hc
          have hq2 : (if decide (low + 128 * (k + 1) ≤ 2047) = true then SolanaM.pure () else
              SolanaM.fail E_SIG) s1 = SvmStep.ok () s1 := by simp [hc, SolanaM.pure]
          simp only [SolanaM.bind, hq2]
          obtain ⟨ih1, ih2⟩ := ih (k + 1) (by omega) (by omega) (by omega) s1 hm1
          rw [hP1, hp1, hk1] at ih1 ih2
          refine ⟨fun r s' h => ?_, fun hx => ?_⟩
          · obtain ⟨z', rest', e1, e2, e3, e4, e5⟩ := ih1 r s' h
            refine ⟨z', rest', ?_, e2, e3, ?_, fun x hx => ?_⟩
            · rw [hru]; exact e1
            · have := (readUnary_drop _ _ _ _ e1).1
              rw [e4]; omega
            · rw [e5 x hx]; exact hf1 x hx
          · obtain ⟨z', rest', e1, e2⟩ := hx
            rw [hru] at e1
            exact ih2 ⟨z', rest', e1, e2⟩
        · have hq2 : (if decide (low + 128 * (k + 1) ≤ 2047) = true then SolanaM.pure () else
              SolanaM.fail E_SIG) s1 = SvmStep.err E_SIG s1 := by simp [hc, SolanaM.fail]
          simp only [SolanaM.bind, hq2]
          refine ⟨fun r s' h => (by simp at h), fun hx => ?_⟩
          exfalso
          obtain ⟨z', rest', e1, e2⟩ := hx
          rw [hru] at e1
          have := (readUnary_drop _ _ _ _ e1).1
          exact hc (hcn.mpr (by omega))
    · have hq : (if decide (p < tb) = true then SolanaM.pure () else SolanaM.fail E_SIG) s =
          SvmStep.err E_SIG s := by simp [hp, SolanaM.fail]
      simp only [hq]
      refine ⟨fun r s' h => (by simp at h), fun hx => ?_⟩
      exfalso
      obtain ⟨z', rest', e1, e2⟩ := hx
      have hge : 8 * body.length ≤ p.toNat := by
        rw [← htb]; exact UInt64.not_lt.mp hp |> UInt64.le_iff_toNat_le.mp
      rw [List.drop_eq_nil_of_le (by rw [bitsOf_length]; exact hge)] at e1
      simp [readUnary] at e1

/-! ### The 8-bit window read by `decodeS2` -/

def winBits (r b0 b1 : Nat) : List Bool :=
  (List.range 8).map fun j => if r + j < 8 then b0.testBit (7 - (r + j)) else b1.testBit (15 - (r + j))

theorem byte_bits : ∀ n, n < 256 → bitsToNat ((List.range 8).map fun j => n.testBit (7 - j)) = n := by
  decide +kernel

theorem testBit_X (b0 b1 m : Nat) (h1 : b1 < 256) :
    (b0 * 256 + b1).testBit m = if m < 8 then b1.testBit m else b0.testBit (m - 8) := by
  have := Nat.testBit_two_pow_mul_add (a := b0) (b := b1) (i := 8) h1 m
  rw [show b0 * 256 + b1 = 2 ^ 8 * b0 + b1 by rw [Nat.mul_comm]]
  exact this

theorem win_eq (r b0 b1 : Nat) (hr : r < 8) (_h0 : b0 < 256) (h1 : b1 < 256) :
    ((b0 * 256 + b1) >>> (8 - r)) % 256 = bitsToNat (winBits r b0 b1) := by
  have hY : ((b0 * 256 + b1) >>> (8 - r)) % 256 < 256 := Nat.mod_lt _ (by omega)
  rw [← byte_bits _ hY]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj8 : j < 8 := List.mem_range.mp hj
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    testBit_X _ _ _ h1]
  have e : 8 - r + (7 - j) = 15 - (r + j) := by omega
  rw [e]
  by_cases hc : r + j < 8
  · have : ¬ (15 - (r + j) < 8) := by omega
    simp [hc, this, show 7 - j < 8 by omega]
    congr 1; omega
  · have : 15 - (r + j) < 8 := by omega
    simp [hc, this, show 7 - j < 8 by omega]

theorem w_val (b0 b1 : UInt8) (r : UInt64) (hr : r.toNat < 8) :
    ((((b0.toUInt64 <<< 8) ||| b1.toUInt64) >>> (8 - r)) &&& 0xFF).toNat =
      ((b0.toNat * 256 + b1.toNat) >>> (8 - r.toNat)) % 256 := by
  have hr2 : r ≤ 8 := by rw [UInt64.le_iff_toNat_le]; show _ ≤ 8; omega
  have hsub : (8 - r).toNat = 8 - r.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hr2]; rfl
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, hsub]
  have h8 : UInt64.toNat 8 = 8 := rfl
  have hm : UInt64.toNat 255 = 2 ^ 8 - 1 := rfl
  have hb0 : b0.toNat < 256 := b0.toNat_lt
  have hb1 : b1.toNat < 256 := b1.toNat_lt
  have e1 : b0.toNat <<< (UInt64.toNat 8 % 64) % 2 ^ 64 = b0.toNat * 256 := by
    rw [h8]
    show b0.toNat <<< 8 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 8 = 256 from rfl]; apply Nat.mod_eq_of_lt; omega
  have e2 : b0.toNat * 256 ||| b1.toNat = b0.toNat * 256 + b1.toNat := by
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := b1.toNat) (by omega) b0.toNat
    rw [Nat.shiftLeft_eq] at this
    simpa using this.symm
  rw [e1, e2, hm, Nat.and_two_pow_sub_one_eq_mod]
  have : (8 - r.toNat) % 64 = 8 - r.toNat := Nat.mod_eq_of_lt (by omega)
  rw [this]

theorem winBits_bitAt (body : List UInt8) (p : Nat) (b1 : Nat)
    (hb1 : p % 8 ≠ 0 → b1 = (body[p / 8 + 1]!).toNat) :
    winBits (p % 8) (body[p / 8]!).toNat b1 = (List.range 8).map fun j => bitAt body (p + j) := by
  unfold winBits
  apply List.map_congr_left
  intro j hj
  have hj8 : j < 8 := List.mem_range.mp hj
  unfold bitAt
  by_cases hc : p % 8 + j < 8
  · rw [if_pos hc]
    have e1 : (p + j) / 8 = p / 8 := by omega
    have e2 : (p + j) % 8 = p % 8 + j := by omega
    rw [e1, e2]
  · rw [if_neg hc, hb1 (by omega)]
    have e1 : (p + j) / 8 = p / 8 + 1 := by omega
    have e2 : 7 - (p + j) % 8 = 15 - (p % 8 + j) := by omega
    rw [e1, e2]

theorem drop_bit (body : List UInt8) (p : Nat) (hp : p < 8 * body.length) :
    (bitsOf body).drop p = bitAt body p :: (bitsOf body).drop (p + 1) := by
  have hlt : p < (bitsOf body).length := by rw [bitsOf_length]; exact hp
  rw [List.drop_eq_getElem_cons hlt, ← getElem!_pos (bitsOf body) p hlt, bitsOf_get body p hp]

theorem drop_byte (body : List UInt8) (p : Nat) (hp : p + 8 ≤ 8 * body.length) :
    (bitsOf body).drop p =
      bitAt body p :: bitAt body (p + 1) :: bitAt body (p + 2) :: bitAt body (p + 3) ::
      bitAt body (p + 4) :: bitAt body (p + 5) :: bitAt body (p + 6) :: bitAt body (p + 7) ::
      (bitsOf body).drop (p + 8) := by
  rw [drop_bit body p (by omega), drop_bit body (p + 1) (by omega), drop_bit body (p + 2) (by omega),
    drop_bit body (p + 3) (by omega), drop_bit body (p + 4) (by omega),
    drop_bit body (p + 5) (by omega), drop_bit body (p + 6) (by omega),
    drop_bit body (p + 7) (by omega)]

theorem decodeCoeff_len (l : List Bool) (c : Int) (rest : List Bool)
    (h : decodeCoeff l = some (c, rest)) : 8 ≤ l.length := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => simp

theorem bitsToNat8 (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) :
    bitsToNat [x0, x1, x2, x3, x4, x5, x6, x7] =
      128 * (if x0 then 1 else 0) + bitsToNat [x1, x2, x3, x4, x5, x6, x7] := by
  simp only [bitsToNat, List.foldl_cons, List.foldl_nil]
  omega

theorem bitsToNat7_lt (x1 x2 x3 x4 x5 x6 x7 : Bool) :
    bitsToNat [x1, x2, x3, x4, x5, x6, x7] < 128 := by
  simp only [bitsToNat, List.foldl_cons, List.foldl_nil]
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega

/-- `A` depends only on the eight bytes of its word. -/
theorem A_eq_of_mem (s s' : SvmState) (scr base : UInt64) (hF : Fits scr base) (n : Nat)
    (hn : n < 512) (h : ∀ x : UInt64, inSpan (ia scr base (UInt64.ofNat n)) 8 x → s'.mem x = s.mem x) :
    A s' scr base n = A s scr base n := by
  unfold A
  have hk := ia_toNat scr base hF n hn
  have hF' := hF; unfold Fits at hF'
  rw [readU64_eq_of_memEqRange (s1 := s') (s2 := s) (by rw [hk]; omega) (fun x hx => h x hx)]

/-- One step of the spec's coefficient loop, on a bit stream starting with eight explicit bits. -/
theorem decodeCoeffs_succ (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) (rest : List Bool) (k : Nat)
    (cs : List Int) (fin : List Bool) :
    decodeCoeffs (k + 1) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest) = some (cs, fin) ↔
      ∃ z r' cs', readUnary rest 0 = some (z, r') ∧
        bitsToNat [x1, x2, x3, x4, x5, x6, x7] + 128 * z ≤ 2047 ∧
        ¬ (x0 = true ∧ bitsToNat [x1, x2, x3, x4, x5, x6, x7] + 128 * z = 0) ∧
        decodeCoeffs k r' = some (cs', fin) ∧
        cs = (if x0 then -((bitsToNat [x1, x2, x3, x4, x5, x6, x7] + 128 * z : Nat) : Int)
              else ((bitsToNat [x1, x2, x3, x4, x5, x6, x7] + 128 * z : Nat) : Int)) :: cs' := by
  constructor
  · intro h
    simp only [decodeCoeffs, decodeCoeff] at h
    cases hr : readUnary rest 0 with
    | none => simp [hr] at h
    | some zr =>
      obtain ⟨z, r'⟩ := zr
      simp only [hr] at h
      by_cases h1 : bitsToNat [x1, x2, x3, x4, x5, x6, x7] + 128 * z > 2047
      · simp [h1] at h
      · by_cases h2 : (x0 && bitsToNat [x1, x2, x3, x4, x5, x6, x7] + 128 * z == 0) = true
        · simp [h1, h2] at h
        · simp only [h1, h2, ite_false, Bool.false_eq_true] at h
          cases hk : decodeCoeffs k r' with
          | none => simp [hk] at h
          | some cf =>
            obtain ⟨cs', fin'⟩ := cf
            simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨z, r', cs', rfl, by omega, ?_, hk, rfl⟩
            intro ⟨a, b⟩; apply h2; simp [a, b]
  · rintro ⟨z, r', cs', hr, h1, h2, hk, rfl⟩
    simp only [decodeCoeffs, decodeCoeff, hr]
    have h1' : ¬ bitsToNat [x1, x2, x3, x4, x5, x6, x7] + 128 * z > 2047 := by omega
    have h2' : ¬ (x0 && bitsToNat [x1, x2, x3, x4, x5, x6, x7] + 128 * z == 0) = true := by
      intro h; apply h2; simpa using h
    simp only [h1', h2', hk, ite_false, Bool.false_eq_true]

theorem decodeCoeffs_len (k : Nat) (l : List Bool) (cs : List Int) (fin : List Bool)
    (h : decodeCoeffs (k + 1) l = some (cs, fin)) : 8 ≤ l.length := by
  simp only [decodeCoeffs] at h
  cases hc : decodeCoeff l with
  | none => simp [hc] at h
  | some cr => exact decodeCoeff_len l cr.1 cr.2 hc

/-- The residue mod `q` the program stores for a signed coefficient. -/
def modq (c : Int) : Nat := (c % 12289).toNat

/-- Sum of the squared magnitudes. -/
def sumsq (cs : List Int) : Nat := (cs.map fun c => c.natAbs * c.natAbs).sum

set_option maxRecDepth 8000 in
theorem decodeS2_spec (scr bp tb : UInt64) (body : List UInt8) (htb : tb.toNat = 8 * body.length)
    (hlen : body.length ≤ 2 ^ 20)
    (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hnw : bp.toNat + body.length ≤ 2 ^ 64)
    (hd : bp.toNat + body.length ≤ scr.toNat ∨ scr.toNat + 27904 ≤ bp.toNat) :
    ∀ F (i : UInt64), 512 - i.toNat = F → i.toNat ≤ 512 → ∀ s : SvmState, SigMem s bp body →
      (s.readU64 (scr + (META_OFF + M_P))).toNat ≤ 8 * body.length →
      (s.readU64 (scr + (META_OFF + M_NS2))).toNat ≤ i.toNat * (2047 * 2047) →
      (∀ (r : Unit) (s' : SvmState), Falcon512Verify.decodeS2 scr bp tb i s = .ok r s' →
        ∃ cs rest,
          decodeCoeffs (512 - i.toNat)
            ((bitsOf body).drop (s.readU64 (scr + (META_OFF + M_P))).toNat) = some (cs, rest) ∧
          (s'.readU64 (scr + (META_OFF + M_P))).toNat + rest.length = 8 * body.length ∧
          (∀ n, n < 512 → A s' scr S2_OFF n =
            if i.toNat ≤ n then modq cs[n - i.toNat]! else A s scr S2_OFF n) ∧
          (s'.readU64 (scr + (META_OFF + M_NS2))).toNat =
            (s.readU64 (scr + (META_OFF + M_NS2))).toNat + sumsq cs ∧
          ∀ x : UInt64, ¬ inSpan (scr + S2_OFF) 4096 x → ¬ inSpan (scr + (META_OFF + M_P)) 24 x →
            s'.mem x = s.mem x) ∧
      ((∃ cs rest, decodeCoeffs (512 - i.toNat)
            ((bitsOf body).drop (s.readU64 (scr + (META_OFF + M_P))).toNat) = some (cs, rest)) →
        ∃ s', Falcon512Verify.decodeS2 scr bp tb i s = .ok () s') := by
  intro F
  induction F with
  | zero =>
    intro i hF0 hi s hmem hpb hns
    have hige : ¬ i < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    have hi5 : i.toNat = 512 := by omega
    rw [Falcon512Verify.decodeS2.eq_1, hi5]
    simp only [hige, ite_false, Nat.sub_self]
    refine ⟨fun r s' h => ?_, fun _ => ⟨s, rfl⟩⟩
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs
    refine ⟨[], _, rfl, ?_, fun n hn => ?_, by simp [sumsq], fun _ _ _ => rfl⟩
    · rw [List.length_drop, bitsOf_length]; omega
    · rw [if_neg (by omega)]
  | succ F ih =>
    intro i hF0 hi s hmem hpb hns
    have hilt : i < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    rw [Falcon512Verify.decodeS2.eq_1]
    simp only [hilt, ite_true, bind, SolanaM.bind, loadU64, rawLoadU64, SolanaM.require, SolanaM.pure,
      loadU8, rawLoadU8, storeU64, rawStoreU64, stw, pure]
    have hPn : (scr + (META_OFF + M_P)).toNat = scr.toNat + 21504 := by
      rw [UInt64.toNat_add]; show (scr.toNat + 21504) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    have hZn : (scr + (META_OFF + M_Z)).toNat = scr.toNat + 21512 := by
      rw [UInt64.toNat_add]; show (scr.toNat + 21512) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    have hNn : (scr + (META_OFF + M_NS2)).toNat = scr.toNat + 21520 := by
      rw [UInt64.toNat_add]; show (scr.toNat + 21520) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hi512 : i.toNat < 512 := by omega
    have hFS : Fits scr S2_OFF := by unfold Fits; show _ + 4096 + 4096 ≤ _; omega
    have hSa : scr + (S2_OFF + i * 8) = ia scr S2_OFF (UInt64.ofNat i.toNat) := by
      show ia scr S2_OFF i = _; rw [← lvl_ofNat i]
    have hSn := ia_toNat scr S2_OFF hFS i.toNat hi512
    rw [show S2_OFF.toNat = 4096 from rfl] at hSn
    generalize hP : s.readU64 (scr + (META_OFF + M_P)) = p at *
    by_cases hp8 : p + 8 ≤ tb
    · have hp8n : p.toNat + 8 ≤ 8 * body.length := by
        have := UInt64.le_iff_toNat_le.mp hp8
        rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)] at this; omega
      have hq : (if decide (p + 8 ≤ tb) = true then SolanaM.pure () else SolanaM.fail E_SIG) s =
          SvmStep.ok () s := by simp [hp8, SolanaM.pure]
      simp only [hq]
      -- the 8-bit window
      have hq3 : (p >>> 3).toNat = p.toNat / 8 := by
        rw [UInt64.toNat_shiftRight]; show p.toNat >>> (3 % 64) = _
        rw [Nat.shiftRight_eq_div_pow]
      have hr7 : (p &&& 7).toNat = p.toNat % 8 := by
        rw [UInt64.toNat_and]; show p.toNat &&& 2 ^ 3 - 1 = _
        exact Nat.and_two_pow_sub_one_eq_mod _ 3
      have hB0 : s.readU8 (bp + p >>> 3) = body[p.toNat / 8]! := by
        have := hmem (p >>> 3).toNat (by rw [hq3]; omega)
        rwa [← lvl_ofNat (p >>> 3), hq3] at this
      have hB1 : p.toNat % 8 ≠ 0 → (s.readU8 (bp + (p >>> 3 + 1))).toNat = (body[p.toNat / 8 + 1]!).toNat := by
        intro hne
        have hk1 : (p >>> 3 + 1).toNat = p.toNat / 8 + 1 := by
          rw [UInt64.toNat_add, hq3, show (1 : UInt64).toNat = 1 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        have := hmem (p >>> 3 + 1).toNat (by rw [hk1]; omega)
        rw [← lvl_ofNat (p >>> 3 + 1), hk1] at this
        rw [this]
      have hwv : ((((s.readU8 (bp + p >>> 3)).toUInt64 <<< 8 ||| (s.readU8 (bp + (p >>> 3 + 1))).toUInt64) >>>
            (8 - (p &&& 7))) &&& 255).toNat =
          bitsToNat [bitAt body p.toNat, bitAt body (p.toNat + 1), bitAt body (p.toNat + 2),
            bitAt body (p.toNat + 3), bitAt body (p.toNat + 4), bitAt body (p.toNat + 5),
            bitAt body (p.toNat + 6), bitAt body (p.toNat + 7)] := by
        rw [w_val _ _ _ (by rw [hr7]; omega), hr7,
          win_eq _ _ _ (by omega) (UInt8.toNat_lt _) (UInt8.toNat_lt _), hB0,
          winBits_bitAt body p.toNat _ hB1]
        rfl
      generalize hw : (((s.readU8 (bp + p >>> 3)).toUInt64 <<< 8 ||| (s.readU8 (bp + (p >>> 3 + 1))).toUInt64) >>>
            (8 - (p &&& 7))) &&& 255 = w at *
      rw [bitsToNat8] at hwv
      generalize hL : bitsToNat [bitAt body (p.toNat + 1), bitAt body (p.toNat + 2),
            bitAt body (p.toNat + 3), bitAt body (p.toNat + 4), bitAt body (p.toNat + 5),
            bitAt body (p.toNat + 6), bitAt body (p.toNat + 7)] = L at hwv
      have hL128 : L < 128 := by rw [← hL]; exact bitsToNat7_lt _ _ _ _ _ _ _
      have hlow : (w &&& 127).toNat = L := by
        rw [UInt64.toNat_and, show (127 : UInt64).toNat = 2 ^ 7 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, hwv]
        split <;> omega
      have hsg : (w >>> 7 == 1) = bitAt body p.toNat := by
        have : (w >>> 7).toNat = if bitAt body p.toNat then 1 else 0 := by
          rw [UInt64.toNat_shiftRight, show (7 : UInt64).toNat % 64 = 7 from rfl,
            Nat.shiftRight_eq_div_pow, hwv]
          split <;> omega
        cases hb : bitAt body p.toNat
        · rw [hb] at this; simp at this
          have : w >>> 7 = 0 := UInt64.toNat_inj.mp this
          rw [this]; rfl
        · rw [hb] at this; simp at this
          have : w >>> 7 = 1 := UInt64.toNat_inj.mp this
          rw [this]; rfl
      rw [hsg]
      rw [show 512 - i.toNat = (511 - i.toNat) + 1 by omega, drop_byte body p.toNat hp8n]
      -- the cursor write
      have hp8v : (p + 8).toNat = p.toNat + 8 := by
        rw [UInt64.toNat_add, h8]; exact Nat.mod_eq_of_lt (by omega)
      have hscr : ∀ a : UInt64, scr.toNat ≤ a.toNat → a.toNat + 8 ≤ scr.toNat + 27904 →
          ∀ (st : SvmState) (v : UInt64), SigMem st bp body → SigMem (st.writeU64 a v) bp body := by
        intro a ha1 ha2 st v hst
        exact SigMem_write st bp a v body hnw (by omega) (by omega) hst
      generalize hs1 : s.writeU64 (scr + (META_OFF + M_P)) (p + 8) = s1
      have hP1 : s1.readU64 (scr + (META_OFF + M_P)) = p + 8 := by rw [← hs1]; simp
      have hm1 : SigMem s1 bp body := by
        rw [← hs1]; exact hscr _ (by omega) (by omega) s _ hmem
      have hf1 : ∀ x : UInt64, ¬ inSpan (scr + (META_OFF + M_P)) 8 x → s1.mem x = s.mem x := by
        intro x hx; rw [← hs1]; exact mem_writeU64_outside_span s _ x _ (by omega) hx
      obtain ⟨u1, u2⟩ := unary_spec scr bp tb body htb (by omega) hnw (by omega) (w &&& 127)
        (by rw [hlow]; omega) 17 0 rfl (by decide) (by rw [hlow]; show L + 128 * 0 ≤ 2047; omega) s1 hm1
      rw [hP1, hp8v] at u1 u2
      simp only [show (0 : UInt64).toNat = 0 from rfl] at u1 u2
      cases hu : unary scr bp tb (w &&& 127) 0 s1 with
      | err c s2 =>
        simp only []
        refine ⟨fun r s' h => (by simp at h), fun hx => ?_⟩
        exfalso
        obtain ⟨cs, rest, e⟩ := hx
        obtain ⟨z, r', cs', hru, hb, -, -, -⟩ := (decodeCoeffs_succ _ _ _ _ _ _ _ _ _ _ _ _).mp e
        rw [hL] at hb
        obtain ⟨s2', h2'⟩ := u2 ⟨z, r', hru, by rw [hlow]; exact hb⟩
        rw [hu] at h2'; simp at h2'
      | ok u s2 =>
        simp only []
        obtain ⟨z', rest', hru, hbnd, hZ2, hP2, hf2⟩ := u1 u s2 hu
        rw [hlow] at hbnd
        have hrest := (readUnary_drop _ _ _ _ hru).2
        rw [List.drop_drop] at hrest
        simp only [Nat.sub_zero] at hrest
        have hrl := readUnary_len _ _ _ _ hru
        rw [List.length_drop, bitsOf_length] at hrl
        have h16 : (16 : UInt64).toNat = 16 := rfl
        have h24 : (24 : UInt64).toNat = 24 := rfl
        have h4096 : (4096 : UInt64).toNat = 4096 := rfl
        have hS2n : (scr + S2_OFF).toNat = scr.toNat + 4096 := by
          rw [UInt64.toNat_add]; show (scr.toNat + 4096) % _ = _; exact Nat.mod_eq_of_lt (by omega)
        generalize hz : s2.readU64 (scr + (META_OFF + M_Z)) = zz at *
        have hmv : ((w &&& 127) + 128 * zz).toNat = L + 128 * z' := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, hlow, hZ2, show (128 : UInt64).toNat = 128 from rfl,
            Nat.mod_eq_of_lt (show 128 * z' < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
        generalize hmm : (w &&& 127) + 128 * zz = m at *
        generalize hx0 : bitAt body p.toNat = x0 at *
        by_cases hc : x0 = true ∧ L + 128 * z' = 0
        · have hm0 : m = 0 := UInt64.toNat_inj.mp (by rw [hmv]; exact hc.2)
          have hq2 : (if (!(x0 && m == 0)) = true then SolanaM.pure () else SolanaM.fail E_SIG) s2 =
              SvmStep.err E_SIG s2 := by simp [hc.1, hm0, SolanaM.fail]
          simp only [hq2]
          refine ⟨fun r s' h => (by simp at h), fun hx => ?_⟩
          exfalso
          obtain ⟨cs, rest, e⟩ := hx
          obtain ⟨z, r', cs', hru2, -, hnz, -, -⟩ := (decodeCoeffs_succ _ _ _ _ _ _ _ _ _ _ _ _).mp e
          rw [hru] at hru2
          simp only [Option.some.injEq, Prod.mk.injEq] at hru2
          obtain ⟨rfl, rfl⟩ := hru2
          rw [hL] at hnz; exact hnz hc
        · have hMle : L + 128 * z' ≤ 2047 := hbnd
          have hq2 : (if (!(x0 && m == 0)) = true then SolanaM.pure () else SolanaM.fail E_SIG) s2 =
              SvmStep.ok () s2 := by
            have : (x0 && m == 0) = false := by
              cases hx : x0
              · rfl
              · have : m ≠ 0 := fun h0 => hc ⟨hx, by rw [← hmv, h0]; rfl⟩
                simpa using this
            simp [this, SolanaM.pure]
          simp only [hq2]
          -- the stored value
          generalize hval : (if x0 = true then Q - m else m) = val
          have hvaln : val.toNat = modq (if x0 then -((L + 128 * z' : Nat) : Int)
              else ((L + 128 * z' : Nat) : Int)) := by
            rw [← hval]
            unfold modq
            cases hx : x0
            · simp only [Bool.false_eq_true, ite_false, hmv]
              have e : ((L + 128 * z' : Nat) : Int) % 12289 = ((L + 128 * z' : Nat) : Int) := by omega
              rw [e]; rfl
            · simp only [ite_true]
              have hmQ : m ≤ Q := by rw [UInt64.le_iff_toNat_le, hmv]; show _ ≤ 12289; omega
              rw [UInt64.toNat_sub_of_le _ _ hmQ, hmv]
              have hM0 : L + 128 * z' ≠ 0 := fun h0 => hc ⟨hx, h0⟩
              have e : (-((L + 128 * z' : Nat) : Int)) % 12289 = ((12289 - (L + 128 * z') : Nat) : Int) := by
                omega
              rw [e]; rfl
          generalize hs3 : s2.writeU64 (scr + (S2_OFF + i * 8)) val = s3
          generalize hs4 : s3.writeU64 (scr + (META_OFF + M_NS2))
            (s3.readU64 (scr + (META_OFF + M_NS2)) + m * m) = s4
          -- memory facts
          have hm2 : SigMem s2 bp body := by
            intro j hj
            rw [← hm1 j hj]
            show s2.mem _ = s1.mem _
            apply hf2
            have hj' : (bp + UInt64.ofNat j).toNat = bp.toNat + j := by
              rw [UInt64.toNat_add, ofNat_toNat_small j (by omega), Nat.mod_eq_of_lt (by omega)]
            unfold inSpan; rw [hj', hPn, h16]; omega
          have hm3 : SigMem s3 bp body := by
            rw [← hs3, hSa]; exact hscr _ (by rw [hSn]; omega) (by rw [hSn]; omega) s2 _ hm2
          have hm4 : SigMem s4 bp body := by
            rw [← hs4]; exact hscr _ (by rw [hNn]; omega) (by rw [hNn]; omega) s3 _ hm3
          have hdis : ∀ a b : UInt64, a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat →
              a.toNat + 8 ≤ 2 ^ 64 → b.toNat + 8 ≤ 2 ^ 64 → ∀ (st : SvmState) (v : UInt64),
              (st.writeU64 a v).readU64 b = st.readU64 b := by
            intro a b hab ha hb st v
            exact readU64_writeU64_disjoint_span st a b v ha hb (by unfold spansDisjoint; rw [h8]; exact hab)
          have hP4 : s4.readU64 (scr + (META_OFF + M_P)) = s2.readU64 (scr + (META_OFF + M_P)) := by
            rw [← hs4, hdis _ _ (by rw [hNn, hPn]; omega) (by rw [hNn]; omega) (by rw [hPn]; omega),
              ← hs3, hSa, hdis _ _ (by rw [hSn, hPn]; omega) (by rw [hSn]; omega) (by rw [hPn]; omega)]
          have hP4n : (s4.readU64 (scr + (META_OFF + M_P))).toNat = p.toNat + 8 + (z' + 1) := by
            rw [hP4, hP2]; omega
          have hN3 : s3.readU64 (scr + (META_OFF + M_NS2)) = s.readU64 (scr + (META_OFF + M_NS2)) := by
            rw [← hs3, hSa, hdis _ _ (by rw [hSn, hNn]; omega) (by rw [hSn]; omega) (by rw [hNn]; omega)]
            rw [readU64_eq_of_memEqRange (s1 := s2) (s2 := s1) (by rw [hNn]; omega) (fun x hx => by
              apply hf2; unfold inSpan at hx ⊢; rw [hNn, h8] at hx; rw [hPn, h16]; omega)]
            rw [← hs1, hdis _ _ (by rw [hNn, hPn]; omega) (by rw [hPn]; omega) (by rw [hNn]; omega)]
          have hmm2 : (m * m).toNat = (L + 128 * z') * (L + 128 * z') := by
            rw [UInt64.toNat_mul, hmv]
            exact Nat.mod_eq_of_lt (by
              have := Nat.mul_le_mul hMle hMle; omega)
          have hsq : (L + 128 * z') * (L + 128 * z') ≤ 2047 * 2047 := Nat.mul_le_mul hMle hMle
          have hN4 : (s4.readU64 (scr + (META_OFF + M_NS2))).toNat =
              (s.readU64 (scr + (META_OFF + M_NS2))).toNat + (L + 128 * z') * (L + 128 * z') := by
            rw [← hs4]; simp only [readU64_writeU64_same']
            rw [hN3, UInt64.toNat_add, hmm2]
            apply Nat.mod_eq_of_lt
            have : i.toNat * (2047 * 2047) ≤ 511 * (2047 * 2047) := Nat.mul_le_mul_right _ (by omega)
            omega
          have hi1 : (i + 1).toNat = i.toNat + 1 := by
            rw [UInt64.toNat_add]; show (i.toNat + 1) % _ = _; exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨i1, i2⟩ := ih (i + 1) (by omega) (by omega) s4 hm4 (by rw [hP4n]; omega) (by
            rw [hN4, hi1]; have h1 := Nat.succ_mul i.toNat (2047 * 2047)
            generalize (L + 128 * z') * (L + 128 * z') = sq at hsq ⊢; omega)
          rw [hP4n, hi1, show 512 - (i.toNat + 1) = 511 - i.toNat by omega, ← hrest] at i1 i2
          have hwS : ∀ n, n < 512 → ∀ x : UInt64, inSpan (ia scr S2_OFF (UInt64.ofNat n)) 8 x →
              scr.toNat + 4096 ≤ x.toNat ∧ x.toNat < scr.toNat + 8192 := by
            intro n hn x hx
            have := ia_toNat scr S2_OFF hFS n hn
            rw [show S2_OFF.toNat = 4096 from rfl] at this
            unfold inSpan at hx; rw [this, h8] at hx; omega
          refine ⟨fun r s' h => ?_, fun hx => ?_⟩
          · obtain ⟨cs, rest, hdc, hPf, hA, hNf, hfr⟩ := i1 r s' h
            refine ⟨_ :: cs, rest, (decodeCoeffs_succ _ _ _ _ _ _ _ _ _ _ _ _).mpr
              ⟨z', rest', cs, hru, by rw [hL]; exact hMle, by rw [hL]; exact hc, hdc, rfl⟩,
              hPf, fun n hn => ?_, ?_, fun x hx1 hx2 => ?_⟩
            · rw [hA n hn]
              have e4 : A s4 scr S2_OFF n = A s3 scr S2_OFF n :=
                A_eq_of_mem s3 s4 scr S2_OFF hFS n hn (fun x hx => by
                  have := hwS n hn x hx
                  rw [← hs4]; apply mem_writeU64_outside_span _ _ _ _ (by rw [hNn]; omega)
                  unfold inSpan; rw [hNn, h8]; omega)
              have e3 : A s3 scr S2_OFF n = if n = i.toNat then val.toNat else A s2 scr S2_OFF n := by
                rw [← hs3, hSa]; exact A_write s2 scr S2_OFF hFS i.toNat hi512 val n hn
              have e2 : A s2 scr S2_OFF n = A s1 scr S2_OFF n :=
                A_eq_of_mem s1 s2 scr S2_OFF hFS n hn (fun x hx => by
                  have := hwS n hn x hx
                  apply hf2; unfold inSpan; rw [hPn, h16]; omega)
              have e1 : A s1 scr S2_OFF n = A s scr S2_OFF n :=
                A_eq_of_mem s s1 scr S2_OFF hFS n hn (fun x hx => by
                  have := hwS n hn x hx
                  apply hf1; unfold inSpan; rw [hPn, h8]; omega)
              by_cases c1 : i.toNat + 1 ≤ n
              · rw [if_pos c1, if_pos (by omega), show n - i.toNat = (n - (i.toNat + 1)) + 1 by omega]
                simp
              · rw [if_neg c1, e4, e3]
                by_cases c2 : n = i.toNat
                · rw [if_pos c2, if_pos (by omega), hvaln, c2, Nat.sub_self]
                  simp [hL]
                · rw [if_neg c2, if_neg (by omega), e2, e1]
            · rw [hNf, hN4]
              simp only [hL]
              have hc2 : (if x0 = true then -((L + 128 * z' : Nat) : Int)
                  else ((L + 128 * z' : Nat) : Int)).natAbs = L + 128 * z' := by
                cases x0
                · simp only [Bool.false_eq_true, ite_false]; rfl
                · simp only [ite_true]; rw [Int.natAbs_neg]; rfl
              simp only [sumsq, List.map_cons, List.sum_cons, hc2]
              generalize (L + 128 * z') * (L + 128 * z') = sq
              omega
            · rw [hfr x hx1 hx2]
              unfold inSpan at hx1 hx2
              rw [hS2n, h4096] at hx1; rw [hPn, h24] at hx2
              rw [← hs4, mem_writeU64_outside_span _ _ _ _ (by rw [hNn]; omega)
                (by unfold inSpan; rw [hNn, h8]; omega)]
              rw [← hs3, mem_writeU64_outside_span _ _ _ _ (by rw [hSa, hSn]; omega)
                (by unfold inSpan; rw [hSa, hSn, h8]; omega)]
              rw [hf2 x (by unfold inSpan; rw [hPn, h16]; omega)]
              exact hf1 x (by unfold inSpan; rw [hPn, h8]; omega)
          · obtain ⟨cs, rest, e⟩ := hx
            obtain ⟨z, r', cs', hru2, -, -, hk, -⟩ := (decodeCoeffs_succ _ _ _ _ _ _ _ _ _ _ _ _).mp e
            rw [hru] at hru2
            simp only [Option.some.injEq, Prod.mk.injEq] at hru2
            obtain ⟨rfl, rfl⟩ := hru2
            exact i2 ⟨cs', rest, hk⟩
    · have hq : (if decide (p + 8 ≤ tb) = true then SolanaM.pure () else SolanaM.fail E_SIG) s =
          SvmStep.err E_SIG s := by simp [hp8, SolanaM.fail]
      simp only [hq]
      refine ⟨fun r s' h => (by simp at h), fun hx => ?_⟩
      exfalso
      obtain ⟨cs, rest, e⟩ := hx
      rw [show 512 - i.toNat = (511 - i.toNat) + 1 by omega] at e
      have := decodeCoeffs_len _ _ _ _ e
      rw [List.length_drop, bitsOf_length] at this
      apply hp8
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]; omega

/-- `zeroTail` accepts exactly when no bit from the cursor on is set; it never writes. -/
theorem zeroTail_spec (s : SvmState) (bp tb : UInt64) (body : List UInt8)
    (htb : tb.toNat = 8 * body.length) (hmem : SigMem s bp body) :
    ∀ F (p : UInt64), tb.toNat - p.toNat = F →
      Falcon512Verify.zeroTail bp tb p s =
        if ((bitsOf body).drop p.toNat).any id then .err E_SIG s else .ok () s := by
  intro F
  induction F with
  | zero =>
    intro p hF
    have hn : ¬ p < tb := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [Falcon512Verify.zeroTail.eq_1]
    simp only [hn, ite_false]
    rw [List.drop_eq_nil_of_le (by rw [bitsOf_length]; omega)]
    rfl
  | succ F ih =>
    intro p hF
    have hp : p < tb := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hpn : p.toNat < 8 * body.length := by omega
    have hp1 : (p + 1).toNat = p.toNat + 1 := by
      rw [UInt64.toNat_add]; show (p.toNat + 1) % _ = _
      have := tb.toNat_lt; exact Nat.mod_eq_of_lt (by omega)
    rw [Falcon512Verify.zeroTail.eq_1]
    simp only [hp, ite_true, bind, SolanaM.bind, SolanaM.require]
    rw [getBit_spec s bp p body hmem hpn, drop_bit body p.toNat hpn]
    cases hb : bitAt body p.toNat
    · have := ih (p + 1) (by omega)
      rw [hp1] at this
      simp only [Bool.false_eq_true, ite_false, List.any_cons, id, Bool.false_or]
      have h0 : ((0 : UInt64) == 0) = true := rfl
      simp only [h0, decide_true, ite_true, SolanaM.pure]
      exact this
    · simp only [ite_true, List.any_cons, id, Bool.true_or]
      have h1 : ((1 : UInt64) == 0) = false := rfl
      simp [h1, SolanaM.fail]

theorem readUnary_suffix (l : List Bool) (k z : Nat) (rest : List Bool)
    (h : readUnary l k = some (z, rest)) : rest <:+ l := by
  rw [(readUnary_drop l k z rest h).2]; exact List.drop_suffix _ _

theorem decodeCoeff_suffix (l : List Bool) (c : Int) (rest : List Bool)
    (h : decodeCoeff l = some (c, rest)) : rest <:+ l := by
  match l, h with
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: r, h =>
    simp only [decodeCoeff] at h
    cases hr : readUnary r 0 with
    | none => simp [hr] at h
    | some zr =>
      obtain ⟨z, r'⟩ := zr
      simp only [hr] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact (readUnary_suffix _ _ _ _ hr).trans
            (List.suffix_cons_iff.mpr (Or.inr ((List.suffix_cons _ _).trans
            ((List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans
            ((List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _)))))))))

theorem decodeCoeffs_suffix : ∀ (k : Nat) (l : List Bool) (cs : List Int) (rest : List Bool),
    decodeCoeffs k l = some (cs, rest) → rest <:+ l := by
  intro k
  induction k with
  | zero => intro l cs rest h; simp [decodeCoeffs] at h; rw [h.2]; exact List.suffix_refl _
  | succ k ih =>
    intro l cs rest h
    simp only [decodeCoeffs] at h
    cases hc : decodeCoeff l with
    | none => simp [hc] at h
    | some cr =>
      obtain ⟨c, r⟩ := cr
      simp only [hc] at h
      cases hk : decodeCoeffs k r with
      | none => simp [hk] at h
      | some cr2 =>
        obtain ⟨cs', r'⟩ := cr2
        simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact (ih r cs' r' hk).trans (decodeCoeff_suffix l c r hc)

/-- The signature phase of the entrypoint (cursor and norm set-up, decode, zero tail, length). -/
def sigPhase (scr bp tb : UInt64) (padded : Bool) : SolanaM Unit := do
  storeU64 scr (META_OFF + M_P) 0
  storeU64 scr (META_OFF + M_NS2) 0
  Falcon512Verify.decodeS2 scr bp tb 0
  let pEnd ← loadU64 scr (META_OFF + M_P)
  Falcon512Verify.zeroTail bp tb pEnd
  SolanaM.require (padded || tb - pEnd < 8) E_SIG

set_option maxRecDepth 8000 in
/-- **The on-chain signature decoder refines `Falcon512.decodeS2`.**  The program accepts exactly
when the spec decodes, and then holds the spec's coefficients (mod `q`) in the `S2` array and
`‖s₂‖²` in the norm word. -/
theorem sigPhase_refines (scr bp tb : UInt64) (body : List UInt8) (padded : Bool)
    (htb : tb.toNat = 8 * body.length) (hlen : body.length ≤ 2 ^ 20)
    (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hnw : bp.toNat + body.length ≤ 2 ^ 64)
    (hd : bp.toNat + body.length ≤ scr.toNat ∨ scr.toNat + 27904 ≤ bp.toNat)
    (s : SvmState) (hmem : SigMem s bp body) :
    (∀ (r : Unit) (s' : SvmState), sigPhase scr bp tb padded s = .ok r s' →
      ∃ arr, Falcon512.decodeS2 body padded = some arr ∧
        (∀ n, n < 512 → A s' scr S2_OFF n = modq arr[n]!) ∧
        (s'.readU64 (scr + (META_OFF + M_NS2))).toNat = sumsq arr.toList ∧
        ∀ x : UInt64, ¬ inSpan (scr + S2_OFF) 4096 x → ¬ inSpan (scr + (META_OFF + M_P)) 24 x →
          s'.mem x = s.mem x) ∧
    ((∃ arr, Falcon512.decodeS2 body padded = some arr) →
      ∃ s', sigPhase scr bp tb padded s = .ok () s') := by
  have hPn : (scr + (META_OFF + M_P)).toNat = scr.toNat + 21504 := by
    rw [UInt64.toNat_add]; show (scr.toNat + 21504) % _ = _; exact Nat.mod_eq_of_lt (by omega)
  have hNn : (scr + (META_OFF + M_NS2)).toNat = scr.toNat + 21520 := by
    rw [UInt64.toNat_add]; show (scr.toNat + 21520) % _ = _; exact Nat.mod_eq_of_lt (by omega)
  have hS2n : (scr + S2_OFF).toNat = scr.toNat + 4096 := by
    rw [UInt64.toNat_add]; show (scr.toNat + 4096) % _ = _; exact Nat.mod_eq_of_lt (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h4096 : (4096 : UInt64).toNat = 4096 := rfl
  unfold sigPhase
  simp only [bind, SolanaM.bind, storeU64, rawStoreU64, loadU64, rawLoadU64, SolanaM.require]
  generalize hs1 : s.writeU64 (scr + (META_OFF + M_P)) 0 = s1
  generalize hs2 : s1.writeU64 (scr + (META_OFF + M_NS2)) 0 = s2
  have hm2 : SigMem s2 bp body := by
    rw [← hs2, ← hs1]
    exact SigMem_write _ bp _ _ body hnw (by rw [hNn]; omega) (by rw [hNn]; omega)
      (SigMem_write _ bp _ _ body hnw (by rw [hPn]; omega) (by rw [hPn]; omega) hmem)
  have hP2 : s2.readU64 (scr + (META_OFF + M_P)) = 0 := by
    rw [← hs2, readU64_writeU64_disjoint_span _ _ _ _ (by rw [hNn]; omega) (by rw [hPn]; omega)
      (by unfold spansDisjoint; rw [hNn, hPn, h8]; omega), ← hs1]; simp
  have hN2 : s2.readU64 (scr + (META_OFF + M_NS2)) = 0 := by rw [← hs2]; simp
  have hf2 : ∀ x : UInt64, ¬ inSpan (scr + (META_OFF + M_P)) 24 x → s2.mem x = s.mem x := by
    intro x hx
    unfold inSpan at hx; rw [hPn, h24] at hx
    rw [← hs2, mem_writeU64_outside_span _ _ _ _ (by rw [hNn]; omega)
      (by unfold inSpan; rw [hNn, h8]; omega), ← hs1,
      mem_writeU64_outside_span _ _ _ _ (by rw [hPn]; omega) (by unfold inSpan; rw [hPn, h8]; omega)]
  obtain ⟨d1, d2⟩ := decodeS2_spec scr bp tb body htb hlen hm hnw hd 512 0 rfl (by decide) s2 hm2
    (by rw [hP2]; exact Nat.zero_le _) (by rw [hN2]; exact Nat.zero_le _)
  rw [hP2] at d1 d2
  rw [hN2] at d1
  simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.sub_zero, List.drop_zero, Nat.zero_le,
    ite_true, Nat.add_zero, Nat.zero_add] at d1 d2
  have hspec : ∀ arr, Falcon512.decodeS2 body padded = some arr ↔
      ∃ cs rest, decodeCoeffs 512 (bitsOf body) = some (cs, rest) ∧ rest.any id = false ∧
        ¬ (padded = false ∧ 8 ≤ rest.length) ∧ arr = cs.toArray := by
    intro arr
    unfold Falcon512.decodeS2
    show (match decodeCoeffs 512 (bitsOf body) with
      | none => none
      | some (s2, rest) =>
        if rest.any id then none else if !padded && rest.length ≥ 8 then none else some s2.toArray) = _ ↔ _
    cases hc : decodeCoeffs 512 (bitsOf body) with
    | none => simp
    | some cr =>
      obtain ⟨cs, rest⟩ := cr
      simp only []
      constructor
      · intro h
        split at h
        · simp at h
        · rename_i ha
          split at h
          · simp at h
          · rename_i hp
            simp only [Option.some.injEq] at h
            refine ⟨cs, rest, rfl, (by revert ha; cases rest.any id <;> simp), ?_, h.symm⟩
            intro ⟨h1, h2⟩; apply hp; rw [h1]; simp; omega
      · rintro ⟨cs', rest', e', hz, hnp, rfl⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        rw [if_neg (by rw [hz]; simp), if_neg]
        intro h; apply hnp; cases padded <;> simp at h ⊢ <;> omega
  have hf2' : ∀ x : UInt64, ¬ inSpan (scr + S2_OFF) 4096 x → ¬ inSpan (scr + (META_OFF + M_P)) 24 x →
      ∀ st : SvmState, (∀ y : UInt64, ¬ inSpan (scr + S2_OFF) 4096 y →
        ¬ inSpan (scr + (META_OFF + M_P)) 24 y → st.mem y = s2.mem y) → st.mem x = s.mem x := by
    intro x h1 h2 st hst; rw [hst x h1 h2]; exact hf2 x h2
  cases hdc : Falcon512Verify.decodeS2 scr bp tb 0 s2 with
  | err c s3 =>
    simp only []
    refine ⟨fun r s' h => (by simp at h), fun ⟨arr, ha⟩ => ?_⟩
    exfalso
    obtain ⟨cs, rest, e, -⟩ := (hspec arr).mp ha
    obtain ⟨s', h'⟩ := d2 ⟨cs, rest, e⟩
    rw [hdc] at h'; simp at h'
  | ok u s3 =>
    simp only []
    obtain ⟨cs, rest, e, hPf, hA, hNf, hfr⟩ := d1 u s3 hdc
    have hsuf := decodeCoeffs_suffix _ _ _ _ e
    have hrest : rest = (bitsOf body).drop (s3.readU64 (scr + (META_OFF + M_P))).toNat := by
      rw [List.suffix_iff_eq_drop.mp hsuf, bitsOf_length]
      have hl := hsuf.length_le
      rw [bitsOf_length] at hl
      have : 8 * body.length - rest.length = (s3.readU64 (scr + (META_OFF + M_P))).toNat := by omega
      rw [this]
    have hm3 : SigMem s3 bp body := by
      intro j hj
      rw [← hmem j hj]
      have hj' : (bp + UInt64.ofNat j).toNat = bp.toNat + j := by
        rw [UInt64.toNat_add, ofNat_toNat_small j (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hf2' _ (by unfold inSpan; rw [hj', hS2n, h4096]; omega)
        (by unfold inSpan; rw [hj', hPn, h24]; omega) s3 hfr
    rw [zeroTail_spec s3 bp tb body htb hm3 _ _ rfl, ← hrest]
    have hle : s3.readU64 (scr + (META_OFF + M_P)) ≤ tb := by
      rw [UInt64.le_iff_toNat_le]; omega
    have hsub : (tb - s3.readU64 (scr + (META_OFF + M_P))).toNat = rest.length := by
      rw [UInt64.toNat_sub_of_le _ _ hle]; omega
    cases hany : rest.any id
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hpad : (padded || decide (tb - s3.readU64 (scr + (META_OFF + M_P)) < 8)) = true
      · simp only [hpad, ite_true, SolanaM.pure]
        refine ⟨fun r s' h => ?_, fun _ => ⟨s3, rfl⟩⟩
        have h2 : SvmStep.ok () s3 = SvmStep.ok r s' := h
        have hs : s' = s3 := (SvmStep.ok.inj h2).2.symm
        rw [hs]
        refine ⟨cs.toArray, (hspec _).mpr ⟨cs, rest, e, hany, ?_, rfl⟩, fun n hn => ?_, ?_,
          fun x h1 h2 => hf2' x h1 h2 s3 hfr⟩
        · rintro ⟨hp0, h8r⟩
          rw [hp0] at hpad
          have : tb - s3.readU64 (scr + (META_OFF + M_P)) < 8 := by simpa using hpad
          rw [UInt64.lt_iff_toNat_lt, hsub] at this; exact absurd this (by show ¬ _ < 8; omega)
        · rw [hA n hn]; simp
        · rw [hNf]
      · have hq : (if (padded || decide (tb - s3.readU64 (scr + (META_OFF + M_P)) < 8)) = true then
            SolanaM.pure () else SolanaM.fail E_SIG) s3 = SvmStep.err E_SIG s3 := by
          rw [if_neg hpad]; rfl
        rw [hq]
        refine ⟨fun r s' h => (by simp at h), fun ⟨arr, ha⟩ => ?_⟩
        exfalso
        obtain ⟨cs', rest', e', -, hnp, -⟩ := (hspec arr).mp ha
        rw [e] at e'
        simp only [Option.some.injEq, Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        apply hnp
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hpad
        refine ⟨by simpa using hpad.1, ?_⟩
        have := hpad.2
        rw [UInt64.lt_iff_toNat_lt, hsub] at this
        exact Nat.le_of_not_lt (fun h => this (by show _ < 8; exact h))
    · simp only [ite_true]
      refine ⟨fun r s' h => (by simp at h), fun ⟨arr, ha⟩ => ?_⟩
      exfalso
      obtain ⟨cs', rest', e', hz, -⟩ := (hspec arr).mp ha
      rw [e] at e'
      simp only [Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      rw [hany] at hz; exact Bool.noConfusion hz

end Examples.Falcon512SigRefine

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512SigRefine.")
