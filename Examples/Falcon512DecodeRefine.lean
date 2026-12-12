/-
  Examples.Falcon512DecodeRefine
  Refinement of the on-chain Falcon-512 decoders against the pure reference (work in progress).

  Pure Nat lemmas: the 14-bit big-endian fields of the public key are extracted from 2- or
  3-byte windows exactly as the program does (`field_win`, `t2`, `t3`).
-/
import Examples.Falcon512Refine

set_option autoImplicit false

open LeanSVM LeanSVM.Verify
open Examples.Falcon512Verify Examples.Falcon512Refine

namespace Examples.Falcon512DecodeRefine
open Falcon512


theorem foldl_be (l : List UInt8) : ∀ acc : Nat,
    l.foldl (fun a b => a * 256 + b.toNat) acc = acc * 256 ^ l.length + beNat l := by
  induction l with
  | nil => intro acc; simp [beNat]
  | cons b l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.length_cons, Nat.pow_succ]
    have h2 : beNat (b :: l) = b.toNat * 256 ^ l.length + beNat l := by
      unfold beNat; rw [List.foldl_cons, ih]; simp [beNat]
    rw [h2]
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (256 ^ l.length) 256]
    omega

theorem beNat_append (l1 l2 : List UInt8) :
    beNat (l1 ++ l2) = beNat l1 * 256 ^ l2.length + beNat l2 := by
  unfold beNat
  rw [List.foldl_append, foldl_be]; rfl

theorem beNat_cons (b : UInt8) (l : List UInt8) :
    beNat (b :: l) = b.toNat * 256 ^ l.length + beNat l := by
  unfold beNat; rw [List.foldl_cons, foldl_be]; simp [beNat]

theorem beNat_lt (l : List UInt8) : beNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [beNat]
  | cons b l ih =>
    rw [beNat_cons, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    have : (b.toNat + 1) * 256 ^ l.length ≤ 256 * 256 ^ l.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this
    omega

theorem beNat_window (pre win post : List UInt8) :
    (beNat (pre ++ win ++ post) / 256 ^ post.length) % 256 ^ win.length = beNat win := by
  rw [beNat_append, beNat_append]
  have hp := beNat_lt post
  have hw := beNat_lt win
  have hpos : 0 < 256 ^ post.length := Nat.pow_pos (by decide)
  rw [Nat.mul_comm (beNat pre * 256 ^ win.length + beNat win) _, Nat.mul_add_div hpos,
    Nat.div_eq_of_lt hp, Nat.add_zero, Nat.mul_comm (beNat pre) (256 ^ win.length),
    Nat.mul_add_mod, Nat.mod_eq_of_lt hw]

theorem win_mod (y c m : Nat) (h : c + 14 ≤ m) :
    (y >>> c) % 16384 = ((y % 2 ^ m) >>> c) % 16384 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h14 : (16384 : Nat) = 2 ^ 14 := by decide
  rw [h14]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < 14
  · simp [hj, show c + j < m by omega]
  · simp [hj]

theorem field_win (pre win post : List UInt8) (hlen : (pre ++ win ++ post).length = 896)
    (i : Nat) (hi : i < 512) (hpre : pre.length = 14 * i / 8)
    (hw : 14 * i % 8 + 14 ≤ 8 * win.length) :
    (beNat (pre ++ win ++ post) >>> (14 * (511 - i))) % 16384 =
      (beNat win >>> (8 * win.length - 14 - 14 * i % 8)) % 16384 := by
  simp only [List.length_append] at hlen
  have hdm := Nat.div_add_mod (14 * i) 8
  have hs : 14 * (511 - i) = 8 * post.length + (8 * win.length - 14 - 14 * i % 8) := by omega
  rw [hs, Nat.shiftRight_add]
  have h1 : beNat (pre ++ win ++ post) >>> (8 * post.length) =
      beNat (pre ++ win ++ post) / 256 ^ post.length := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  have h2 : (256 : Nat) ^ win.length = 2 ^ (8 * win.length) := by
    rw [Nat.pow_mul]
  rw [h1, win_mod _ _ (8 * win.length) (by omega), ← h2, beNat_window]

theorem t2 (b0 b1 : UInt8) (r : UInt64) (hr : r.toNat ≤ 2) :
    ((((b0.toUInt64 <<< 8) ||| b1.toUInt64) >>> (2 - r)) &&& 0x3FFF).toNat =
      ((b0.toNat * 256 + b1.toNat) >>> (2 - r.toNat)) % 16384 := by
  have hr2 : r ≤ 2 := by rw [UInt64.le_iff_toNat_le]; exact hr
  have hsub : (2 - r).toNat = 2 - r.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hr2]; rfl
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, hsub]
  have h8 : UInt64.toNat 8 = 8 := rfl
  have hm : UInt64.toNat 16383 = 2 ^ 14 - 1 := rfl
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
  have : (2 - r.toNat) % 64 = 2 - r.toNat := Nat.mod_eq_of_lt (by omega)
  rw [this]

set_option maxRecDepth 4000 in
theorem t3 (b0 b1 b2 : UInt8) (r : UInt64) (hr : r.toNat ≤ 10) :
    ((((b0.toUInt64 <<< 16) ||| (b1.toUInt64 <<< 8) ||| b2.toUInt64) >>> (10 - r)) &&& 0x3FFF).toNat =
      ((b0.toNat * 65536 + b1.toNat * 256 + b2.toNat) >>> (10 - r.toNat)) % 16384 := by
  have hr2 : r ≤ 10 := by rw [UInt64.le_iff_toNat_le]; exact hr
  have hsub : (10 - r).toNat = 10 - r.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hr2]; rfl
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, hsub]
  have h16 : UInt64.toNat 16 = 16 := rfl
  have h8 : UInt64.toNat 8 = 8 := rfl
  have hm : UInt64.toNat 16383 = 2 ^ 14 - 1 := rfl
  have hb0 : b0.toNat < 256 := b0.toNat_lt
  have hb1 : b1.toNat < 256 := b1.toNat_lt
  have hb2 : b2.toNat < 256 := b2.toNat_lt
  have e1 : b0.toNat <<< (UInt64.toNat 16 % 64) % 2 ^ 64 = b0.toNat * 65536 := by
    rw [h16]
    show b0.toNat <<< 16 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 16 = 65536 from rfl]; apply Nat.mod_eq_of_lt; omega
  have e2 : b1.toNat <<< (UInt64.toNat 8 % 64) % 2 ^ 64 = b1.toNat * 256 := by
    rw [h8]
    show b1.toNat <<< 8 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 8 = 256 from rfl]; apply Nat.mod_eq_of_lt; omega
  have e3 : b0.toNat * 65536 ||| b1.toNat * 256 = b0.toNat * 65536 + b1.toNat * 256 := by
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 16) (b := b1.toNat * 256) (by omega) b0.toNat
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 16 = 65536 from rfl] at this
    exact this.symm
  have e4 : (b0.toNat * 65536 + b1.toNat * 256) ||| b2.toNat =
      b0.toNat * 65536 + b1.toNat * 256 + b2.toNat := by
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := b2.toNat) (by omega) (b0.toNat * 256 + b1.toNat)
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 8 = 256 from rfl] at this
    have h5 : (b0.toNat * 256 + b1.toNat) * 256 = b0.toNat * 65536 + b1.toNat * 256 := by omega
    rw [h5] at this
    exact this.symm
  rw [e1, e2, e3, e4, hm, Nat.and_two_pow_sub_one_eq_mod]
  have : (10 - r.toNat) % 64 = 10 - r.toNat := Nat.mod_eq_of_lt (by omega)
  rw [this]

/-- The 14-bit field `i` of a public-key body, as the specification defines it. -/
def fieldAt (body : List UInt8) (i : Nat) : Nat :=
  (beNat body >>> (14 * (511 - i))) % 16384

theorem pkFields_eq (body : List UInt8) :
    pkFields body = (List.range 512).map (fieldAt body) := rfl

theorem body_split2 (body : List UInt8) (k : Nat) (h : k + 2 ≤ body.length) :
    body.take k ++ [body[k]!, body[k + 1]!] ++ body.drop (k + 2) = body := by
  have h0 : k < body.length := by omega
  have h1 : k + 1 < body.length := by omega
  have hd : body.drop k = body[k] :: body[k + 1] :: body.drop (k + 2) := by
    rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1]
  rw [getElem!_pos body k h0, getElem!_pos body (k + 1) h1]
  have h3 := List.take_append_drop k body
  rw [hd] at h3
  simp [List.append_assoc]

theorem body_split3 (body : List UInt8) (k : Nat) (h : k + 3 ≤ body.length) :
    body.take k ++ [body[k]!, body[k + 1]!, body[k + 2]!] ++ body.drop (k + 3) = body := by
  have h0 : k < body.length := by omega
  have h1 : k + 1 < body.length := by omega
  have h2 : k + 2 < body.length := by omega
  have hd : body.drop k = body[k] :: body[k + 1] :: body[k + 2] :: body.drop (k + 3) := by
    rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2]
  rw [getElem!_pos body k h0, getElem!_pos body (k + 1) h1, getElem!_pos body (k + 2) h2]
  have h3 := List.take_append_drop k body
  rw [hd] at h3
  simp [List.append_assoc]

theorem field_bytes2 (body : List UInt8) (hlen : body.length = 896) (i : Nat) (hi : i < 512)
    (hr : 14 * i % 8 ≤ 2) :
    fieldAt body i = ((body[14 * i / 8]!.toNat * 256 + body[14 * i / 8 + 1]!.toNat) >>>
      (2 - 14 * i % 8)) % 16384 := by
  have hsp := body_split2 body (14 * i / 8) (by omega)
  have hlen' : (body.take (14 * i / 8) ++ [body[14 * i / 8]!, body[14 * i / 8 + 1]!] ++
      body.drop (14 * i / 8 + 2)).length = 896 := by rw [hsp]; exact hlen
  have := field_win (body.take (14 * i / 8)) [body[14 * i / 8]!, body[14 * i / 8 + 1]!]
    (body.drop (14 * i / 8 + 2)) hlen' i hi (by simp; omega) (by simp; omega)
  rw [hsp] at this
  unfold fieldAt
  rw [this]
  simp [beNat]

theorem field_bytes3 (body : List UInt8) (hlen : body.length = 896) (i : Nat) (hi : i < 512)
    (hr : ¬ 14 * i % 8 ≤ 2) :
    fieldAt body i = ((body[14 * i / 8]!.toNat * 65536 + body[14 * i / 8 + 1]!.toNat * 256 +
      body[14 * i / 8 + 2]!.toNat) >>> (10 - 14 * i % 8)) % 16384 := by
  have hsp := body_split3 body (14 * i / 8) (by omega)
  have hlen' : (body.take (14 * i / 8) ++
      [body[14 * i / 8]!, body[14 * i / 8 + 1]!, body[14 * i / 8 + 2]!] ++
      body.drop (14 * i / 8 + 3)).length = 896 := by rw [hsp]; exact hlen
  have := field_win (body.take (14 * i / 8))
    [body[14 * i / 8]!, body[14 * i / 8 + 1]!, body[14 * i / 8 + 2]!]
    (body.drop (14 * i / 8 + 3)) hlen' i hi (by simp; omega) (by simp; omega)
  rw [hsp] at this
  unfold fieldAt
  rw [this]
  simp [beNat]
  have key : ∀ a b c : Nat, (a * 256 + b) * 256 + c = a * 65536 + b * 256 + c := by
    intros; omega
  rw [key]

/-- Bytes `pk[0..896)` of the program's input hold the public-key body. -/
def BodyMem (s : SvmState) (pk : UInt64) (body : List UInt8) : Prop :=
  ∀ j, j < 896 → s.readU8 (pk + UInt64.ofNat j) = body[j]!

theorem BodyMem_write (s : SvmState) (pk a v : UInt64) (body : List UInt8)
    (hnw : pk.toNat + 896 ≤ 2 ^ 64) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ pk.toNat ∨ pk.toNat + 896 ≤ a.toNat) (h : BodyMem s pk body) :
    BodyMem (s.writeU64 a v) pk body := by
  intro j hj
  have hj' : (pk + UInt64.ofNat j).toNat = pk.toNat + j := by
    rw [UInt64.toNat_add, ofNat_toNat_small j (by omega), Nat.mod_eq_of_lt (by omega)]
  have := mem_writeU64_outside_span s a (pk + UInt64.ofNat j) v ha (by
    intro hin; unfold inSpan at hin
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hj', h8] at hin; omega)
  have h' : s.mem (pk + UInt64.ofNat j) = body[j]! := h j hj
  show (s.writeU64 a v).mem (pk + UInt64.ofNat j) = _
  rw [this]; exact h'

set_option maxRecDepth 8000 in
theorem decodePk_spec (scr pk : UInt64) (body : List UInt8) (hF : Fits scr H_OFF)
    (hlen : body.length = 896) (hnw : pk.toNat + 896 ≤ 2 ^ 64)
    (hd : (scr + H_OFF).toNat + 4096 ≤ pk.toNat ∨ pk.toNat + 896 ≤ (scr + H_OFF).toNat) :
    ∀ F (i : UInt64), 512 - i.toNat = F → i.toNat ≤ 512 → ∀ (s : SvmState),
      BodyMem s pk body →
      (∀ (r : Unit) (s' : SvmState), Falcon512Verify.decodePk scr pk i s = .ok r s' →
        (∀ k, i.toNat ≤ k → k < 512 → fieldAt body k < 12289) ∧
        (∀ n, n < 512 → A s' scr H_OFF n =
          if i.toNat ≤ n then fieldAt body n else A s scr H_OFF n)) ∧
      ((∀ k, i.toNat ≤ k → k < 512 → fieldAt body k < 12289) →
        ∃ s', Falcon512Verify.decodePk scr pk i s = .ok () s') := by
  intro F
  induction F with
  | zero =>
    intro i hF0 hi s hmem
    have hige : ¬ i < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    rw [Falcon512Verify.decodePk.eq_1]
    simp only [hige, ite_false]
    refine ⟨fun r s' h => ?_, fun _ => ⟨s, rfl⟩⟩
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs
    exact ⟨fun k hk1 hk2 => by omega, fun n hn => by rw [ite_eq_right (by omega)]⟩
  | succ F ih =>
    intro i hF0 hi s hmem
    have hilt : i < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    have hi512 : i.toNat < 512 := UInt64.lt_iff_toNat_lt.mp hilt
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hw : ia scr H_OFF i = ia scr H_OFF (UInt64.ofNat i.toNat) := by rw [← lvl_ofNat i]
    -- one iteration, for whichever value `V` the program decoded
    have step : ∀ (V : UInt64), V.toNat = fieldAt body i.toNat →
        (∀ (r : Unit) (s' : SvmState),
          ((SolanaM.bind (if decide (V < Q) = true then SolanaM.pure () else SolanaM.fail E_PK)
            (fun _ => SolanaM.bind (rawStoreU64 (ia scr H_OFF i) V)
              (fun _ => Falcon512Verify.decodePk scr pk (i + 1)))) s) = SvmStep.ok r s' →
          (∀ k, i.toNat ≤ k → k < 512 → fieldAt body k < 12289) ∧
          (∀ n, n < 512 → A s' scr H_OFF n =
            if i.toNat ≤ n then fieldAt body n else A s scr H_OFF n)) ∧
        ((∀ k, i.toNat ≤ k → k < 512 → fieldAt body k < 12289) →
          ∃ s', ((SolanaM.bind (if decide (V < Q) = true then SolanaM.pure () else SolanaM.fail E_PK)
            (fun _ => SolanaM.bind (rawStoreU64 (ia scr H_OFF i) V)
              (fun _ => Falcon512Verify.decodePk scr pk (i + 1)))) s) = SvmStep.ok () s') := by
      intro V hV
      simp only [SolanaM.bind, rawStoreU64]
      by_cases hlt : V < Q
      · have hq : (if decide (V < Q) = true then SolanaM.pure () else SolanaM.fail E_PK) s =
            SvmStep.ok () s := by simp [hlt, SolanaM.pure]
        simp only [hq]
        rw [hw]
        generalize hs1 : s.writeU64 (ia scr H_OFF (UInt64.ofNat i.toNat)) V = s1
        have hfv : fieldAt body i.toNat < 12289 := by
          rw [← hV]; exact UInt64.lt_iff_toNat_lt.mp hlt
        have hA1 : ∀ n, n < 512 → A s1 scr H_OFF n =
            if n = i.toNat then V.toNat else A s scr H_OFF n := by
          intro n hn; rw [← hs1]; exact A_write _ _ _ hF _ hi512 _ _ hn
        have hmem1 : BodyMem s1 pk body := by
          rw [← hs1]
          have hF' := hF; unfold Fits at hF'
          have hia := ia_toNat scr H_OFF hF i.toNat hi512
          have hsb : (scr + H_OFF).toNat = scr.toNat + H_OFF.toNat := by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; have := H_OFF.toNat_lt; omega
          apply BodyMem_write s pk _ _ body hnw (by rw [hia]; omega) _ hmem
          rw [hia]; rw [hsb] at hd; omega
        obtain ⟨ih1, ih2⟩ := ih (i + 1) (by omega) (by omega) s1 hmem1
        refine ⟨fun r s' h => ?_, fun hall => ?_⟩
        · obtain ⟨c1, c2⟩ := ih1 r s' h
          refine ⟨fun k hk1 hk2 => ?_, fun n hn => ?_⟩
          · by_cases hki : k = i.toNat
            · subst hki; exact hfv
            · exact c1 k (by rw [hi1]; omega) hk2
          · rw [c2 n hn, hi1, hA1 n hn]
            by_cases c : i.toNat + 1 ≤ n
            · rw [ite_eq_left c, ite_eq_left (show i.toNat ≤ n by omega)]
            · rw [ite_eq_right c]
              by_cases c' : n = i.toNat
              · subst c'; rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl _), hV]
              · rw [ite_eq_right c', ite_eq_right (show ¬ i.toNat ≤ n by omega)]
        · exact ih2 (fun k hk1 hk2 => hall k (by rw [hi1] at hk1; omega) hk2)
      · have hfv : ¬ fieldAt body i.toNat < 12289 := by
          rw [← hV]; intro h; exact hlt (UInt64.lt_iff_toNat_lt.mpr h)
        have hq : (if decide (V < Q) = true then SolanaM.pure () else SolanaM.fail E_PK) s =
            SvmStep.err E_PK s := by simp [hlt, SolanaM.fail]
        rw [hq]
        exact ⟨fun r s' h => (by simp at h), fun hall => absurd (hall _ (Nat.le_refl _) hi512) hfv⟩
    rw [Falcon512Verify.decodePk.eq_1]
    simp only [hilt, ite_true, bind, SolanaM.bind, pure, SolanaM.pure, SolanaM.require, loadU8,
      rawLoadU8, stw, storeU64, rawStoreU64, ia_eq]
    have hbp : (14 * i).toNat = 14 * i.toNat := by
      rw [UInt64.toNat_mul]; show 14 * i.toNat % _ = _; apply Nat.mod_eq_of_lt; omega
    have hkk : ((14 * i) >>> 3).toNat = 14 * i.toNat / 8 := by
      rw [UInt64.toNat_shiftRight, hbp]
      show _ >>> (3 % 64) = _
      rw [Nat.shiftRight_eq_div_pow]
    have hrn : (14 * i &&& 7).toNat = 14 * i.toNat % 8 := by
      rw [UInt64.toNat_and, hbp]
      show _ &&& 2 ^ 3 - 1 = _
      exact Nat.and_two_pow_sub_one_eq_mod _ 3
    have hbyte : ∀ a : UInt64, a.toNat < 896 → s.readU8 (pk + a) = body[a.toNat]! := by
      intro a ha
      have := hmem a.toNat ha
      rwa [← lvl_ofNat a] at this
    have hk1 : ((14 * i) >>> 3 + 1).toNat = 14 * i.toNat / 8 + 1 := by
      rw [UInt64.toNat_add, hkk, show (1 : UInt64).toNat = 1 from rfl]
      apply Nat.mod_eq_of_lt; omega
    have hB0 : s.readU8 (pk + (14 * i) >>> 3) = body[14 * i.toNat / 8]! := by
      rw [hbyte _ (by rw [hkk]; omega), hkk]
    have hB1 : s.readU8 (pk + ((14 * i) >>> 3 + 1)) = body[14 * i.toNat / 8 + 1]! := by
      rw [hbyte _ (by rw [hk1]; omega), hk1]
    by_cases hr : 14 * i &&& 7 ≤ 2
    · have hr' : 14 * i.toNat % 8 ≤ 2 := by
        have := UInt64.le_iff_toNat_le.mp hr
        rw [hrn] at this; exact this
      simp only [hr, ite_true]
      suffices hV : ((((s.readU8 (pk + (14 * i) >>> 3)).toUInt64 <<< 8 ||| (s.readU8 (pk + ((14 * i) >>> 3 + 1))).toUInt64) >>> (2 - (14 * i &&& 7)) &&& 16383)).toNat = fieldAt body i.toNat by
        exact step _ hV
      rw [t2 _ _ _ (by rw [hrn]; exact hr'), hB0, hB1, hrn,
        field_bytes2 body hlen i.toNat hi512 hr']
    · have hr' : ¬ 14 * i.toNat % 8 ≤ 2 := by
        intro h2; apply hr
        rw [UInt64.le_iff_toNat_le, hrn]; exact h2
      simp only [hr, ite_false]
      simp only [bind, SolanaM.bind, pure, SolanaM.pure, SolanaM.require, loadU8, rawLoadU8, stw, storeU64, rawStoreU64, ia_eq]
      have hk2 : ((14 * i) >>> 3 + 2).toNat = 14 * i.toNat / 8 + 2 := by
        rw [UInt64.toNat_add, hkk, show (2 : UInt64).toNat = 2 from rfl]
        apply Nat.mod_eq_of_lt; omega
      have hB2 : s.readU8 (pk + ((14 * i) >>> 3 + 2)) = body[14 * i.toNat / 8 + 2]! := by
        rw [hbyte _ (by rw [hk2]; omega), hk2]
      suffices hV : ((((s.readU8 (pk + (14 * i) >>> 3)).toUInt64 <<< 16 ||| (s.readU8 (pk + ((14 * i) >>> 3 + 1))).toUInt64 <<< 8 ||| (s.readU8 (pk + ((14 * i) >>> 3 + 2))).toUInt64) >>> (10 - (14 * i &&& 7)) &&& 16383)).toNat = fieldAt body i.toNat by
        exact step _ hV
      rw [t3 _ _ _ _ (by rw [hrn]; omega), hB0, hB1, hB2, hrn,
        field_bytes3 body hlen i.toNat hi512 hr']

theorem pkFields_all (body : List UInt8) :
    (pkFields body).all (· < q) = true ↔ ∀ k, k < 512 → fieldAt body k < 12289 := by
  rw [pkFields_eq, List.all_eq_true]
  constructor
  · intro h k hk
    have := h (fieldAt body k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    exact of_decide_eq_true this
  · intro h x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true (h k (List.mem_range.mp hk))

/-- **The on-chain public-key decoder refines the spec's body check.**  Starting from
`i = 0` on a state holding the 896 body bytes, the program succeeds exactly when every
spec field is below `q`, and then leaves the spec's coefficients in the `H` array. -/
theorem decodePk_refines (scr pk : UInt64) (body : List UInt8) (hF : Fits scr H_OFF)
    (hlen : body.length = 896) (hnw : pk.toNat + 896 ≤ 2 ^ 64)
    (hd : (scr + H_OFF).toNat + 4096 ≤ pk.toNat ∨ pk.toNat + 896 ≤ (scr + H_OFF).toNat)
    (s : SvmState) (hmem : BodyMem s pk body) :
    (∀ (r : Unit) (s' : SvmState), Falcon512Verify.decodePk scr pk 0 s = .ok r s' →
      (pkFields body).all (· < q) = true ∧
      ∀ n, n < 512 → A s' scr H_OFF n = (pkFields body)[n]!) ∧
    ((pkFields body).all (· < q) = true →
      ∃ s', Falcon512Verify.decodePk scr pk 0 s = .ok () s') := by
  obtain ⟨h1, h2⟩ := decodePk_spec scr pk body hF hlen hnw hd 512 0 rfl (by simp) s hmem
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [z] at h1 h2
  refine ⟨fun r s' h => ?_, fun h => h2 (fun k _ hk => (pkFields_all body).mp h k hk)⟩
  obtain ⟨c1, c2⟩ := h1 r s' h
  refine ⟨(pkFields_all body).mpr (fun k hk => c1 k (Nat.zero_le _) hk), fun n hn => ?_⟩
  rw [c2 n hn, ite_eq_left (Nat.zero_le _), pkFields_eq]
  simp [List.getElem!_eq_getElem?_getD, hn]

end Examples.Falcon512DecodeRefine

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512DecodeRefine.")

