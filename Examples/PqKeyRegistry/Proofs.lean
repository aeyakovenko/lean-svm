/-
  Examples.PqKeyRegistry.Proofs
  The program computes the spec. For any registry account and instruction above the stack pointer
  (as in the SVM memory map), `checkKey` succeeds, or fails with an error code, exactly as
  `Spec.check Sha256.hash` does on the bytes it reads. With `Spec.binding`, a successful check against
  an honestly registered root carries the committed key, or two different inputs with the same
  SHA-256 digest.
-/
import Examples.PqKeyRegistry.Spec
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify

namespace Examples.PqKeyRegistry.Proofs
open Examples.PqKeyRegistry.Spec

/-! ### Words and bytes -/

theorem toNat_add_lit {a c : UInt64} {k : Nat} (hc : c.toNat = k) (h : a.toNat + k < 2 ^ 64) :
    (a + c).toNat = a.toNat + k := by
  rw [UInt64.toNat_add, hc, Nat.mod_eq_of_lt h]

theorem add_cancel_beq (a k c : UInt64) : (a + k == a + c) = (k == c) := by
  by_cases h : k = c
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr (fun e => h ((UInt64.add_right_inj a).mp e)),
      beq_eq_false_iff_ne.mpr h]

/-- The byte `writeU64` leaves at `a + k`. -/
theorem mem_writeU64_at (s : SvmState) (a v k : UInt64) :
    (s.writeU64 a v).mem (a + k) =
      if k == 7 then (v >>> 56).toUInt8 else if k == 6 then (v >>> 48).toUInt8
      else if k == 5 then (v >>> 40).toUInt8 else if k == 4 then (v >>> 32).toUInt8
      else if k == 3 then (v >>> 24).toUInt8 else if k == 2 then (v >>> 16).toUInt8
      else if k == 1 then (v >>> 8).toUInt8 else if k == 0 then v.toUInt8
      else s.mem (a + k) := by
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only
  have e7 : (a + k == a + 4 + 2 + 1) = (k == 7) := by
    rw [UInt64.add_assoc, UInt64.add_assoc]; exact add_cancel_beq a k 7
  have e6 : (a + k == a + 4 + 2) = (k == 6) := by rw [UInt64.add_assoc]; exact add_cancel_beq a k 6
  have e5 : (a + k == a + 4 + 1) = (k == 5) := by rw [UInt64.add_assoc]; exact add_cancel_beq a k 5
  have e4 : (a + k == a + 4) = (k == 4) := add_cancel_beq a k 4
  have e3 : (a + k == a + 2 + 1) = (k == 3) := by rw [UInt64.add_assoc]; exact add_cancel_beq a k 3
  have e2 : (a + k == a + 2) = (k == 2) := add_cancel_beq a k 2
  have e1 : (a + k == a + 1) = (k == 1) := add_cancel_beq a k 1
  have e0 : (a + k == a) = (k == 0) := by
    conv => lhs; rhs; rw [← UInt64.add_zero a]
    exact add_cancel_beq a k 0
  have b7 : (((v >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 56).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) < 32 by omega,
      show 32 + (16 + (8 + i)) = 56 + i by omega]
  have b6 : ((v >>> 32).toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 48).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 16 + i < 32 by omega, show 32 + (16 + i) = 48 + i by omega]
  have b5 : ((v >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 40).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 32 + (8 + i) = 40 + i by omega]
  have b4 : (v >>> 32).toUInt32.toUInt16.toUInt8 = (v >>> 32).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  have b3 : ((v.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 24).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) = 24 + i by omega, show 24 + i < 32 by omega]
  have b2 : (v.toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 16 + i < 32 by omega]
  have b1 : (v.toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega]
  have b0 : v.toUInt32.toUInt16.toUInt8 = v.toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  simp only [e7, e6, e5, e4, e3, e2, e1, e0, b7, b6, b5, b4, b3, b2, b1, b0]

/-- `writeU64` stores its word little-endian. -/
theorem readBytes_writeU64 (s : SvmState) (p w : UInt64) :
    (s.writeU64 p w).readBytes p 8 = u64le w := by
  have m := mem_writeU64_at s p w
  have h0 : (s.writeU64 p w).mem p = w.toUInt8 := by
    have := m 0; rw [UInt64.add_zero] at this; simpa using this
  have h1 : (s.writeU64 p w).mem (p + 1) = (w >>> 8).toUInt8 := by simpa using m 1
  have h2 : (s.writeU64 p w).mem (p + 2) = (w >>> 16).toUInt8 := by simpa using m 2
  have h3 : (s.writeU64 p w).mem (p + 3) = (w >>> 24).toUInt8 := by simpa using m 3
  have h4 : (s.writeU64 p w).mem (p + 4) = (w >>> 32).toUInt8 := by simpa using m 4
  have h5 : (s.writeU64 p w).mem (p + 5) = (w >>> 40).toUInt8 := by simpa using m 5
  have h6 : (s.writeU64 p w).mem (p + 6) = (w >>> 48).toUInt8 := by simpa using m 6
  have h7 : (s.writeU64 p w).mem (p + 7) = (w >>> 56).toUInt8 := by simpa using m 7
  simp only [SvmState.readBytes, SvmState.readU8, UInt64.add_assoc, UInt64.reduceAdd,
    h0, h1, h2, h3, h4, h5, h6, h7, u64le]

theorem readBytes_append (s : SvmState) (p : UInt64) (m n : Nat) :
    s.readBytes p (m + n) = s.readBytes p m ++ s.readBytes (p + UInt64.ofNat m) n := by
  induction m generalizing p with
  | zero => simp [SvmState.readBytes]
  | succ m ih =>
    rw [Nat.add_right_comm, SvmState.readBytes, SvmState.readBytes, ih, List.cons_append]
    have : p + 1 + UInt64.ofNat m = p + UInt64.ofNat (m + 1) := by grind
    rw [this]

theorem readBytes_take (s : SvmState) (p : UInt64) :
    ∀ {m n : Nat}, m ≤ n → (s.readBytes p n).take m = s.readBytes p m
  | 0, _, _ => by simp [SvmState.readBytes]
  | m + 1, n + 1, h => by
    simp only [SvmState.readBytes, List.take_succ_cons]
    rw [readBytes_take s (p + 1) (by omega)]
  | _ + 1, 0, h => by omega

theorem readBytes_length (s : SvmState) (p : UInt64) (n : Nat) : (s.readBytes p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [SvmState.readBytes, ih]

theorem writeBytes_stackSp (s : SvmState) (a : UInt64) (bs : List UInt8) :
    (s.writeBytes a bs).stackSp = s.stackSp := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes]; rw [ih]; rfl

theorem mem_writeU64_out {s : SvmState} {a x v : UInt64} (hnw : a.toNat + 8 ≤ 2 ^ 64)
    (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) : (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_span s a x v hnw (by
    unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)

theorem readU64_writeU64_other {s : SvmState} {a b v : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hb : b.toNat + 8 ≤ 2 ^ 64) (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU64 a v).readU64 b = s.readU64 b :=
  readU64_writeU64_disjoint_span s a b v ha hb (by
    unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; omega)

/-- Reads of a span see only the bytes in it. -/
theorem readBytes_frame {s1 s2 : SvmState} {p : UInt64} {n : Nat} (hnw : p.toNat + n ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + n → s1.mem x = s2.mem x) :
    s1.readBytes p n = s2.readBytes p n :=
  SvmState.readBytes_eq_of_mem_eq s1 s2 p n hnw h

theorem sysSha256_ok (s : SvmState) (vp vl rp : UInt64) (hrp : rp ≠ 0) (hvp : vp ≠ 0)
    (hal : vp.toNat % 8 = 0) (hvl : vl ≤ 20000) :
    sysSha256 vp vl rp s = .ok 0 (s.writeBytes rp (Sha256.hash (s.readSliceVec vp vl.toNat))) := by
  unfold sysSha256
  have h1 : (rp == 0) = false := beq_false_of_ne hrp
  have h2 : (vp == 0) = false := beq_false_of_ne hvp
  have h4 : decide (vl > 20000) = false := decide_eq_false (UInt64.not_lt.mpr hvl)
  simp [h1, h2, h4, hal]

/-- The digest `sol_sha256` leaves in `out`, and the bytes it leaves alone. -/
theorem digest_written (s : SvmState) (out : UInt64) (m : List UInt8) (hoW : out.toNat + 32 ≤ 2 ^ 64) :
    (s.writeBytes out (Sha256.hash m)).readBytes out 32 = Sha256.hash m ∧
    ∀ x : UInt64, (x.toNat < out.toNat ∨ out.toNat + 32 ≤ x.toNat) →
      (s.writeBytes out (Sha256.hash m)).mem x = s.mem x := by
  have hl := Sha256.hash_length m
  refine ⟨?_, fun x hx => SvmState.writeBytes_mem_outside s out _ x (by omega) (by omega)⟩
  have := SvmState.readBytes_writeBytes_same s out (Sha256.hash m) (by omega)
  rwa [hl] at this

/-! ### The three hash steps

Each writes its slice descriptors into the 64-byte buffer `desc`, calls `sol_sha256`, and leaves
every byte outside `desc` and the 32-byte digest at `out` as it was. -/

section HashSteps
variable (s : SvmState) (desc out : UInt64)

theorem hash1_ok (a la : UInt64)
    (hd0 : desc ≠ 0) (hdA : desc.toNat % 8 = 0) (hdW : desc.toNat + 64 ≤ 2 ^ 64)
    (ho0 : out ≠ 0) (hoW : out.toNat + 32 ≤ 2 ^ 64)
    (ha : a.toNat + la.toNat ≤ 2 ^ 64)
    (hda : a.toNat + la.toNat ≤ desc.toNat ∨ desc.toNat + 64 ≤ a.toNat) :
    ∃ s', hash1 desc a la out s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      (∀ x : UInt64, (x.toNat < desc.toNat ∨ desc.toNat + 64 ≤ x.toNat) →
        (x.toNat < out.toNat ∨ out.toNat + 32 ≤ x.toNat) → s'.mem x = s.mem x) ∧
      s'.readBytes out 32 = Sha256.hash (s.readBytes a la.toNat) := by
  have hz : desc + 0 = desc := UInt64.add_zero desc
  have e8 := toNat_add_lit (a := desc) (c := 8) (k := 8) rfl (by omega)
  have hfr : ∀ x : UInt64, (x.toNat < desc.toNat ∨ desc.toNat + 64 ≤ x.toNat) →
      ((s.writeU64 desc a).writeU64 (desc + 8) la).mem x = s.mem x := by
    intro x hx
    rw [mem_writeU64_out, mem_writeU64_out] <;> omega
  have r : ∀ (p : UInt64) (n : Nat), p.toNat + n ≤ 2 ^ 64 →
      (p.toNat + n ≤ desc.toNat ∨ desc.toNat + 64 ≤ p.toNat) →
      ((s.writeU64 desc a).writeU64 (desc + 8) la).readBytes p n = s.readBytes p n :=
    fun p n hw hd => readBytes_frame hw (fun x h1 h2 => hfr x (by omega))
  have hvec : ((s.writeU64 desc a).writeU64 (desc + 8) la).readSliceVec desc (1 : UInt64).toNat =
      s.readBytes a la.toNat := by
    simp (disch := omega) only [show (1 : UInt64).toNat = 1 from rfl, SvmState.readSliceVec,
      readU64_writeU64_same', readU64_writeU64_other, List.append_nil, r]
  have hsha := sysSha256_ok ((s.writeU64 desc a).writeU64 (desc + 8) la) desc 1 out ho0 hd0 hdA
    (by decide)
  refine ⟨((s.writeU64 desc a).writeU64 (desc + 8) la).writeBytes out
      (Sha256.hash (((s.writeU64 desc a).writeU64 (desc + 8) la).readSliceVec desc (1 : UInt64).toNat)),
      ?_, ?_, fun x h1 h2 => ?_, ?_⟩
  · unfold hash1
    simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64, LeanSVM.sha256, hz, hsha, SolanaM.require,
      beq_self_eq_true, ↓reduceIte, SolanaM.pure]
  · simp [writeBytes_stackSp]
  · rw [(digest_written _ _ _ hoW).2 x h2, hfr x h1]
  · rw [(digest_written _ _ _ hoW).1, hvec]

theorem hash3_ok (a la b lb c lc : UInt64)
    (hd0 : desc ≠ 0) (hdA : desc.toNat % 8 = 0) (hdW : desc.toNat + 64 ≤ 2 ^ 64)
    (ho0 : out ≠ 0) (hoW : out.toNat + 32 ≤ 2 ^ 64)
    (ha : a.toNat + la.toNat ≤ 2 ^ 64) (hb : b.toNat + lb.toNat ≤ 2 ^ 64)
    (hc : c.toNat + lc.toNat ≤ 2 ^ 64)
    (hda : a.toNat + la.toNat ≤ desc.toNat ∨ desc.toNat + 64 ≤ a.toNat)
    (hdb : b.toNat + lb.toNat ≤ desc.toNat ∨ desc.toNat + 64 ≤ b.toNat)
    (hdc : c.toNat + lc.toNat ≤ desc.toNat ∨ desc.toNat + 64 ≤ c.toNat) :
    ∃ s', hash3 desc a la b lb c lc out s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      (∀ x : UInt64, (x.toNat < desc.toNat ∨ desc.toNat + 64 ≤ x.toNat) →
        (x.toNat < out.toNat ∨ out.toNat + 32 ≤ x.toNat) → s'.mem x = s.mem x) ∧
      s'.readBytes out 32 =
        Sha256.hash (s.readBytes a la.toNat ++ s.readBytes b lb.toNat ++ s.readBytes c lc.toNat) := by
  have hz : desc + 0 = desc := UInt64.add_zero desc
  have e8 := toNat_add_lit (a := desc) (c := 8) (k := 8) rfl (by omega)
  have e16 := toNat_add_lit (a := desc) (c := 16) (k := 16) rfl (by omega)
  have e24 := toNat_add_lit (a := desc) (c := 24) (k := 24) rfl (by omega)
  have e32 := toNat_add_lit (a := desc) (c := 32) (k := 32) rfl (by omega)
  have e40 := toNat_add_lit (a := desc) (c := 40) (k := 40) rfl (by omega)
  have hfr : ∀ x : UInt64, (x.toNat < desc.toNat ∨ desc.toNat + 64 ≤ x.toNat) →
      ((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16) b).writeU64
        (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).mem x = s.mem x := by
    intro x hx
    rw [mem_writeU64_out, mem_writeU64_out, mem_writeU64_out, mem_writeU64_out, mem_writeU64_out,
      mem_writeU64_out] <;> omega
  have r : ∀ (p : UInt64) (n : Nat), p.toNat + n ≤ 2 ^ 64 →
      (p.toNat + n ≤ desc.toNat ∨ desc.toNat + 64 ≤ p.toNat) →
      ((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16) b).writeU64
        (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).readBytes p n =
        s.readBytes p n :=
    fun p n hw hd => readBytes_frame hw (fun x h1 h2 => hfr x (by omega))
  have hvec : ((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16) b).writeU64
        (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).readSliceVec desc
        (3 : UInt64).toNat =
      s.readBytes a la.toNat ++ s.readBytes b lb.toNat ++ s.readBytes c lc.toNat := by
    simp (disch := omega) only [show (3 : UInt64).toNat = 3 from rfl, SvmState.readSliceVec,
      UInt64.add_assoc, UInt64.reduceAdd, readU64_writeU64_same', readU64_writeU64_other,
      List.append_nil, r, List.append_assoc]
  have hsha := sysSha256_ok ((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16)
    b).writeU64 (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc) desc 3 out ho0 hd0
    hdA (by decide)
  refine ⟨((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16) b).writeU64 (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).writeBytes out
      (Sha256.hash (((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16) b).writeU64 (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).readSliceVec desc (3 : UInt64).toNat)),
      ?_, ?_, fun x h1 h2 => ?_, ?_⟩
  · unfold hash3
    simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64, LeanSVM.sha256, hz, hsha, SolanaM.require,
      beq_self_eq_true, ↓reduceIte, SolanaM.pure]
  · simp [writeBytes_stackSp]
  · rw [(digest_written _ _ _ hoW).2 x h2, hfr x h1]
  · rw [(digest_written _ _ _ hoW).1, hvec]

theorem hash4_ok (a la b lb c lc d ld : UInt64)
    (hd0 : desc ≠ 0) (hdA : desc.toNat % 8 = 0) (hdW : desc.toNat + 64 ≤ 2 ^ 64)
    (ho0 : out ≠ 0) (hoW : out.toNat + 32 ≤ 2 ^ 64)
    (ha : a.toNat + la.toNat ≤ 2 ^ 64) (hb : b.toNat + lb.toNat ≤ 2 ^ 64)
    (hc : c.toNat + lc.toNat ≤ 2 ^ 64) (hd : d.toNat + ld.toNat ≤ 2 ^ 64)
    (hda : a.toNat + la.toNat ≤ desc.toNat ∨ desc.toNat + 64 ≤ a.toNat)
    (hdb : b.toNat + lb.toNat ≤ desc.toNat ∨ desc.toNat + 64 ≤ b.toNat)
    (hdc : c.toNat + lc.toNat ≤ desc.toNat ∨ desc.toNat + 64 ≤ c.toNat)
    (hdd : d.toNat + ld.toNat ≤ desc.toNat ∨ desc.toNat + 64 ≤ d.toNat) :
    ∃ s', hash4 desc a la b lb c lc d ld out s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      (∀ x : UInt64, (x.toNat < desc.toNat ∨ desc.toNat + 64 ≤ x.toNat) →
        (x.toNat < out.toNat ∨ out.toNat + 32 ≤ x.toNat) → s'.mem x = s.mem x) ∧
      s'.readBytes out 32 = Sha256.hash (s.readBytes a la.toNat ++ s.readBytes b lb.toNat ++
        s.readBytes c lc.toNat ++ s.readBytes d ld.toNat) := by
  have hz : desc + 0 = desc := UInt64.add_zero desc
  have e8 := toNat_add_lit (a := desc) (c := 8) (k := 8) rfl (by omega)
  have e16 := toNat_add_lit (a := desc) (c := 16) (k := 16) rfl (by omega)
  have e24 := toNat_add_lit (a := desc) (c := 24) (k := 24) rfl (by omega)
  have e32 := toNat_add_lit (a := desc) (c := 32) (k := 32) rfl (by omega)
  have e40 := toNat_add_lit (a := desc) (c := 40) (k := 40) rfl (by omega)
  have e48 := toNat_add_lit (a := desc) (c := 48) (k := 48) rfl (by omega)
  have e56 := toNat_add_lit (a := desc) (c := 56) (k := 56) rfl (by omega)
  have hfr : ∀ x : UInt64, (x.toNat < desc.toNat ∨ desc.toNat + 64 ≤ x.toNat) →
      ((((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16) b).writeU64
        (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).writeU64 (desc + 48)
        d).writeU64 (desc + 56) ld).mem x = s.mem x := by
    intro x hx
    rw [mem_writeU64_out, mem_writeU64_out, mem_writeU64_out, mem_writeU64_out, mem_writeU64_out,
      mem_writeU64_out, mem_writeU64_out, mem_writeU64_out] <;> omega
  have r : ∀ (p : UInt64) (n : Nat), p.toNat + n ≤ 2 ^ 64 →
      (p.toNat + n ≤ desc.toNat ∨ desc.toNat + 64 ≤ p.toNat) →
      ((((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16) b).writeU64
        (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).writeU64 (desc + 48)
        d).writeU64 (desc + 56) ld).readBytes p n = s.readBytes p n :=
    fun p n hw hd => readBytes_frame hw (fun x h1 h2 => hfr x (by omega))
  have hvec : ((((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16) b).writeU64
        (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).writeU64 (desc + 48)
        d).writeU64 (desc + 56) ld).readSliceVec desc (4 : UInt64).toNat =
      s.readBytes a la.toNat ++ s.readBytes b lb.toNat ++ s.readBytes c lc.toNat ++
        s.readBytes d ld.toNat := by
    simp (disch := omega) only [show (4 : UInt64).toNat = 4 from rfl, SvmState.readSliceVec,
      UInt64.add_assoc, UInt64.reduceAdd, readU64_writeU64_same', readU64_writeU64_other,
      List.append_nil, r, List.append_assoc]
  have hsha := sysSha256_ok ((((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16)
    b).writeU64 (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).writeU64
    (desc + 48) d).writeU64 (desc + 56) ld) desc 4 out ho0 hd0 hdA (by decide)
  refine ⟨((((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16) b).writeU64 (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).writeU64 (desc + 48) d).writeU64 (desc + 56) ld).writeBytes out
      (Sha256.hash (((((((((s.writeU64 desc a).writeU64 (desc + 8) la).writeU64 (desc + 16) b).writeU64 (desc + 24) lb).writeU64 (desc + 32) c).writeU64 (desc + 40) lc).writeU64 (desc + 48) d).writeU64 (desc + 56) ld).readSliceVec desc (4 : UInt64).toNat)),
      ?_, ?_, fun x h1 h2 => ?_, ?_⟩
  · unfold hash4
    simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64, LeanSVM.sha256, hz, hsha, SolanaM.require,
      beq_self_eq_true, ↓reduceIte, SolanaM.pure]
  · simp [writeBytes_stackSp]
  · rw [(digest_written _ _ _ hoW).2 x h2, hfr x h1]
  · rw [(digest_written _ _ _ hoW).1, hvec]

end HashSteps

/-! ### The key set walk -/

/-- The walk as the program runs it over the entries: each entry is checked, and the leaf of the
    last entry listing `(scheme, keyIndex)` is kept (`leaf` if none). -/
def walkSpec (scheme keyIndex : UInt16) : List (UInt16 × UInt8) → UInt16 → Nat → Nat → Option Nat
  | [], _, _, leaf => some leaf
  | (sid, c) :: es, prev, total, leaf =>
    if pkLen sid != 0 && prev < sid && c != 0 && total + c.toNat ≤ 32 then
      walkSpec scheme keyIndex es sid (total + c.toNat)
        (if sid == scheme && keyIndex.toNat < c.toNat then total + keyIndex.toNat else leaf)
    else none

theorem leafIndex_none_of_le {scheme keyIndex : UInt16} :
    ∀ (es : List (UInt16 × UInt8)) (prev : UInt16) (total t : Nat), entriesOk es prev total = true →
      scheme ≤ prev → leafIndex scheme keyIndex es t = none
  | [], _, _, _, _, _ => rfl
  | (sid, c) :: es, prev, total, t, hok, hle => by
    simp only [entriesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨_, hlt⟩, _⟩, _⟩, hrest⟩ := hok
    have h1 := UInt16.le_iff_toNat_le.mp hle
    have h2 := UInt16.lt_iff_toNat_lt.mp hlt
    have hne : sid ≠ scheme := fun h => by subst h; omega
    simp only [leafIndex, hne, ↓reduceIte]
    exact leafIndex_none_of_le es sid (total + c.toNat) _ hrest (UInt16.le_iff_toNat_le.mpr (by omega))

/-- On a canonical key set the last match is the first: the walk returns upstream's `leaf_index`. -/
theorem walkSpec_eq {scheme keyIndex : UInt16} :
    ∀ (es : List (UInt16 × UInt8)) (prev : UInt16) (total leaf : Nat),
      walkSpec scheme keyIndex es prev total leaf =
        if entriesOk es prev total then some ((leafIndex scheme keyIndex es total).getD leaf)
        else none
  | [], _, _, _ => by simp [walkSpec, entriesOk, leafIndex]
  | (sid, c) :: es, prev, total, leaf => by
    rw [walkSpec, walkSpec_eq es]
    cases hc : (pkLen sid != 0 && prev < sid && c != 0 && total + c.toNat ≤ 32)
    · simp [entriesOk, hc]
    · simp only [entriesOk, hc, Bool.true_and, ↓reduceIte]
      cases hok : entriesOk es sid (total + c.toNat)
      · rfl
      · simp only [↓reduceIte, Option.some.injEq]
        by_cases hs : sid = scheme
        · subst hs
          rw [leafIndex_none_of_le es sid (total + c.toNat) _ hok (UInt16.le_refl _)]
          by_cases hk : keyIndex.toNat < c.toNat <;> simp [leafIndex, hk]
        · simp [leafIndex, hs]

theorem toUInt64_bne_zero (c : UInt8) : (c.toUInt64 != 0) = (c != 0) := by
  by_cases h : c = 0
  · subst h; rfl
  · have : c.toUInt64 ≠ 0 := fun e => h (UInt8.toNat_inj.mp (by
      have := congrArg UInt64.toNat e; simpa using this))
    rw [show (c.toUInt64 != 0) = true from bne_iff_ne.mpr this, show (c != 0) = true from bne_iff_ne.mpr h]

theorem walk_cond (sid prev : UInt16) (cnt : UInt8) (total : UInt64) (ht : total.toNat ≤ 32) :
    (pkLen sid != 0 && decide (prev < sid) && cnt.toUInt64 != 0 &&
        decide (total + cnt.toUInt64 ≤ NUM_LEAVES)) =
      (pkLen sid != 0 && decide (prev < sid) && cnt != 0 && decide (total.toNat + cnt.toNat ≤ 32)) := by
  have hc : cnt.toNat < 256 := cnt.toNat_lt
  have htc : (total + cnt.toUInt64).toNat = total.toNat + cnt.toNat := by
    rw [UInt64.toNat_add, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
  rw [toUInt64_bne_zero]
  congr 1
  exact decide_eq_decide.mpr (by rw [UInt64.le_iff_toNat_le, htc]; rfl)

theorem walk_leaf (sid scheme keyIndex : UInt16) (cnt : UInt8) (total leaf : UInt64)
    (ht : total.toNat ≤ 32) :
    (if (sid == scheme && decide (keyIndex.toUInt64 < cnt.toUInt64)) = true then
        total + keyIndex.toUInt64 else leaf).toNat =
      if (sid == scheme && decide (keyIndex.toNat < cnt.toNat)) = true then
        total.toNat + keyIndex.toNat else leaf.toNat := by
  have hk : keyIndex.toNat < 65536 := keyIndex.toNat_lt
  have hd : decide (keyIndex.toUInt64 < cnt.toUInt64) = decide (keyIndex.toNat < cnt.toNat) :=
    decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, UInt16.toNat_toUInt64, UInt8.toNat_toUInt64])
  rw [hd]
  split
  · rw [UInt64.toNat_add, UInt16.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
  · rfl

/-- The program's walk is `walkSpec` over the entries in memory: entry `i` at `ks + 1 + 3 i`. -/
theorem walkKeySet_eq (s : SvmState) (ks : UInt64) (scheme keyIndex : UInt16) (n : UInt64)
    (hn : n.toNat ≤ 255) :
    ∀ (k : Nat) (i : UInt64) (prev : UInt16) (total leaf : UInt64),
      i.toNat + k = n.toNat → total.toNat ≤ 32 → leaf.toNat < 2 ^ 32 →
      walkKeySet ks scheme keyIndex i n prev total leaf s =
        match walkSpec scheme keyIndex (entriesOf (s.readBytes (ks + (1 + 3 * i)) (3 * k)))
            prev total.toNat leaf.toNat with
        | some r => .ok (UInt64.ofNat r) s
        | none => .err ERR_BAD_KEY_SET s := by
  intro k
  induction k with
  | zero =>
    intro i prev total leaf hi _ _
    have hin : ¬ i < n := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    rw [walkKeySet]
    simp [hin, SvmState.readBytes, entriesOf, walkSpec, Pure.pure, SolanaM.pure, UInt64.ofNat_toNat]
  | succ k ih =>
    intro i prev total leaf hi ht hl
    have hin : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have : (1 : UInt64).toNat = 1 := rfl; omega)]; rfl
    have a2 : ks + (1 + 3 * i) + 1 + 1 = ks + (3 + 3 * i) := by grind
    have a3 : ks + (3 + 3 * i) + 1 = ks + (1 + 3 * (i + 1)) := by grind
    have hrd : s.readBytes (ks + (1 + 3 * i)) (3 * (k + 1)) =
        s.mem (ks + (1 + 3 * i)) :: s.mem (ks + (1 + 3 * i) + 1) :: s.mem (ks + (3 + 3 * i)) ::
          s.readBytes (ks + (1 + 3 * (i + 1))) (3 * k) := by
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega]
      simp only [SvmState.readBytes, SvmState.readU8, a2, a3]
    rw [walkKeySet]
    simp only [hin, ↓reduceDIte, Bind.bind, SolanaM.bind, loadU16, loadU8, rawLoadU16, rawLoadU8,
      SolanaM.require, hrd, entriesOf]
    rw [show le16 (s.mem (ks + (1 + 3 * i))) (s.mem (ks + (1 + 3 * i) + 1)) =
        s.readU16 (ks + (1 + 3 * i)) from rfl,
      show s.mem (ks + (3 + 3 * i)) = s.readU8 (ks + (3 + 3 * i)) from rfl]
    generalize s.readU16 (ks + (1 + 3 * i)) = sid
    generalize s.readU8 (ks + (3 + 3 * i)) = cnt
    have hcnt : cnt.toNat < 256 := cnt.toNat_lt
    have hk : keyIndex.toNat < 65536 := keyIndex.toNat_lt
    have htc : (total + cnt.toUInt64).toNat = total.toNat + cnt.toNat := by
      rw [UInt64.toNat_add, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
    rw [walkSpec, walk_cond sid prev cnt total ht]
    cases hc : (pkLen sid != 0 && decide (prev < sid) && cnt != 0 && decide (total.toNat + cnt.toNat ≤ 32))
    · simp [SolanaM.fail]
    · have hle : total.toNat + cnt.toNat ≤ 32 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      simp only [↓reduceIte, SolanaM.pure]
      rw [ih (i + 1) sid (total + cnt.toUInt64) _ (by omega) (by omega)
        (by rw [walk_leaf sid scheme keyIndex cnt total leaf ht]; split <;> omega),
        htc, walk_leaf sid scheme keyIndex cnt total leaf ht]

/-! ### The climb -/

/-- `k` 32-byte siblings from `p`. -/
def sibs (s : SvmState) (p : UInt64) : Nat → List Bytes
  | 0 => []
  | k + 1 => s.readBytes p 32 :: sibs s (p + 32) k

theorem sibs_length (s : SvmState) (p : UInt64) (k : Nat) : (sibs s p k).length = k := by
  induction k generalizing p <;> simp [sibs, *]

theorem sibs_frame {s1 s2 : SvmState} : ∀ (k : Nat) (p : UInt64), p.toNat + 32 * k ≤ 2 ^ 64 →
    (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 * k → s1.mem x = s2.mem x) →
    sibs s1 p k = sibs s2 p k
  | 0, _, _, _ => rfl
  | k + 1, p, hw, h => by
    simp only [sibs]
    rw [readBytes_frame (by omega) (fun x h1 h2 => h x h1 (by omega))]
    congr 1
    cases k with
    | zero => rfl
    | succ k =>
      have e : (p + 32).toNat = p.toNat + 32 := toNat_add_lit (c := 32) (k := 32) rfl (by omega)
      exact sibs_frame (k + 1) (p + 32) (by omega) (fun x h1 h2 => h x (by omega) (by omega))

theorem and_one_beq (x : UInt64) : (x &&& 1 == 1) = decide (x.toNat % 2 = 1) := by
  have h : (x &&& 1).toNat = x.toNat % 2 := by rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
  by_cases hx : x.toNat % 2 = 1
  · simp only [hx, decide_true]
    exact beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [h, hx]; rfl))
  · simp only [hx, decide_false]
    exact beq_eq_false_iff_ne.mpr (fun he => hx (by rw [← h, he]; rfl))

theorem shiftRight_one_toNat (x : UInt64) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _

/-- The climb from level `level` with `k` levels left hashes the node in `cur` with the siblings
    in the proof; the tree root ends in `cur` or `out` by the parity of `k`. -/
theorem climb_ok (desc tag proof : UInt64)
    (hd0 : desc ≠ 0) (hdA : desc.toNat % 8 = 0) (hdW : desc.toNat + 64 ≤ 2 ^ 64)
    (htW : tag.toNat + 31 ≤ 2 ^ 64) (hpW : proof.toNat + 160 < 2 ^ 64)
    (hdt : desc.toNat + 64 ≤ tag.toNat ∨ tag.toNat + 31 ≤ desc.toNat)
    (hdp : desc.toNat + 64 ≤ proof.toNat ∨ proof.toNat + 160 ≤ desc.toNat) :
    ∀ (k : Nat) (cur out idx level : UInt64) (s : SvmState),
      level.toNat + k = 5 →
      cur ≠ 0 → out ≠ 0 → cur.toNat + 32 ≤ 2 ^ 64 → out.toNat + 32 ≤ 2 ^ 64 →
      (desc.toNat + 64 ≤ cur.toNat ∨ cur.toNat + 32 ≤ desc.toNat) →
      (desc.toNat + 64 ≤ out.toNat ∨ out.toNat + 32 ≤ desc.toNat) →
      (cur.toNat + 32 ≤ out.toNat ∨ out.toNat + 32 ≤ cur.toNat) →
      (cur.toNat + 32 ≤ tag.toNat ∨ tag.toNat + 31 ≤ cur.toNat) →
      (out.toNat + 32 ≤ tag.toNat ∨ tag.toNat + 31 ≤ out.toNat) →
      (cur.toNat + 32 ≤ proof.toNat ∨ proof.toNat + 160 ≤ cur.toNat) →
      (out.toNat + 32 ≤ proof.toNat ∨ proof.toNat + 160 ≤ out.toNat) →
      s.readBytes tag 31 = nodeTag →
      ∃ s', climb desc tag proof cur out idx level s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
        (∀ x : UInt64, (x.toNat < desc.toNat ∨ desc.toNat + 64 ≤ x.toNat) →
          (x.toNat < cur.toNat ∨ cur.toNat + 32 ≤ x.toNat) →
          (x.toNat < out.toNat ∨ out.toNat + 32 ≤ x.toNat) → s'.mem x = s.mem x) ∧
        s'.readBytes (if k % 2 = 0 then cur else out) 32 =
          treeRootFromProof Sha256.hash (s.readBytes cur 32) idx.toNat
            (sibs s (proof + 32 * level) k) := by
  intro k
  induction k with
  | zero =>
    intro cur out idx level s hl _ _ _ _ _ _ _ _ _ _ _ _
    have hn : ¬ level < TREE_HEIGHT := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h; have h5 : TREE_HEIGHT.toNat = 5 := rfl; omega
    refine ⟨s, ?_, rfl, fun _ _ _ _ => rfl, ?_⟩
    · rw [climb]; simp [hn, Pure.pure, SolanaM.pure]
    · simp [sibs, treeRootFromProof]
  | succ k ih =>
    intro cur out idx level s hl hc0 ho0 hcW hoW hdc hdo hco hct hot hcp hop htag
    have hlt : level < TREE_HEIGHT := UInt64.lt_iff_toNat_lt.mpr (by
      have h5 : TREE_HEIGHT.toNat = 5 := rfl; omega)
    have hl1 : (level + 1).toNat = level.toNat + 1 :=
      toNat_add_lit (c := 1) (k := 1) rfl (by omega)
    have hsib : (proof + 32 * level).toNat = proof.toNat + 32 * level.toNat := by
      have : (32 * level).toNat = 32 * level.toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by simp; omega)]; rfl
      rw [UInt64.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
    have hnext : proof + 32 * level + 32 = proof + 32 * (level + 1) := by grind
    have htl : TAG_LEN.toNat = 31 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    rw [climb]
    simp only [hlt, ↓reduceDIte]
    -- one hash step, then the remaining climb with the buffers swapped
    have step : ∀ (L R : UInt64), (L = proof + 32 * level ∧ R = cur ∨ L = cur ∧ R = proof + 32 * level) →
        ∃ s1, hash3 desc tag TAG_LEN L 32 R 32 out s = .ok () s1 ∧ s1.stackSp = s.stackSp ∧
          (∀ x : UInt64, (x.toNat < desc.toNat ∨ desc.toNat + 64 ≤ x.toNat) →
            (x.toNat < out.toNat ∨ out.toNat + 32 ≤ x.toNat) → s1.mem x = s.mem x) ∧
          s1.readBytes out 32 = nodeHash Sha256.hash (s.readBytes L 32) (s.readBytes R 32) := by
      intro L R hLR
      have hL : L.toNat + 32 ≤ 2 ^ 64 ∧ (L.toNat + 32 ≤ desc.toNat ∨ desc.toNat + 64 ≤ L.toNat) := by
        rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hR : R.toNat + 32 ≤ 2 ^ 64 ∧ (R.toNat + 32 ≤ desc.toNat ∨ desc.toNat + 64 ≤ R.toNat) := by
        rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      obtain ⟨s1, h1, h2, h3, h4⟩ := hash3_ok s desc out tag TAG_LEN L 32 R 32 hd0 hdA hdW ho0 hoW
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨s1, h1, h2, h3, ?_⟩
      rw [h4, htl, h32, htag]; rfl
    have hsib1 : (proof + 32 * (level + 1)).toNat = proof.toNat + 32 * (level.toNat + 1) := by
      rw [← hnext, toNat_add_lit (c := 32) (k := 32) rfl (by omega), hsib]; omega
    have htag1 : ∀ s1 : SvmState, (∀ x : UInt64, (x.toNat < desc.toNat ∨ desc.toNat + 64 ≤ x.toNat) →
        (x.toNat < out.toNat ∨ out.toNat + 32 ≤ x.toNat) → s1.mem x = s.mem x) →
        s1.readBytes tag 31 = nodeTag ∧
        sibs s1 (proof + 32 * (level + 1)) k = sibs s (proof + 32 * (level + 1)) k := by
      intro s1 hfr1
      refine ⟨?_, ?_⟩
      · rw [readBytes_frame htW (fun x h1 h2 => hfr1 x (by omega) (by omega))]; exact htag
      · exact sibs_frame k _ (by omega) (fun x h1 h2 => hfr1 x (by omega) (by omega))
    have hpar : (if (k + 1) % 2 = 0 then cur else out) = (if k % 2 = 0 then out else cur) := by
      by_cases hk : k % 2 = 0
      · simp only [show ¬ (k + 1) % 2 = 0 by omega, hk, ↓reduceIte]
      · simp only [show (k + 1) % 2 = 0 by omega, hk, ↓reduceIte]
    by_cases hr : (idx &&& 1 == 1) = true
    · have hodd : idx.toNat % 2 = 1 := by rw [and_one_beq] at hr; simpa using hr
      obtain ⟨s1, hrun1, hsp1, hfr1, hout1⟩ := step (proof + 32 * level) cur (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨ht1, hs1⟩ := htag1 s1 hfr1
      obtain ⟨s2, hrun2, hsp2, hfr2, hres2⟩ := ih out cur (idx >>> 1) (level + 1) s1 (by omega) ho0
        hc0 hoW hcW hdo hdc (by omega) hot hct hop hcp ht1
      refine ⟨s2, ?_, by rw [hsp2, hsp1], fun x h1 h2 h3 => by rw [hfr2 x h1 h3 h2, hfr1 x h1 h3], ?_⟩
      · simp only [hr, ↓reduceIte, Bind.bind, SolanaM.bind, hrun1]; exact hrun2
      · rw [hpar, hres2, hout1, shiftRight_one_toNat, hs1]
        simp only [sibs, treeRootFromProof, hnext, hodd, ↓reduceIte]
    · have hodd : ¬ idx.toNat % 2 = 1 := by rw [and_one_beq] at hr; simpa using hr
      obtain ⟨s1, hrun1, hsp1, hfr1, hout1⟩ := step cur (proof + 32 * level) (Or.inr ⟨rfl, rfl⟩)
      obtain ⟨ht1, hs1⟩ := htag1 s1 hfr1
      obtain ⟨s2, hrun2, hsp2, hfr2, hres2⟩ := ih out cur (idx >>> 1) (level + 1) s1 (by omega) ho0
        hc0 hoW hcW hdo hdc (by omega) hot hct hop hcp ht1
      have hr' : (idx &&& 1 == 1) = false := by simpa using hr
      refine ⟨s2, ?_, by rw [hsp2, hsp1], fun x h1 h2 h3 => by rw [hfr2 x h1 h3 h2, hfr1 x h1 h3], ?_⟩
      · simp only [hr', Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, hrun1]; exact hrun2
      · rw [hpar, hres2, hout1, shiftRight_one_toNat, hs1]
        simp only [sibs, treeRootFromProof, hnext, hodd, ↓reduceIte]

/-! ### Tags, the spend head, and the root comparison -/

theorem tag24_written (t : SvmState) (tag w0 w1 w2 : UInt64) (hW : tag.toNat + 32 ≤ 2 ^ 64) :
    (((t.writeU64 tag w0).writeU64 (tag + 8) w1).writeU64 (tag + 16) w2).readBytes tag 24 =
      u64le w0 ++ u64le w1 ++ u64le w2 := by
  have e8 : (tag + 8).toNat = tag.toNat + 8 := toNat_add_lit (c := 8) (k := 8) rfl (by omega)
  have e16 : (tag + 16).toNat = tag.toNat + 16 := toNat_add_lit (c := 16) (k := 16) rfl (by omega)
  have a8 : tag + UInt64.ofNat 8 = tag + 8 := rfl
  have a16 : tag + 8 + UInt64.ofNat 8 = tag + 16 := by rw [UInt64.add_assoc]; rfl
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, readBytes_append, readBytes_append, a8, a16,
    readBytes_writeU64, List.append_assoc]
  congr 1
  · rw [readBytes_frame (s2 := t.writeU64 tag w0) (by omega) (fun x h1 h2 => by
      rw [mem_writeU64_out, mem_writeU64_out] <;> omega), readBytes_writeU64]
  · rw [readBytes_frame (s2 := (t.writeU64 tag w0).writeU64 (tag + 8) w1) (by omega)
      (fun x h1 h2 => by rw [mem_writeU64_out] <;> omega), readBytes_writeU64]

theorem tag31_written (t : SvmState) (tag w : UInt64) (X : Bytes) (hW : tag.toNat + 32 ≤ 2 ^ 64)
    (h : t.readBytes tag 24 = X) : (t.writeU64 (tag + 24) w).readBytes tag 31 = X ++ (u64le w).take 7 := by
  have e24 : (tag + 24).toNat = tag.toNat + 24 := toNat_add_lit (c := 24) (k := 24) rfl (by omega)
  rw [show (31 : Nat) = 24 + 7 from rfl, readBytes_append, show tag + UInt64.ofNat 24 = tag + 24 from rfl,
    ← readBytes_take _ _ (show 7 ≤ 8 by omega), readBytes_writeU64, ← h]
  congr 1
  exact readBytes_frame (by omega) (fun x h1 h2 => by rw [mem_writeU64_out] <;> omega)

theorem readBytes_eq_iff (t : SvmState) : ∀ (n : Nat) (a b : UInt64),
    t.readBytes a n = t.readBytes b n ↔
      ∀ i < n, t.readU8 (a + UInt64.ofNat i) = t.readU8 (b + UInt64.ofNat i)
  | 0, a, b => by simp [SvmState.readBytes]
  | n + 1, a, b => by
    have ha : ∀ j : Nat, a + UInt64.ofNat (j + 1) = a + 1 + UInt64.ofNat j := fun j => by grind
    have hb : ∀ j : Nat, b + UInt64.ofNat (j + 1) = b + 1 + UInt64.ofNat j := fun j => by grind
    have a0 : a + UInt64.ofNat 0 = a := by grind
    have b0 : b + UInt64.ofNat 0 = b := by grind
    simp only [SvmState.readBytes, List.cons.injEq, readBytes_eq_iff t n (a + 1) (b + 1)]
    constructor
    · rintro ⟨h0, hs⟩ i hi
      cases i with
      | zero => rw [a0, b0]; exact h0
      | succ j => rw [ha, hb]; exact hs j (by omega)
    · intro h
      refine ⟨by have := h 0 (by omega); rwa [a0, b0] at this, fun j hj => ?_⟩
      rw [← ha, ← hb]; exact h (j + 1) (by omega)

/-- `sol_memcmp_` returns 0 exactly when the two spans hold the same bytes. -/
theorem memcmpLoop_zero_iff (t : SvmState) (a b : UInt64) (n : Nat) :
    t.memcmpLoop a b n 0 = 0 ↔ t.readBytes a n = t.readBytes b n := by
  rw [SvmState.memcmpLoop_eq_zero_iff, readBytes_eq_iff]
  simp only [UInt64.zero_add]

theorem le16_toNat (lo hi : UInt8) : (le16 lo hi).toNat = lo.toNat + 256 * hi.toNat := by
  have hl : lo.toNat < 256 := lo.toNat_lt
  have hh : hi.toNat < 256 := hi.toNat_lt
  have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
  simp only [le16, UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, h8, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.or_comm, show hi.toNat * 2 ^ 8 = 2 ^ 8 * hi.toNat from
    Nat.mul_comm _ _, ← Nat.two_pow_add_eq_or_of_lt hl]
  omega

theorem u16le_le16 (lo hi : UInt8) : u16le (le16 lo hi) = [lo, hi] := by
  have h := le16_toNat lo hi
  have hl : lo.toNat < 256 := lo.toNat_lt
  have hh : hi.toNat < 256 := hi.toNat_lt
  have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
  simp only [u16le, List.cons.injEq, and_true]
  constructor
  · apply UInt8.toNat_inj.mp
    rw [UInt16.toNat_toUInt8, h]; omega
  · apply UInt8.toNat_inj.mp
    rw [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, h8, Nat.shiftRight_eq_div_pow, h]; omega

/-- The four head bytes are `scheme_id:u16 ‖ key_index:u16` as the program loads them. -/
theorem readBytes_head (t : SvmState) (p : UInt64) :
    t.readBytes p 4 = u16le (t.readU16 p) ++ u16le (t.readU16 (p + 2)) := by
  rw [show t.readU16 p = le16 (t.mem p) (t.mem (p + 1)) from rfl,
    show t.readU16 (p + 2) = le16 (t.mem (p + 2)) (t.mem (p + 2 + 1)) from rfl, u16le_le16,
    u16le_le16]
  simp only [SvmState.readBytes, SvmState.readU8, UInt64.add_assoc, UInt64.reduceAdd, List.cons_append,
    List.nil_append]

/-- The result of a step, without the state. -/
def outcome : SvmStep Unit → Except UInt64 Unit
  | .ok () _ => .ok ()
  | .err c _ => .error c

theorem toNat_sub_lit {a c : UInt64} {k : Nat} (hc : c.toNat = k) (h : k ≤ a.toNat) :
    (a - c).toNat = a.toNat - k := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hc]

theorem ne_zero_of_toNat_pos {a : UInt64} (h : 0 < a.toNat) : a ≠ 0 := by
  rintro rfl; simp at h

/-! ### The root rebuild -/

/-- With the stack below every input, `rootMatches` succeeds exactly when the spec's root for the
    spend equals the root stored in the account, and fails with `ERR_ROOT_MISMATCH` otherwise. -/
theorem rootMatches_outcome (reg ixPtr ks ksLen pkl leaf : UInt64) (s : SvmState)
    (hspA : s.stackSp.toNat % 8 = 0) (hsp : 256 ≤ s.stackSp.toNat)
    (hix : s.stackSp.toNat ≤ ixPtr.toNat) (hixW : ixPtr.toNat + 4 ≤ 2 ^ 64)
    (hks : s.stackSp.toNat ≤ ks.toNat) (hksW : ks.toNat + ksLen.toNat + 160 + pkl.toNat < 2 ^ 64)
    (hdat : s.stackSp.toNat ≤ (AccountView.dataPtr reg).toNat)
    (hdatW : (AccountView.dataPtr reg).toNat + 114 ≤ 2 ^ 64) :
    outcome (rootMatches reg ixPtr ks ksLen pkl leaf s) =
      if registeredRoot Sha256.hash (s.readBytes (AccountView.dataPtr reg + WALLET_OFF) 32)
          (s.readBytes ks ksLen.toNat)
          (treeRootFromProof Sha256.hash
            (leafHash Sha256.hash (s.readU16 ixPtr) (s.readU16 (ixPtr + 2))
              (Sha256.hash (s.readBytes (ks + ksLen + PROOF_LEN) pkl.toNat)))
            leaf.toNat (sibs s (ks + ksLen) 5)) =
          s.readBytes (AccountView.dataPtr reg + ROOT_OFF) 32
      then .ok () else .error ERR_ROOT_MISMATCH := by
  have a32 : ((32 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 32 := by decide
  have a64 : ((64 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 64 := by decide
  have a8 : ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 := by decide
  have hSP : s.stackSp.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have htl : TAG_LEN.toNat = 31 := rfl
  have hh4 : HEAD_LEN.toNat = 4 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have eP : (ks + ksLen).toNat = ks.toNat + ksLen.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have ePK : (ks + ksLen + PROOF_LEN).toNat = ks.toNat + ksLen.toNat + 160 := by
    rw [toNat_add_lit (c := PROOF_LEN) (k := 160) rfl (by omega), eP]
  have eWal : (AccountView.dataPtr reg + WALLET_OFF).toNat = (AccountView.dataPtr reg).toNat + 2 :=
    toNat_add_lit (c := WALLET_OFF) (k := 2) rfl (by omega)
  have eRoot : (AccountView.dataPtr reg + ROOT_OFF).toNat = (AccountView.dataPtr reg).toNat + 34 :=
    toNat_add_lit (c := ROOT_OFF) (k := 34) rfl (by omega)
  obtain ⟨W, hWdef⟩ : ∃ W : Bytes, W = u64le TAG_W0 ++ u64le TAG_W1 ++ u64le TAG_W2 := ⟨_, rfl⟩
  unfold rootMatches
  simp only [Bind.bind, SolanaM.bind, stackAlloc, rawStackAlloc, storeU64, rawStoreU64, a32, a64, a8,
    UInt64.add_zero]
  -- The scratch buffers, top down from the stack pointer.
  generalize hT : s.stackSp - 32 = tag
  generalize hD : tag - 64 = desc
  generalize hA : desc - 32 = bufA
  generalize hB : bufA - 32 = bufB
  generalize hC : bufB - 8 = cmp
  generalize hs0 : ({ s with stackSp := cmp } : SvmState) = s0
  have hm0 : s0.mem = s.mem := by subst hs0; rfl
  have eT : tag.toNat = s.stackSp.toNat - 32 := by
    rw [← hT]; exact toNat_sub_lit (c := 32) (k := 32) rfl (by omega)
  have eD : desc.toNat = s.stackSp.toNat - 96 := by
    rw [← hD, toNat_sub_lit (c := 64) (k := 64) rfl (by omega)]; omega
  have eA : bufA.toNat = s.stackSp.toNat - 128 := by
    rw [← hA, toNat_sub_lit (c := 32) (k := 32) rfl (by omega)]; omega
  have eB : bufB.toNat = s.stackSp.toNat - 160 := by
    rw [← hB, toNat_sub_lit (c := 32) (k := 32) rfl (by omega)]; omega
  have eC : cmp.toNat = s.stackSp.toNat - 168 := by
    rw [← hC, toNat_sub_lit (c := 8) (k := 8) rfl (by omega)]; omega
  have e24 : (tag + 24).toNat = tag.toNat + 24 := toNat_add_lit (c := 24) (k := 24) rfl (by omega)
  have hd0 : desc ≠ 0 := ne_zero_of_toNat_pos (by omega)
  have hA0 : bufA ≠ 0 := ne_zero_of_toNat_pos (by omega)
  have hB0 : bufB ≠ 0 := ne_zero_of_toNat_pos (by omega)
  -- Reads at or above the stack pointer see the input.
  have rdF : ∀ t : SvmState, (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) →
      ∀ (p : UInt64) (n : Nat), s.stackSp.toNat ≤ p.toNat → p.toNat + n ≤ 2 ^ 64 →
        t.readBytes p n = s.readBytes p n :=
    fun t hF p n hp hw => readBytes_frame hw (fun x h1 _ => hF x (by omega))
  -- The first 24 tag bytes survive every step that leaves them alone.
  have keepTag : ∀ t t' : SvmState, (∀ x : UInt64, tag.toNat ≤ x.toNat → x.toNat < tag.toNat + 24 →
      t'.mem x = t.mem x) → t.readBytes tag 24 = W → t'.readBytes tag 24 = W :=
    fun t t' h hg => (readBytes_frame (by omega) h).trans hg
  -- Writing the last tag word.
  have tagStep : ∀ (t : SvmState) (w : UInt64),
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) → t.readBytes tag 24 = W →
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (t.writeU64 (tag + 24) w).mem x = s.mem x) ∧
      (t.writeU64 (tag + 24) w).readBytes tag 24 = W ∧
      (t.writeU64 (tag + 24) w).readBytes tag 31 = W ++ (u64le w).take 7 ∧
      (∀ p : UInt64, p.toNat + 32 ≤ tag.toNat →
        (t.writeU64 (tag + 24) w).readBytes p 32 = t.readBytes p 32) := by
    intro t w hF hg
    refine ⟨fun x hx => ?_, keepTag t _ (fun x h1 h2 => ?_) hg, tag31_written t tag w W (by omega) hg,
      fun p hp => readBytes_frame (by omega) (fun x h1 h2 => ?_)⟩
    · rw [mem_writeU64_out, hF x hx] <;> omega
    · rw [mem_writeU64_out] <;> omega
    · rw [mem_writeU64_out] <;> omega
  -- The first three tag words.
  obtain ⟨s1, hs1, F1, g1⟩ : ∃ s1 : SvmState,
      (((s0.writeU64 tag TAG_W0).writeU64 (tag + 8) TAG_W1).writeU64 (tag + 16) TAG_W2) = s1 ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s1.mem x = s.mem x) ∧ s1.readBytes tag 24 = W := by
    have e8 : (tag + 8).toNat = tag.toNat + 8 := toNat_add_lit (c := 8) (k := 8) rfl (by omega)
    have e16 : (tag + 16).toNat = tag.toNat + 16 := toNat_add_lit (c := 16) (k := 16) rfl (by omega)
    refine ⟨_, rfl, fun x hx => ?_, by rw [hWdef]; exact tag24_written s0 tag _ _ _ (by omega)⟩
    rw [mem_writeU64_out, mem_writeU64_out, mem_writeU64_out, hm0] <;> omega
  rw [hs1]
  -- H(pk) → bufB
  obtain ⟨s2, r2, -, f2, o2⟩ := hash1_ok s1 desc bufB (ks + ksLen + PROOF_LEN) pkl hd0 (by omega)
    (by omega) hB0 (by omega) (by omega) (by omega)
  have F2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s2.mem x = s.mem x :=
    fun x hx => (f2 x (by omega) (by omega)).trans (F1 x hx)
  have g2 := keepTag s1 s2 (fun x h1 h2 => f2 x (by omega) (by omega)) g1
  -- leaf → bufA
  obtain ⟨F3, g3, t3, k3⟩ := tagStep s2 TAG_W3_LEAF F2 g2
  obtain ⟨s4, r4, -, f4, o4⟩ := hash3_ok (s2.writeU64 (tag + 24) TAG_W3_LEAF) desc bufA tag TAG_LEN
    ixPtr HEAD_LEN bufB 32 hd0 (by omega) (by omega) hA0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have F4 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s4.mem x = s.mem x :=
    fun x hx => (f4 x (by omega) (by omega)).trans (F3 x hx)
  have g4 := keepTag _ s4 (fun x h1 h2 => f4 x (by omega) (by omega)) g3
  have hLeaf : s4.readBytes bufA 32 = leafHash Sha256.hash (s.readU16 ixPtr) (s.readU16 (ixPtr + 2))
      (Sha256.hash (s.readBytes (ks + ksLen + PROOF_LEN) pkl.toNat)) := by
    rw [o4, htl, hh4, h32, t3, hWdef, ← tag_words_encode.1, rdF _ F3 ixPtr 4 hix hixW, readBytes_head,
      k3 bufB (by omega), o2, rdF s1 F1 (ks + ksLen + PROOF_LEN) pkl.toNat (by omega) (by omega)]
    simp only [leafHash, List.append_assoc]
  -- five levels: tree_root → bufB
  obtain ⟨F5, g5, t5, k5⟩ := tagStep s4 TAG_W3_NODE F4 g4
  obtain ⟨s6, r6, -, f6, o6⟩ := climb_ok desc tag (ks + ksLen) hd0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) 5 bufA bufB leaf 0 (s4.writeU64 (tag + 24) TAG_W3_NODE) rfl hA0 hB0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [t5, hWdef, ← tag_words_encode.2.1])
  have hTree : s6.readBytes bufB 32 = treeRootFromProof Sha256.hash
      (leafHash Sha256.hash (s.readU16 ixPtr) (s.readU16 (ixPtr + 2))
        (Sha256.hash (s.readBytes (ks + ksLen + PROOF_LEN) pkl.toNat))) leaf.toNat
      (sibs s (ks + ksLen) 5) := by
    have h0 : ks + ksLen + 32 * 0 = ks + ksLen := by simp
    have hif : (if 5 % 2 = 0 then bufA else bufB) = bufB := by simp
    rw [hif, k5 bufA (by omega), hLeaf, h0,
      sibs_frame 5 (ks + ksLen) (by omega) (fun x h1 h2 => F5 x (by omega))] at o6
    exact o6
  have F6 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s6.mem x = s.mem x :=
    fun x hx => (f6 x (by omega) (by omega) (by omega)).trans (F5 x hx)
  have g6 := keepTag _ s6 (fun x h1 h2 => f6 x (by omega) (by omega) (by omega)) g5
  -- root → bufA
  obtain ⟨F7, -, t7, k7⟩ := tagStep s6 TAG_W3_ROOT F6 g6
  obtain ⟨s8, r8, -, f8, o8⟩ := hash4_ok (s6.writeU64 (tag + 24) TAG_W3_ROOT) desc bufA tag TAG_LEN
    (AccountView.dataPtr reg + WALLET_OFF) 32 ks ksLen bufB 32 hd0 (by omega) (by omega) hA0 (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have F8 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s8.mem x = s.mem x :=
    fun x hx => (f8 x (by omega) (by omega)).trans (F7 x hx)
  have hRoot : s8.readBytes bufA 32 = registeredRoot Sha256.hash
      (s.readBytes (AccountView.dataPtr reg + WALLET_OFF) 32) (s.readBytes ks ksLen.toNat)
      (treeRootFromProof Sha256.hash
        (leafHash Sha256.hash (s.readU16 ixPtr) (s.readU16 (ixPtr + 2))
          (Sha256.hash (s.readBytes (ks + ksLen + PROOF_LEN) pkl.toNat))) leaf.toNat
        (sibs s (ks + ksLen) 5)) := by
    rw [o8, htl, h32, t7, hWdef, ← tag_words_encode.2.2.1,
      rdF _ F7 (AccountView.dataPtr reg + WALLET_OFF) 32 (by omega) (by omega),
      rdF _ F7 ks ksLen.toNat (by omega) (by omega), k7 bufB (by omega), hTree]
    rfl
  have hStored : s8.readBytes (AccountView.dataPtr reg + ROOT_OFF) 32 =
      s.readBytes (AccountView.dataPtr reg + ROOT_OFF) 32 :=
    rdF _ F8 _ 32 (by omega) (by omega)
  -- the comparison
  have hcmp : sysMemcmp bufA (AccountView.dataPtr reg + ROOT_OFF) 32 cmp s8 =
      .ok () (s8.writeU32 cmp (s8.memcmpLoop bufA (AccountView.dataPtr reg + ROOT_OFF) 32 0)) := by
    have hc4 : cmp.toNat % 4 = 0 := by omega
    simp [sysMemcmp, hc4]
  simp only [r2, r4, r6, r8, hcmp, loadU32, rawLoadU32, UInt64.add_zero, readU32_writeU32_same]
  split
  next h =>
    have hz : s8.memcmpLoop bufA (AccountView.dataPtr reg + ROOT_OFF) 32 0 = 0 := by
      rw [memcmpLoop_zero_iff, hRoot, hStored]; exact h
    simp [hz, SolanaM.require, outcome, SolanaM.pure]
  next h =>
    have hz : s8.memcmpLoop bufA (AccountView.dataPtr reg + ROOT_OFF) 32 0 ≠ 0 := by
      rw [ne_eq, memcmpLoop_zero_iff, hRoot, hStored]; exact h
    simp [hz, SolanaM.require, outcome, SolanaM.fail]

/-! ### The whole check

The run is stepped through with propositional lemmas, so the kernel never re-checks a definitional
unfolding of the whole handler. -/

theorem bind_ok_run {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : (m >>= f) s = f a s' := by
  show SolanaM.bind m f s = f a s'
  unfold SolanaM.bind; rw [h]

theorem bind_err_run {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState}
    {c : UInt64} (h : m s = .err c s') : (m >>= f) s = .err c s' := by
  show SolanaM.bind m f s = .err c s'
  unfold SolanaM.bind; rw [h]

theorem require_ok {c : Bool} {e : UInt64} {s : SvmState} (h : c = true) :
    SolanaM.require c e s = .ok () s := by
  subst h; rfl

theorem require_err {c : Bool} {e : UInt64} {s : SvmState} (h : c = false) :
    SolanaM.require c e s = .err e s := by
  subst h; rfl

theorem dataLen_run (reg : AccountView) (s : SvmState) :
    AccountView.dataLen reg s = .ok (s.readU64 (reg + ABI.accDataLenOffset)) s := rfl

theorem readDataU8_run (reg : AccountView) (o : UInt64) (s : SvmState) :
    AccountView.readDataU8 reg o s = .ok (s.readU8 (reg + (ABI.accDataOffset + o))) s := rfl

theorem loadU16_run (p o : UInt64) (s : SvmState) : loadU16 p o s = .ok (s.readU16 (p + o)) s := rfl

theorem loadU8_run (p o : UInt64) (s : SvmState) : loadU8 p o s = .ok (s.readU8 (p + o)) s := rfl

theorem pkLen_le (sid : UInt16) : (pkLen sid).toNat ≤ 2592 := by
  unfold pkLen
  repeat' split
  all_goals decide

/-- `checkKey` ends in the outcome `check` gives for the bytes it reads: the registry account's
    owner, size, version, wallet and root, and the spend's scheme, key index, key set, proof and
    key. Every run ends in `.ok` or in one of `check`'s error codes. -/
theorem checkKey_outcome (reg progId ixPtr ixLen : UInt64) (s : SvmState)
    (hspA : s.stackSp.toNat % 8 = 0) (hsp : 256 ≤ s.stackSp.toNat)
    (hix : s.stackSp.toNat ≤ ixPtr.toNat) (hixW : ixPtr.toNat + ixLen.toNat < 2 ^ 64)
    (hdat : s.stackSp.toNat ≤ (AccountView.dataPtr reg).toNat)
    (hdatW : (AccountView.dataPtr reg).toNat + 114 ≤ 2 ^ 64) :
    let scheme := s.readU16 ixPtr
    let n := s.readU8 (ixPtr + 4)
    let proof := ixPtr + HEAD_LEN + (1 + 3 * n.toUInt64)
    outcome (checkKey reg progId ixPtr ixLen s) =
      check Sha256.hash (decide (readPubkey s (AccountView.ownerPtr reg) = readPubkey s progId))
        (s.readU64 (reg + ABI.accDataLenOffset)) (s.readU8 (reg + ABI.accDataOffset)) ixLen
        scheme (s.readU16 (ixPtr + 2)) n (s.readBytes (ixPtr + HEAD_LEN) (1 + 3 * n.toNat))
        (sibs s proof 5) (s.readBytes (proof + PROOF_LEN) (pkLen scheme).toNat)
        (s.readBytes (AccountView.dataPtr reg + WALLET_OFF) 32)
        (s.readBytes (AccountView.dataPtr reg + ROOT_OFF) 32) := by
  dsimp only
  have hpk : pubkeyEq (AccountView.ownerPtr reg) progId s =
      .ok (decide (readPubkey s (AccountView.ownerPtr reg) = readPubkey s progId)) s :=
    (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩
  unfold checkKey check
  rw [bind_ok_run hpk]; try dsimp only
  -- the registry account: owner, size, version
  by_cases h1 : readPubkey s (AccountView.ownerPtr reg) = readPubkey s progId
  case neg =>
    rw [bind_err_run (require_err (decide_eq_false h1)), decide_eq_false h1]
    simp only [Bool.not_false, ↓reduceIte, outcome]
  rw [bind_ok_run (require_ok (decide_eq_true h1)), decide_eq_true h1]; try dsimp only
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok_run (dataLen_run reg s)]; try dsimp only
  by_cases h2 : s.readU64 (reg + ABI.accDataLenOffset) = ACCOUNT_LEN
  case neg =>
    rw [bind_err_run (require_err (beq_eq_false_iff_ne.mpr h2))]
    simp only [h2, ne_eq, not_false_eq_true, ↓reduceIte, outcome]
  rw [bind_ok_run (require_ok (beq_iff_eq.mpr h2))]; try dsimp only
  simp only [h2, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [bind_ok_run (readDataU8_run reg 0 s)]; try dsimp only
  simp only [UInt64.add_zero]
  by_cases h3 : s.readU8 (reg + ABI.accDataOffset) = ACCOUNT_VERSION
  case neg =>
    rw [bind_err_run (require_err (beq_eq_false_iff_ne.mpr h3))]
    simp only [h3, not_false_eq_true, ↓reduceIte, outcome]
  rw [bind_ok_run (require_ok (beq_iff_eq.mpr h3))]; try dsimp only
  simp only [h3, not_true_eq_false, ↓reduceIte]
  -- the spend: head and entry count present
  have e4 : (HEAD_LEN + 1 ≤ ixLen) ↔ ¬ ixLen.toNat < 5 := by
    rw [UInt64.le_iff_toNat_le, show (HEAD_LEN + 1).toNat = 5 from rfl]; omega
  by_cases h4 : ixLen.toNat < 5
  case pos =>
    rw [bind_err_run (require_err (decide_eq_false (fun h => (e4.mp h) h4)))]
    simp only [h4, ↓reduceIte, outcome]
  rw [bind_ok_run (require_ok (decide_eq_true (e4.mpr h4)))]; try dsimp only
  simp only [h4, ↓reduceIte]
  rw [bind_ok_run (loadU16_run ixPtr 0 s)]; try dsimp only
  rw [bind_ok_run (loadU16_run ixPtr 2 s)]; try dsimp only
  rw [bind_ok_run (loadU8_run ixPtr 4 s)]; try dsimp only
  simp only [UInt64.add_zero]
  generalize hsch : s.readU16 ixPtr = sch
  generalize hki : s.readU16 (ixPtr + 2) = ki
  generalize hn8 : s.readU8 (ixPtr + 4) = n8
  have hn : n8.toNat < 256 := UInt8.toNat_lt _
  have hpl := pkLen_le sch
  -- the scheme
  by_cases h5 : pkLen sch = 0
  case pos =>
    have h5' : (pkLen sch != 0) = false := by rw [h5]; rfl
    rw [bind_err_run (require_err h5')]
    simp only [h5, ↓reduceIte, outcome]
  rw [bind_ok_run (require_ok (bne_iff_ne.mpr h5))]; try dsimp only
  simp only [h5, ↓reduceIte]
  -- the size
  have hksl : (1 + 3 * n8.toUInt64).toNat = 1 + 3 * n8.toNat := by
    have ha := UInt64.toNat_add 1 (3 * n8.toUInt64)
    have hm := UInt64.toNat_mul 3 n8.toUInt64
    rw [show (3 : UInt64).toNat = 3 from rfl, UInt8.toNat_toUInt64] at hm
    rw [show (1 : UInt64).toNat = 1 from rfl] at ha
    omega
  have hsum : (HEAD_LEN + (1 + 3 * n8.toUInt64) + PROOF_LEN + pkLen sch).toNat =
      4 + (1 + 3 * n8.toNat) + 160 + (pkLen sch).toNat := by
    have h1 := UInt64.toNat_add (HEAD_LEN + (1 + 3 * n8.toUInt64) + PROOF_LEN) (pkLen sch)
    have h2 := UInt64.toNat_add (HEAD_LEN + (1 + 3 * n8.toUInt64)) PROOF_LEN
    have h3 := UInt64.toNat_add HEAD_LEN (1 + 3 * n8.toUInt64)
    rw [show HEAD_LEN.toNat = 4 from rfl] at h3
    rw [show PROOF_LEN.toNat = 160 from rfl] at h2
    omega
  have e6 : (ixLen == HEAD_LEN + (1 + 3 * n8.toUInt64) + PROOF_LEN + pkLen sch) =
      decide (ixLen.toNat = 4 + (1 + 3 * n8.toNat) + 160 + (pkLen sch).toNat) := by
    rw [← hsum]
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_iff, UInt64.toNat_inj])
  by_cases h6 : ixLen.toNat = 4 + (1 + 3 * n8.toNat) + 160 + (pkLen sch).toNat
  case neg =>
    rw [bind_err_run (require_err (e6.trans (decide_eq_false h6)))]
    simp only [h6, not_false_eq_true, ↓reduceIte, outcome]
  rw [bind_ok_run (require_ok (e6.trans (decide_eq_true h6)))]; try dsimp only
  simp only [h6, not_true_eq_false, ↓reduceIte]
  -- the key set: non-empty, canonical, lists the key
  by_cases h7 : n8 = 0
  case pos =>
    have h7' : (n8 != 0) = false := by rw [h7]; rfl
    rw [bind_err_run (require_err h7')]
    simp only [h7, ↓reduceIte, outcome]
  rw [bind_ok_run (require_ok (bne_iff_ne.mpr h7))]; try dsimp only
  simp only [h7, ↓reduceIte]
  have hwalk := walkKeySet_eq s (ixPtr + HEAD_LEN) sch ki n8.toUInt64
    (by rw [UInt8.toNat_toUInt64]; omega) n8.toNat 0 0 0 NUM_LEAVES
    (by rw [UInt8.toNat_toUInt64, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add])
    (by decide) (by decide)
  rw [walkSpec_eq, show (0 : UInt64).toNat = 0 from rfl, show NUM_LEAVES.toNat = 32 from rfl] at hwalk
  have htail : (s.readBytes (ixPtr + HEAD_LEN) (1 + 3 * n8.toNat)).tail =
      s.readBytes (ixPtr + HEAD_LEN + (1 + 3 * 0)) (3 * n8.toNat) := by
    rw [show (1 + 3 * 0 : UInt64) = 1 from rfl, Nat.add_comm 1, SvmState.readBytes, List.tail_cons]
  obtain ⟨es, hes⟩ : ∃ es, entriesOf (s.readBytes (ixPtr + HEAD_LEN + (1 + 3 * 0)) (3 * n8.toNat)) = es :=
    ⟨_, rfl⟩
  rw [hes] at hwalk
  rw [htail, hes]
  by_cases h8 : entriesOk es 0 0 = true
  case neg =>
    have h8' : entriesOk es 0 0 = false := by simpa using h8
    simp only [h8', Bool.false_eq_true, ↓reduceIte] at hwalk
    rw [bind_err_run hwalk]
    simp only [h8', Bool.not_false, ↓reduceIte, outcome]
  simp only [h8, ↓reduceIte] at hwalk
  rw [bind_ok_run hwalk]; try dsimp only
  simp only [h8, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have eH : (ixPtr + HEAD_LEN).toNat = ixPtr.toNat + 4 :=
    toNat_add_lit (c := HEAD_LEN) (k := 4) rfl (by omega)
  cases hl : leafIndex sch ki es 0 with
  | none =>
    have h9 : decide (UInt64.ofNat ((none : Option Nat).getD 32) < NUM_LEAVES) = false := by decide
    rw [bind_err_run (require_err h9)]
    simp only [outcome]
  | some i =>
    have hi : i < 32 := leafIndex_lt es 0 0 i h8 hl
    have hi' : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hlt : UInt64.ofNat ((some i).getD 32) < NUM_LEAVES :=
      UInt64.lt_iff_toNat_lt.mpr (by
        rw [Option.getD_some, hi', show NUM_LEAVES.toNat = 32 from rfl]; exact hi)
    rw [bind_ok_run (require_ok (decide_eq_true hlt))]; try dsimp only
    try simp only [Option.getD_some]
    rw [rootMatches_outcome reg ixPtr (ixPtr + HEAD_LEN) (1 + 3 * n8.toUInt64) (pkLen sch)
      (UInt64.ofNat i) s hspA hsp hix (by omega) (by omega) (by omega) hdat hdatW, hsch, hki, hi',
      hksl]

/-- Every run of `checkKey` accepts or fails with one of `check`'s seven codes. The paths that fail
    with `Err.invalidArgument` (a `sol_sha256` or `sol_memcmp_` argument error) are unreachable. -/
theorem checkKey_codes (reg progId ixPtr ixLen : UInt64) (s : SvmState)
    (hspA : s.stackSp.toNat % 8 = 0) (hsp : 256 ≤ s.stackSp.toNat)
    (hix : s.stackSp.toNat ≤ ixPtr.toNat) (hixW : ixPtr.toNat + ixLen.toNat < 2 ^ 64)
    (hdat : s.stackSp.toNat ≤ (AccountView.dataPtr reg).toNat)
    (hdatW : (AccountView.dataPtr reg).toNat + 114 ≤ 2 ^ 64) :
    outcome (checkKey reg progId ixPtr ixLen s) ∈
      [.ok (), .error Err.illegalOwner, .error Err.invalidAccountData,
        .error Err.invalidInstructionData, .error ERR_SCHEME_NOT_ACCEPTED, .error ERR_BAD_KEY_SET,
        .error ERR_KEY_NOT_LISTED, .error ERR_ROOT_MISMATCH] := by
  have h := checkKey_outcome reg progId ixPtr ixLen s hspA hsp hix hixW hdat hdatW
  dsimp only at h
  rw [h]
  unfold check
  repeat' split
  all_goals simp

/-! ### Binding, end to end -/

/-- If `checkKey` accepts against a registry account whose stored root an honest wallet registered
    for the key set `keySet₀` and the keys `pkOf`, then the spend carries that key set, a
    `(scheme_id, key_index)` the key set commits to, and the key registered for it; otherwise
    SHA-256 has a collision. -/
theorem checkKey_binding (reg progId ixPtr ixLen : UInt64) (s s' : SvmState)
    (hspA : s.stackSp.toNat % 8 = 0) (hsp : 256 ≤ s.stackSp.toNat)
    (hix : s.stackSp.toNat ≤ ixPtr.toNat) (hixW : ixPtr.toNat + ixLen.toNat < 2 ^ 64)
    (hdat : s.stackSp.toNat ≤ (AccountView.dataPtr reg).toNat)
    (hdatW : (AccountView.dataPtr reg).toNat + 114 ≤ 2 ^ 64)
    (keySet₀ : Bytes) (pkOf : UInt16 × UInt16 → Bytes)
    (hroot : s.readBytes (AccountView.dataPtr reg + ROOT_OFF) 32 =
      honestRoot Sha256.hash (s.readBytes (AccountView.dataPtr reg + WALLET_OFF) 32) keySet₀ pkOf)
    (hok : checkKey reg progId ixPtr ixLen s = .ok () s') :
    let scheme := s.readU16 ixPtr
    let keyIndex := s.readU16 (ixPtr + 2)
    let n := s.readU8 (ixPtr + 4)
    let proof := ixPtr + HEAD_LEN + (1 + 3 * n.toUInt64)
    (s.readBytes (ixPtr + HEAD_LEN) (1 + 3 * n.toNat) = keySet₀ ∧
      (scheme, keyIndex) ∈ committed (entriesOf keySet₀.tail) ∧
      s.readBytes (proof + PROOF_LEN) (pkLen scheme).toNat = pkOf (scheme, keyIndex)) ∨
    Collision Sha256.hash := by
  dsimp only
  have h := checkKey_outcome reg progId ixPtr ixLen s hspA hsp hix hixW hdat hdatW
  dsimp only at h
  rw [hok, show outcome (SvmStep.ok () s') = .ok () from rfl, hroot] at h
  exact binding Sha256.hash_length (sibs_length _ _ 5) h.symm

end Examples.PqKeyRegistry.Proofs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.PqKeyRegistry.")
