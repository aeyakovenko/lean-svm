import LeanSVM.Verify.Memory
import LeanSVM.Verify.Hygiene

/-! Byte-level memory equality recovered from equal typed reads (`readU8/U32/U64/Pubkey`), in pointwise
`∀ x` form and in `memEqRange` form. -/

namespace LeanSVM.Verify.ReadBytesInverse

open LeanSVM

/-- Little-endian assembly of a 32-bit word from four bytes. -/
def u32Of (a0 a1 a2 a3 : UInt8) : UInt32 :=
  a0.toUInt32 ||| (a1.toUInt32 <<< 8) ||| (a2.toUInt32 <<< 16) ||| (a3.toUInt32 <<< 24)

theorem u32Of_inj {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8} (h : u32Of a0 a1 a2 a3 = u32Of b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have z0 : ∀ a : UInt8, a.toUInt32.toUInt8 = a := by decide
  have y0 : ∀ a : UInt8, (a.toUInt32 <<< 8).toUInt8 = 0 := by decide
  have y1 : ∀ a : UInt8, (a.toUInt32 <<< 16).toUInt8 = 0 := by decide
  have y2 : ∀ a : UInt8, (a.toUInt32 <<< 24).toUInt8 = 0 := by decide
  have w0 : ∀ a : UInt8, (a.toUInt32 >>> 8).toUInt8 = 0 := by decide
  have w1 : ∀ a : UInt8, ((a.toUInt32 <<< 8) >>> 8).toUInt8 = a := by decide
  have w2 : ∀ a : UInt8, ((a.toUInt32 <<< 16) >>> 8).toUInt8 = 0 := by decide
  have w3 : ∀ a : UInt8, ((a.toUInt32 <<< 24) >>> 8).toUInt8 = 0 := by decide
  have v0 : ∀ a : UInt8, (a.toUInt32 >>> 16).toUInt8 = 0 := by decide
  have v1 : ∀ a : UInt8, ((a.toUInt32 <<< 8) >>> 16).toUInt8 = 0 := by decide
  have v2 : ∀ a : UInt8, ((a.toUInt32 <<< 16) >>> 16).toUInt8 = a := by decide
  have v3 : ∀ a : UInt8, ((a.toUInt32 <<< 24) >>> 16).toUInt8 = 0 := by decide
  have u0 : ∀ a : UInt8, (a.toUInt32 >>> 24).toUInt8 = 0 := by decide
  have u1 : ∀ a : UInt8, ((a.toUInt32 <<< 8) >>> 24).toUInt8 = 0 := by decide
  have u2 : ∀ a : UInt8, ((a.toUInt32 <<< 16) >>> 24).toUInt8 = 0 := by decide
  have u3 : ∀ a : UInt8, ((a.toUInt32 <<< 24) >>> 24).toUInt8 = a := by decide
  have e0 := congrArg (fun x : UInt32 => x.toUInt8) h
  have e1 := congrArg (fun x : UInt32 => (x >>> 8).toUInt8) h
  have e2 := congrArg (fun x : UInt32 => (x >>> 16).toUInt8) h
  have e3 := congrArg (fun x : UInt32 => (x >>> 24).toUInt8) h
  unfold u32Of at e0 e1 e2 e3
  simp only [UInt32.shiftRight_or, UInt32.toUInt8_or, z0, y0, y1, y2, w0, w1, w2, w3, v0, v1, v2, v3,
    u0, u1, u2, u3, UInt8.zero_or, UInt8.or_zero] at e0 e1 e2 e3
  exact ⟨e0, e1, e2, e3⟩

theorem u64Of_inj {lo hi lo' hi' : UInt32}
    (h : lo.toUInt64 ||| (hi.toUInt64 <<< 32) = lo'.toUInt64 ||| (hi'.toUInt64 <<< 32)) :
    lo = lo' ∧ hi = hi' := by
  have lowOf (l h : UInt32) : (l.toUInt64 ||| (h.toUInt64 <<< 32)).toUInt32 = l := by
    simp only [UInt64.toUInt32_or]
    have hz : (h.toUInt64 <<< 32).toUInt32 = 0 := by
      apply UInt32.toNat_inj.mp
      simp [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.shiftLeft_eq]
    simp [hz]
  have highOf (l h : UInt32) : ((l.toUInt64 ||| (h.toUInt64 <<< 32)) >>> 32).toUInt32 = h := by
    apply UInt32.toNat_inj.mp
    have hl := l.toNat_lt
    have hh := h.toNat_lt
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
      UInt32.toNat_toUInt64]
    have s : UInt64.toNat 32 % 64 = 32 := rfl
    have e : h.toNat <<< 32 % 2 ^ 64 = h.toNat <<< 32 := by
      rw [Nat.shiftLeft_eq]
      omega
    rw [s, e, Nat.shiftRight_or_distrib]
    have a : l.toNat >>> 32 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [a, Nat.zero_or, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  exact ⟨(lowOf lo hi).symm.trans ((congrArg UInt64.toUInt32 h).trans (lowOf lo' hi')),
    (highOf lo hi).symm.trans ((congrArg (fun x : UInt64 => (x >>> 32).toUInt32) h).trans (highOf lo' hi'))⟩

theorem eq_add_of_toNat {a x k : UInt64} (hNW : a.toNat + k.toNat < 2 ^ 64)
    (h : x.toNat = a.toNat + k.toNat) : x = a + k :=
  UInt64.toNat_inj.mp (h.trans (u64_add_toNat_noWrap hNW).symm)

/-- Equal byte reads are equal bytes. -/
theorem memEq_of_readU8 {s s' : SvmState} {a : UInt64} (h : s.readU8 a = s'.readU8 a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 1 → s.mem x = s'.mem x := by
  intro x h1 h2
  rw [UInt64.toNat_inj.mp (by omega : x.toNat = a.toNat)]
  exact h

/-- Equal 32-bit reads force equal bytes over the whole word (the end may touch `2 ^ 64`). -/
theorem memEq_of_readU32_le {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 4 ≤ 2 ^ 64)
    (h : s.readU32 a = s'.readU32 a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 4 → s.mem x = s'.mem x := by
  obtain ⟨e0, e1, e2, e3⟩ := u32Of_inj h
  have k1 : (1 : UInt64).toNat = 1 := rfl
  have k2 : (2 : UInt64).toNat = 2 := rfl
  have k3 : (3 : UInt64).toNat = 3 := rfl
  intro x h1 h2
  have hx := x.toNat_lt
  rcases (by omega : x.toNat = a.toNat ∨ x.toNat = a.toNat + 1 ∨ x.toNat = a.toNat + 2 ∨
      x.toNat = a.toNat + 3) with c | c | c | c
  · rw [UInt64.toNat_inj.mp c]
    exact e0
  · rw [eq_add_of_toNat (a := a) (x := x) (k := 1) (by omega) (by omega)]
    exact e1
  · rw [eq_add_of_toNat (a := a) (x := x) (k := 2) (by omega) (by omega)]
    exact e2
  · rw [eq_add_of_toNat (a := a) (x := x) (k := 3) (by omega) (by omega)]
    exact e3

theorem memEq_of_readU32 {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 4 < 2 ^ 64)
    (h : s.readU32 a = s'.readU32 a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 4 → s.mem x = s'.mem x :=
  memEq_of_readU32_le (by omega) h

/-- Equal 64-bit reads force equal bytes over the whole word (the end may touch `2 ^ 64`). -/
theorem memEq_of_readU64_le {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 8 ≤ 2 ^ 64)
    (h : s.readU64 a = s'.readU64 a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → s.mem x = s'.mem x := by
  obtain ⟨lo, hi⟩ := u64Of_inj h
  have k4 : (4 : UInt64).toNat = 4 := rfl
  have a4 : (a + 4).toNat = a.toNat + 4 := u64_add_toNat_noWrap (by omega)
  intro x h1 h2
  by_cases hx : x.toNat < a.toNat + 4
  · exact memEq_of_readU32_le (by omega) lo x h1 hx
  · exact memEq_of_readU32_le (a := a + 4) (by omega) hi x (by omega) (by omega)

theorem memEq_of_readU64 {s s' : SvmState} {a : UInt64}
    (hNW : a.toNat + 8 < 2 ^ 64)
    (h : s.readU64 a = s'.readU64 a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → s.mem x = s'.mem x :=
  memEq_of_readU64_le (by omega) h

/-- Equal pubkey reads force equal bytes over the whole key (the end may touch `2 ^ 64`). -/
theorem memEq_of_readPubkey_le {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 32 ≤ 2 ^ 64)
    (h : readPubkey s a = readPubkey s' a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 32 → s.mem x = s'.mem x := by
  have k8 : (8 : UInt64).toNat = 8 := rfl
  have k16 : (16 : UInt64).toNat = 16 := rfl
  have k24 : (24 : UInt64).toNat = 24 := rfl
  have a8 : (a + 8).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have a16 : (a + 16).toNat = a.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have a24 : (a + 24).toNat = a.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have p0 := congrArg Pubkey.w0 h
  have p1 := congrArg Pubkey.w1 h
  have p2 := congrArg Pubkey.w2 h
  have p3 := congrArg Pubkey.w3 h
  intro x h1 h2
  by_cases c1 : x.toNat < a.toNat + 8
  · exact memEq_of_readU64_le (by omega) p0 x h1 c1
  · by_cases c2 : x.toNat < a.toNat + 16
    · exact memEq_of_readU64_le (a := a + 8) (by omega) p1 x (by omega) (by omega)
    · by_cases c3 : x.toNat < a.toNat + 24
      · exact memEq_of_readU64_le (a := a + 16) (by omega) p2 x (by omega) (by omega)
      · exact memEq_of_readU64_le (a := a + 24) (by omega) p3 x (by omega) (by omega)

theorem memEq_of_readPubkey {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 32 < 2 ^ 64)
    (h : readPubkey s a = readPubkey s' a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 32 → s.mem x = s'.mem x :=
  memEq_of_readPubkey_le (by omega) h

/-! ### `memEqRange` forms -/

theorem memEqRange_of_readU8 {s s' : SvmState} {a : UInt64} (h : s.readU8 a = s'.readU8 a) :
    memEqRange s.mem s'.mem a 1 := fun x hx =>
  memEq_of_readU8 h x hx.1 (by
      have := hx.2
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega)

theorem memEqRange_of_readU32 {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 4 ≤ 2 ^ 64)
    (h : s.readU32 a = s'.readU32 a) : memEqRange s.mem s'.mem a 4 := fun x hx =>
  memEq_of_readU32_le hNW h x hx.1 (by
      have := hx.2
      have h4 : (4 : UInt64).toNat = 4 := rfl
      omega)

theorem memEqRange_of_readU64 {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 8 ≤ 2 ^ 64)
    (h : s.readU64 a = s'.readU64 a) : memEqRange s.mem s'.mem a 8 := fun x hx =>
  memEq_of_readU64_le hNW h x hx.1 (by
      have := hx.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega)

theorem memEqRange_of_readPubkey {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 32 ≤ 2 ^ 64)
    (h : readPubkey s a = readPubkey s' a) : memEqRange s.mem s'.mem a 32 := fun x hx =>
  memEq_of_readPubkey_le hNW h x hx.1
    (by
      have := hx.2
      have h32 : (32 : UInt64).toNat = 32 := rfl
      omega)

/-- Adjacent covered intervals `[a, a + n1)` and `[a + n1, a + n1 + n2)` combine unconditionally. -/
theorem memEqRange_append {m1 m2 : UInt64 → UInt8} {a n1 n2 : UInt64}
    (h1 : memEqRange m1 m2 a n1) (h2 : memEqRange m1 m2 (a + n1) n2) :
    memEqRange m1 m2 a (n1 + n2) := by
  intro x hx
  have := x.toNat_lt
  have hn : (n1 + n2).toNat ≤ n1.toNat + n2.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_le _ _
  obtain ⟨hx1, hx2⟩ := hx
  by_cases c : x.toNat < a.toNat + n1.toNat
  · exact h1 x ⟨hx1, c⟩
  · have ha : (a + n1).toNat = a.toNat + n1.toNat := u64_add_toNat_noWrap (by omega)
    exact h2 x ⟨by omega, by omega⟩

end LeanSVM.Verify.ReadBytesInverse

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ReadBytesInverse."
