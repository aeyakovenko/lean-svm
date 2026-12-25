import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.DslSubWordAndSize
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPubkeyQuery

Deliverable for `lean-svm#128` Item `#23` — 32-byte `Pubkey` reads, constant-key / zero-key
comparisons in `Query`, and 32-byte `putPubkey` writes with generic frame lemmas:
1. **32-byte `Pubkey` reads in `Query`:**
   - `pubkeyField i off : Query ι l Pubkey` (4 `loadU64`s, `bounded := Fits x i off 32`).
   - `argPubkey o : Query ι l Pubkey` and `argPubkeyAt o : Query ι l Pubkey` (instruction args).
2. **Constant-key & zero-key comparisons in `Query` (pure scalar BPF, 0 heap):**
   - `pubkeyFieldEqConst i off expected`, `pubkeyFieldIsZero i off`, `pubkeyFieldNonZero i off`.
   - `keyEqConst k expected`, `keyIsZero k`, `keyNonZero k` (works on `.program`, `.account i`,
     `.owner i`, and `.field i off`).
   - Checked guard wrappers `requirePubkeyFieldEqConst`, `requirePubkeyFieldIsZero`,
     `requirePubkeyFieldNonZero`, `requireKeyEqConst`, `requireKeyIsZero`, `requireKeyNonZero`
     with `bounded`, `eval_ok_iff`, and `eval_err_iff` theorems.
3. **32-byte `Pubkey` writes (`putPubkey`) + generic readback & frame lemmas:**
   - `putPubkey off pk next : LeanSVM.Writes` (4 word writes), `apply_putPubkey_read_self`,
     `apply_putPubkey_read_other_byte`, `apply_putPubkey_preserves_other_u64`,
     `apply_putPubkey_preserves_other_pubkey`, and `putPubkey_fits`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPubkeyQuery

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslSubWordAndSize

/-! ### 1. Private Word-Offset & Bitwise-Zero Foundations -/

private theorem fits_sub_of_fits32 {ι : Type} {x : Query.Inputs ι} {i : ι} {off k : UInt64} {kn : Nat}
    (h : Fits x i off 32) (hkn : k.toNat = kn) (hk : kn + 8 ≤ 32) :
    Fits x i (off + k) 8 ∧ (off + k).toNat = off.toNat + kn := by
  unfold Fits AccountRegion.fits at h ⊢
  rw [UInt64.toNat_ofNat'] at h ⊢
  have hModLt : (x.acct i).data.size % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hNoWrap : off.toNat + kn < 2 ^ 64 := by omega
  have hAdd : (off + k).toNat = off.toNat + kn := by
    rw [UInt64.toNat_add, hkn, Nat.mod_eq_of_lt hNoWrap]
  exact ⟨by omega, hAdd⟩

private theorem u64_add_ofNat_toNat {o : UInt64} {k : Nat} (h : o.toNat + k < 2 ^ 64) :
    (o + UInt64.ofNat k).toNat = o.toNat + k := by
  have hK : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hK, Nat.mod_eq_of_lt h]

private theorem u64_or_eq_zero_iff (a b : UInt64) :
    (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro idx hi
      have hb := congrArg (fun x : UInt64 => x.toBitVec.getLsbD idx) h
      simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_ofNat,
        BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb ⊢
      exact hb.1
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro idx hi
      have hb := congrArg (fun x : UInt64 => x.toBitVec.getLsbD idx) h
      simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_ofNat,
        BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb ⊢
      exact hb.2
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem pubkey_or4_beq_zero (w0 w1 w2 w3 : UInt64) :
    ((w0 ||| w1 ||| w2 ||| w3) == 0) = decide (Pubkey.mk w0 w1 w2 w3 = Pubkey.zero) := by
  have hEq : (w0 ||| w1 ||| w2 ||| w3) = 0 ↔ Pubkey.mk w0 w1 w2 w3 = Pubkey.zero := by
    simp only [u64_or_eq_zero_iff, Pubkey.zero, Pubkey.mk.injEq, and_assoc]
  cases h : ((w0 ||| w1 ||| w2 ||| w3) == 0) with
  | true =>
    have hZ := hEq.mp (beq_iff_eq.mp h)
    simp [hZ]
  | false =>
    have hNe : Pubkey.mk w0 w1 w2 w3 ≠ Pubkey.zero := fun hPk => by
      have hZ := hEq.mpr hPk
      rw [hZ, beq_self_eq_true] at h
      cases h
    simp [hNe]

private theorem pubkey_or4_bne_zero (w0 w1 w2 w3 : UInt64) :
    ((w0 ||| w1 ||| w2 ||| w3) != 0) = decide (Pubkey.mk w0 w1 w2 w3 ≠ Pubkey.zero) := by
  simp only [bne, pubkey_or4_beq_zero, decide_not]

private theorem pubkey_eq4_decide (w0 w1 w2 w3 : UInt64) (expected : Pubkey) :
    (w0 == expected.w0 && w1 == expected.w1 && w2 == expected.w2 && w3 == expected.w3) =
      decide (Pubkey.mk w0 w1 w2 w3 = expected) := by
  have h := pubkeyEq4_eq_beq ⟨w0, w1, w2, w3⟩ expected
  dsimp only [pubkeyEq4] at h
  rw [h]
  cases hB : (Pubkey.mk w0 w1 w2 w3 == expected) with
  | true => simp [beq_iff_eq.mp hB]
  | false =>
    have hNe : Pubkey.mk w0 w1 w2 w3 ≠ expected := fun hEq => by
      rw [hEq, beq_self_eq_true] at hB
      cases hB
    simp [hNe]

/-! ### 2. 32-Byte `Pubkey` Reads in `Query` -/

section PubkeyQueries
variable {ι : Type} {l : Nat}

/-- The key of account `i`. -/
@[inline] def readKey (i : ι) : Query ι l Pubkey :=
  ⟨fun p => loadPubkeyAt (AccountView.keyPtr (p.slot i)) 0, fun x => .ok (x.key i), fun _ => True, fun h _ => by
    have hk := h.key (.account i) trivial
    exact (loadPubkeyAt_ok_iff _ 0 _ _ _).mpr ⟨by simpa [Key.ptr, Key.get, u64_add_0] using hk.symm, rfl⟩⟩

/-- The program that owns account `i`. -/
@[inline] def readOwner (i : ι) : Query ι l Pubkey :=
  ⟨fun p => loadPubkeyAt ((Key.owner i).ptr p) 0, fun x => .ok ((Key.owner i).get x), fun _ => True, fun h _ => by
    have hk := h.key (.owner i) trivial
    exact (loadPubkeyAt_ok_iff _ 0 _ _ _).mpr ⟨by simpa [Key.ptr, Key.get, u64_add_0] using hk.symm, rfl⟩⟩

/-- Read a 32-byte `Pubkey` stored at byte offset `off` inside account slot `i`'s data buffer. -/
@[inline, dsl_unroll] def pubkeyField (i : ι) (off : UInt64) : Query ι l Pubkey :=
  ⟨fun p => do
      let base := AccountView.dataPtr (p.slot i)
      let w0 ← loadU64 base off
      let w1 ← loadU64 base (off + 8)
      let w2 ← loadU64 base (off + 16)
      let w3 ← loadU64 base (off + 24)
      Pure.pure ⟨w0, w1, w2, w3⟩,
    fun x => .ok (byteArrayReadPubkey (x.acct i).data off.toNat),
    fun x => Fits x i off 32, by
    intro x p s h fit
    obtain ⟨h0, _⟩ := fits_sub_of_fits32 fit (k := 0) (kn := 0) rfl (by decide)
    obtain ⟨h1, hA1⟩ := fits_sub_of_fits32 fit (k := 8) (kn := 8) rfl (by decide)
    obtain ⟨h2, hA2⟩ := fits_sub_of_fits32 fit (k := 16) (kn := 16) rfl (by decide)
    obtain ⟨h3, hA3⟩ := fits_sub_of_fits32 fit (k := 24) (kn := 24) rfl (by decide)
    have hw0 : loadU64 (AccountView.dataPtr (p.slot i)) off s =
        .ok (byteArrayReadU64 (x.acct i).data off.toNat) s := by
      have h0' : Fits x i off 8 := by simpa using h0
      exact h.word i off h0'
    have hw1 := h.word i (off + 8) h1
    have hw2 := h.word i (off + 16) h2
    have hw3 := h.word i (off + 24) h3
    rw [hA1] at hw1
    rw [hA2] at hw2
    rw [hA3] at hw3
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hw0, hw1, hw2, hw3,
      Query.result, byteArrayReadPubkey]⟩

/-- Read a 32-byte `Pubkey` at fixed offset `o` in the instruction data (`o + 32 ≤ l`). -/
@[inline] def argPubkey (o : UInt64) (fit : o.toNat + 32 ≤ l := by decide)
    (hL : l ≤ 10240 := by decide) : Query ι l Pubkey :=
  ⟨fun p => do
      let w0 ← loadU64 p.ix.ptr o
      let w1 ← loadU64 p.ix.ptr (o + 8)
      let w2 ← loadU64 p.ix.ptr (o + 16)
      let w3 ← loadU64 p.ix.ptr (o + 24)
      Pure.pure ⟨w0, w1, w2, w3⟩,
    fun x => .ok (byteArrayReadPubkey x.ix o.toNat),
    fun _ => True, by
    intro x p s h _
    have hA1 : (o + 8).toNat = o.toNat + 8 := u64_add_ofNat_toNat (k := 8) (by omega)
    have hA2 : (o + 16).toNat = o.toNat + 16 := u64_add_ofNat_toNat (k := 16) (by omega)
    have hA3 : (o + 24).toNat = o.toNat + 24 := u64_add_ofNat_toNat (k := 24) (by omega)
    have hw0 := h.arg o (by omega)
    have hw1 := h.arg (o + 8) (by omega)
    have hw2 := h.arg (o + 16) (by omega)
    have hw3 := h.arg (o + 24) (by omega)
    rw [hA1] at hw1
    rw [hA2] at hw2
    rw [hA3] at hw3
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hw0, hw1, hw2, hw3,
      Query.result, byteArrayReadPubkey]⟩

/-- Read a 32-byte `Pubkey` at dynamic offset `o` in the instruction data. -/
@[inline] def argPubkeyAt (o : UInt64) : Query ι l Pubkey :=
  ⟨fun p => do
      let w0 ← loadU64 p.ix.ptr o
      let w1 ← loadU64 p.ix.ptr (o + 8)
      let w2 ← loadU64 p.ix.ptr (o + 16)
      let w3 ← loadU64 p.ix.ptr (o + 24)
      Pure.pure ⟨w0, w1, w2, w3⟩,
    fun x => .ok (byteArrayReadPubkey x.ix o.toNat),
    fun x => o.toNat + 32 ≤ x.ix.size ∧ o.toNat + 32 < 2 ^ 64, by
    intro x p s h fit
    have hA1 : (o + 8).toNat = o.toNat + 8 := u64_add_ofNat_toNat (k := 8) (by omega)
    have hA2 : (o + 16).toNat = o.toNat + 16 := u64_add_ofNat_toNat (k := 16) (by omega)
    have hA3 : (o + 24).toNat = o.toNat + 24 := u64_add_ofNat_toNat (k := 24) (by omega)
    have hw0 := h.argAt o (by omega)
    have hw1 := h.argAt (o + 8) (by omega)
    have hw2 := h.argAt (o + 16) (by omega)
    have hw3 := h.argAt (o + 24) (by omega)
    rw [hA1] at hw1
    rw [hA2] at hw2
    rw [hA3] at hw3
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hw0, hw1, hw2, hw3,
      Query.result, byteArrayReadPubkey]⟩

/-! ### 3. Constant-Key & Zero-Key Comparisons in `Query` (Pure Scalar BPF) -/

/-- Compare a 32-byte `Pubkey` field at `(i, off)` against a constant `expected : Pubkey`
    using 4 scalar `UInt64` comparisons (zero stack/heap allocation). -/
@[inline] def pubkeyFieldEqConst (i : ι) (off : UInt64) (expected : Pubkey) : Query ι l Bool :=
  ⟨fun p => do
      let base := AccountView.dataPtr (p.slot i)
      let w0 ← loadU64 base off
      let w1 ← loadU64 base (off + 8)
      let w2 ← loadU64 base (off + 16)
      let w3 ← loadU64 base (off + 24)
      Pure.pure (w0 == expected.w0 && w1 == expected.w1 && w2 == expected.w2 && w3 == expected.w3),
    fun x => .ok (decide (byteArrayReadPubkey (x.acct i).data off.toNat = expected)),
    fun x => Fits x i off 32, by
    intro x p s h fit
    obtain ⟨h0, _⟩ := fits_sub_of_fits32 fit (k := 0) (kn := 0) rfl (by decide)
    obtain ⟨h1, hA1⟩ := fits_sub_of_fits32 fit (k := 8) (kn := 8) rfl (by decide)
    obtain ⟨h2, hA2⟩ := fits_sub_of_fits32 fit (k := 16) (kn := 16) rfl (by decide)
    obtain ⟨h3, hA3⟩ := fits_sub_of_fits32 fit (k := 24) (kn := 24) rfl (by decide)
    have hw0 : loadU64 (AccountView.dataPtr (p.slot i)) off s =
        .ok (byteArrayReadU64 (x.acct i).data off.toNat) s := h.word i off (by simpa using h0)
    have hw1 := h.word i (off + 8) h1
    have hw2 := h.word i (off + 16) h2
    have hw3 := h.word i (off + 24) h3
    rw [hA1] at hw1
    rw [hA2] at hw2
    rw [hA3] at hw3
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hw0, hw1, hw2, hw3,
      Query.result, byteArrayReadPubkey, pubkey_eq4_decide]
    rfl⟩

/-- Check whether a 32-byte `Pubkey` field at `(i, off)` is `Pubkey.zero`
    (`(w0 ||| w1 ||| w2 ||| w3) == 0`, 3 BPF `or` + 1 `jeq`). -/
@[inline] def pubkeyFieldIsZero (i : ι) (off : UInt64) : Query ι l Bool :=
  ⟨fun p => do
      let base := AccountView.dataPtr (p.slot i)
      let w0 ← loadU64 base off
      let w1 ← loadU64 base (off + 8)
      let w2 ← loadU64 base (off + 16)
      let w3 ← loadU64 base (off + 24)
      Pure.pure ((w0 ||| w1 ||| w2 ||| w3) == 0),
    fun x => .ok (decide (byteArrayReadPubkey (x.acct i).data off.toNat = Pubkey.zero)),
    fun x => Fits x i off 32, by
    intro x p s h fit
    obtain ⟨h0, _⟩ := fits_sub_of_fits32 fit (k := 0) (kn := 0) rfl (by decide)
    obtain ⟨h1, hA1⟩ := fits_sub_of_fits32 fit (k := 8) (kn := 8) rfl (by decide)
    obtain ⟨h2, hA2⟩ := fits_sub_of_fits32 fit (k := 16) (kn := 16) rfl (by decide)
    obtain ⟨h3, hA3⟩ := fits_sub_of_fits32 fit (k := 24) (kn := 24) rfl (by decide)
    have hw0 : loadU64 (AccountView.dataPtr (p.slot i)) off s =
        .ok (byteArrayReadU64 (x.acct i).data off.toNat) s := h.word i off (by simpa using h0)
    have hw1 := h.word i (off + 8) h1
    have hw2 := h.word i (off + 16) h2
    have hw3 := h.word i (off + 24) h3
    rw [hA1] at hw1
    rw [hA2] at hw2
    rw [hA3] at hw3
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hw0, hw1, hw2, hw3,
      Query.result, byteArrayReadPubkey, pubkey_or4_beq_zero]
    rfl⟩

/-- Check whether a 32-byte `Pubkey` field at `(i, off)` is non-zero. -/
@[inline] def pubkeyFieldNonZero (i : ι) (off : UInt64) : Query ι l Bool :=
  ⟨fun p => do
      let base := AccountView.dataPtr (p.slot i)
      let w0 ← loadU64 base off
      let w1 ← loadU64 base (off + 8)
      let w2 ← loadU64 base (off + 16)
      let w3 ← loadU64 base (off + 24)
      Pure.pure ((w0 ||| w1 ||| w2 ||| w3) != 0),
    fun x => .ok (decide (byteArrayReadPubkey (x.acct i).data off.toNat ≠ Pubkey.zero)),
    fun x => Fits x i off 32, by
    intro x p s h fit
    obtain ⟨h0, _⟩ := fits_sub_of_fits32 fit (k := 0) (kn := 0) rfl (by decide)
    obtain ⟨h1, hA1⟩ := fits_sub_of_fits32 fit (k := 8) (kn := 8) rfl (by decide)
    obtain ⟨h2, hA2⟩ := fits_sub_of_fits32 fit (k := 16) (kn := 16) rfl (by decide)
    obtain ⟨h3, hA3⟩ := fits_sub_of_fits32 fit (k := 24) (kn := 24) rfl (by decide)
    have hw0 : loadU64 (AccountView.dataPtr (p.slot i)) off s =
        .ok (byteArrayReadU64 (x.acct i).data off.toNat) s := h.word i off (by simpa using h0)
    have hw1 := h.word i (off + 8) h1
    have hw2 := h.word i (off + 16) h2
    have hw3 := h.word i (off + 24) h3
    rw [hA1] at hw1
    rw [hA2] at hw2
    rw [hA3] at hw3
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hw0, hw1, hw2, hw3,
      Query.result, byteArrayReadPubkey, pubkey_or4_bne_zero]
    rfl⟩

/-- Compare ANY `Query.Key ι` (`.program`, `.account i`, `.owner i`, or `.field i off`)
    against a constant `expected : Pubkey` using 4 scalar `UInt64` comparisons. -/
@[inline] def keyEqConst (k : Query.Key ι) (expected : Pubkey) : Query ι l Bool :=
  ⟨fun p => do
      let base := k.ptr p
      let w0 ← loadU64 base 0
      let w1 ← loadU64 base 8
      let w2 ← loadU64 base 16
      let w3 ← loadU64 base 24
      Pure.pure (w0 == expected.w0 && w1 == expected.w1 && w2 == expected.w2 && w3 == expected.w3),
    fun x => .ok (decide (k.get x = expected)),
    fun x => k.fits x, by
    intro x p s h fit
    have hKey := h.key k fit
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, loadU64, rawLoadU64,
      UInt64.add_zero, Query.result]
    rw [pubkey_eq4_decide]
    change SvmStep.ok (decide (readPubkey s (k.ptr p) = expected)) s = _
    rw [hKey]⟩

/-- Check whether ANY `Query.Key ι` equals `Pubkey.zero`. -/
@[inline] def keyIsZero (k : Query.Key ι) : Query ι l Bool :=
  ⟨fun p => do
      let base := k.ptr p
      let w0 ← loadU64 base 0
      let w1 ← loadU64 base 8
      let w2 ← loadU64 base 16
      let w3 ← loadU64 base 24
      Pure.pure ((w0 ||| w1 ||| w2 ||| w3) == 0),
    fun x => .ok (decide (k.get x = Pubkey.zero)),
    fun x => k.fits x, by
    intro x p s h fit
    have hKey := h.key k fit
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, loadU64, rawLoadU64,
      UInt64.add_zero, Query.result]
    rw [pubkey_or4_beq_zero]
    change SvmStep.ok (decide (readPubkey s (k.ptr p) = Pubkey.zero)) s = _
    rw [hKey]⟩

/-- Check whether ANY `Query.Key ι` is non-zero. -/
@[inline] def keyNonZero (k : Query.Key ι) : Query ι l Bool :=
  ⟨fun p => do
      let base := k.ptr p
      let w0 ← loadU64 base 0
      let w1 ← loadU64 base 8
      let w2 ← loadU64 base 16
      let w3 ← loadU64 base 24
      Pure.pure ((w0 ||| w1 ||| w2 ||| w3) != 0),
    fun x => .ok (decide (k.get x ≠ Pubkey.zero)),
    fun x => k.fits x, by
    intro x p s h fit
    have hKey := h.key k fit
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, loadU64, rawLoadU64,
      UInt64.add_zero, Query.result]
    rw [pubkey_or4_bne_zero]
    change SvmStep.ok (decide (readPubkey s (k.ptr p) ≠ Pubkey.zero)) s = _
    rw [hKey]⟩

/-! ### 4. Checked Guard Wrappers + `bounded` / `eval_ok_iff` / `eval_err_iff` -/

@[inline] def requirePubkeyFieldEqConst (i : ι) (off : UInt64) (expected : Pubkey)
    (err : UInt64 := Err.invalidAccountData) : Query ι l Unit :=
  pubkeyFieldEqConst i off expected >>= fun ok => Query.check ok err

@[inline] def requirePubkeyFieldIsZero (i : ι) (off : UInt64)
    (err : UInt64 := Err.invalidAccountData) : Query ι l Unit :=
  pubkeyFieldIsZero i off >>= fun ok => Query.check ok err

@[inline] def requirePubkeyFieldNonZero (i : ι) (off : UInt64)
    (err : UInt64 := Err.invalidAccountData) : Query ι l Unit :=
  pubkeyFieldNonZero i off >>= fun ok => Query.check ok err

@[inline] def requireKeyEqConst (k : Query.Key ι) (expected : Pubkey)
    (err : UInt64 := Err.invalidAccountData) : Query ι l Unit :=
  keyEqConst k expected >>= fun ok => Query.check ok err

@[inline] def requireKeyIsZero (k : Query.Key ι)
    (err : UInt64 := Err.invalidAccountData) : Query ι l Unit :=
  keyIsZero k >>= fun ok => Query.check ok err

@[inline] def requireKeyNonZero (k : Query.Key ι)
    (err : UInt64 := Err.invalidAccountData) : Query ι l Unit :=
  keyNonZero k >>= fun ok => Query.check ok err

theorem requirePubkeyFieldEqConst_bounded (i : ι) (off : UInt64) (expected : Pubkey) (err : UInt64)
    {x : Query.Inputs ι} (hFit : Fits x i off 32) :
    (requirePubkeyFieldEqConst (l := l) i off expected err).bounded x :=
  ⟨hFit, fun _ _ => trivial⟩

theorem requirePubkeyFieldIsZero_bounded (i : ι) (off err : UInt64)
    {x : Query.Inputs ι} (hFit : Fits x i off 32) :
    (requirePubkeyFieldIsZero (l := l) i off err).bounded x :=
  ⟨hFit, fun _ _ => trivial⟩

theorem requirePubkeyFieldNonZero_bounded (i : ι) (off err : UInt64)
    {x : Query.Inputs ι} (hFit : Fits x i off 32) :
    (requirePubkeyFieldNonZero (l := l) i off err).bounded x :=
  ⟨hFit, fun _ _ => trivial⟩

theorem requireKeyEqConst_bounded (k : Query.Key ι) (expected : Pubkey) (err : UInt64)
    {x : Query.Inputs ι} (hFit : k.fits x) :
    (requireKeyEqConst (l := l) k expected err).bounded x :=
  ⟨hFit, fun _ _ => trivial⟩

theorem requireKeyIsZero_bounded (k : Query.Key ι) (err : UInt64)
    {x : Query.Inputs ι} (hFit : k.fits x) :
    (requireKeyIsZero (l := l) k err).bounded x :=
  ⟨hFit, fun _ _ => trivial⟩

theorem requireKeyNonZero_bounded (k : Query.Key ι) (err : UInt64)
    {x : Query.Inputs ι} (hFit : k.fits x) :
    (requireKeyNonZero (l := l) k err).bounded x :=
  ⟨hFit, fun _ _ => trivial⟩

theorem requirePubkeyFieldEqConst_eval_ok_iff (i : ι) (off : UInt64) (expected : Pubkey) (err : UInt64)
    (x : Query.Inputs ι) :
    (requirePubkeyFieldEqConst (l := l) i off expected err).eval x = .ok () ↔
      byteArrayReadPubkey (x.acct i).data off.toNat = expected := by
  simp [requirePubkeyFieldEqConst, pubkeyFieldEqConst, Query.check, Query.query_bind]

theorem requirePubkeyFieldEqConst_eval_err_iff (i : ι) (off : UInt64) (expected : Pubkey) (err : UInt64)
    (x : Query.Inputs ι) :
    (requirePubkeyFieldEqConst (l := l) i off expected err).eval x = .error err ↔
      byteArrayReadPubkey (x.acct i).data off.toNat ≠ expected := by
  change (if decide (byteArrayReadPubkey (x.acct i).data off.toNat = expected) = true then Except.ok ()
    else Except.error err) = Except.error err ↔ _
  by_cases h : byteArrayReadPubkey (x.acct i).data off.toNat = expected
  · simp [h]
  · simp [h]

theorem requirePubkeyFieldIsZero_eval_ok_iff (i : ι) (off err : UInt64) (x : Query.Inputs ι) :
    (requirePubkeyFieldIsZero (l := l) i off err).eval x = .ok () ↔
      byteArrayReadPubkey (x.acct i).data off.toNat = Pubkey.zero := by
  simp [requirePubkeyFieldIsZero, pubkeyFieldIsZero, Query.check, Query.query_bind]

theorem requirePubkeyFieldIsZero_eval_err_iff (i : ι) (off err : UInt64) (x : Query.Inputs ι) :
    (requirePubkeyFieldIsZero (l := l) i off err).eval x = .error err ↔
      byteArrayReadPubkey (x.acct i).data off.toNat ≠ Pubkey.zero := by
  change (if decide (byteArrayReadPubkey (x.acct i).data off.toNat = Pubkey.zero) = true then Except.ok ()
    else Except.error err) = Except.error err ↔ _
  by_cases h : byteArrayReadPubkey (x.acct i).data off.toNat = Pubkey.zero
  · simp [h]
  · simp [h]

theorem requirePubkeyFieldNonZero_eval_ok_iff (i : ι) (off err : UInt64) (x : Query.Inputs ι) :
    (requirePubkeyFieldNonZero (l := l) i off err).eval x = .ok () ↔
      byteArrayReadPubkey (x.acct i).data off.toNat ≠ Pubkey.zero := by
  simp [requirePubkeyFieldNonZero, pubkeyFieldNonZero, Query.check, Query.query_bind]

theorem requireKeyEqConst_eval_ok_iff (k : Query.Key ι) (expected : Pubkey) (err : UInt64)
    (x : Query.Inputs ι) :
    (requireKeyEqConst (l := l) k expected err).eval x = .ok () ↔ k.get x = expected := by
  simp [requireKeyEqConst, keyEqConst, Query.check, Query.query_bind]

theorem requireKeyIsZero_eval_ok_iff (k : Query.Key ι) (err : UInt64) (x : Query.Inputs ι) :
    (requireKeyIsZero (l := l) k err).eval x = .ok () ↔ k.get x = Pubkey.zero := by
  simp [requireKeyIsZero, keyIsZero, Query.check, Query.query_bind]

theorem requireKeyNonZero_eval_ok_iff (k : Query.Key ι) (err : UInt64) (x : Query.Inputs ι) :
    (requireKeyNonZero (l := l) k err).eval x = .ok () ↔ k.get x ≠ Pubkey.zero := by
  simp [requireKeyNonZero, keyNonZero, Query.check, Query.query_bind]

end PubkeyQueries

/-! ### 5. 32-Byte `Pubkey` Writes (`putPubkey`) + Generic Readback & Frame Lemmas -/

/-- Write a 32-byte `Pubkey` at byte offset `off` via 4 consecutive `LeanSVM.Writes.put` words. -/
@[inline] def putPubkey (off : UInt64) (pk : Pubkey) (next : LeanSVM.Writes) : LeanSVM.Writes :=
  LeanSVM.Writes.put off pk.w0
    (LeanSVM.Writes.put (off + 8) pk.w1
      (LeanSVM.Writes.put (off + 16) pk.w2
        (LeanSVM.Writes.put (off + 24) pk.w3 next)))

theorem putPubkey_fits {sz : Nat} {off : UInt64} {pk : Pubkey} {next : LeanSVM.Writes}
    (hFit : off.toNat + 32 ≤ sz) (hNoWrap : off.toNat + 32 < 2 ^ 64)
    (hNext : Contract.Fits sz next.words) :
    Contract.Fits sz (putPubkey off pk next).words := by
  intro f hf
  have hA1 : (off + 8).toNat = off.toNat + 8 := u64_add_ofNat_toNat (k := 8) (by omega)
  have hA2 : (off + 16).toNat = off.toNat + 16 := u64_add_ofNat_toNat (k := 16) (by omega)
  have hA3 : (off + 24).toNat = off.toNat + 24 := u64_add_ofNat_toNat (k := 24) (by omega)
  simp only [putPubkey, LeanSVM.Writes.put, List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | hMem
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · exact hNext f hMem

private theorem patch_u64_read_self (a : ByteArray) (off : Nat) (w : UInt64)
    (hFit : off + 8 ≤ a.size) :
    byteArrayReadU64 (patch a off (u64ToLeBytes w)) off = w :=
  Contract.byteArrayReadU64_patch_u64 hFit

private theorem patch_u64_read_other_byte (a : ByteArray) (off : Nat) (w : UInt64)
    {j : Nat} (hOut : j < off ∨ off + 8 ≤ j) :
    byteArrayRead (patch a off (u64ToLeBytes w)) j = byteArrayRead a j := by
  by_cases hJ : j < a.size
  · rw [patch_byte hJ]
    by_cases hGe : off ≤ j
    · have hLen : (u64ToLeBytes w).length = 8 := rfl
      have hNone : (u64ToLeBytes w)[j - off]? = none := List.getElem?_eq_none (by omega)
      simp only [hGe, ↓reduceIte, hNone, Option.getD_none, byteArrayRead, hJ, ↓reduceDIte]
    · simp only [hGe, ↓reduceIte, byteArrayRead, hJ, ↓reduceDIte]
  · simp only [byteArrayRead, patch_size, hJ, ↓reduceDIte]

/-- Reading back a `Pubkey` written with `putPubkey off pk Writes.nil` yields `pk` exactly. -/
theorem apply_putPubkey_read_self (db : AccountDb) (k : Pubkey) (off : UInt64) (pk : Pubkey)
    (hFit : off.toNat + 32 ≤ (db k).data.size) (hNoWrap : off.toNat + 32 < 2 ^ 64) :
    byteArrayReadPubkey
      (((Contract.words k (putPubkey off pk LeanSVM.Writes.nil).words).apply db k).data) off.toNat =
      pk := by
  have hA1 : (off + 8).toNat = off.toNat + 8 := u64_add_ofNat_toNat (k := 8) (by omega)
  have hA2 : (off + 16).toNat = off.toNat + 16 := u64_add_ofNat_toNat (k := 16) (by omega)
  have hA3 : (off + 24).toNat = off.toNat + 24 := u64_add_ofNat_toNat (k := 24) (by omega)
  simp only [putPubkey, LeanSVM.Writes.put, LeanSVM.Writes.nil, Contract.words, Contract.apply,
    ↓reduceIte, hA1, hA2, hA3]
  let d0 := (db k).data
  let d1 := patch d0 off.toNat (u64ToLeBytes pk.w0)
  let d2 := patch d1 (off.toNat + 8) (u64ToLeBytes pk.w1)
  let d3 := patch d2 (off.toNat + 16) (u64ToLeBytes pk.w2)
  let d4 := patch d3 (off.toNat + 24) (u64ToLeBytes pk.w3)
  change byteArrayReadPubkey d4 off.toNat = pk
  have hs0 : d0.size = (db k).data.size := rfl
  have hs1 : d1.size = (db k).data.size := patch_size _ _ _
  have hs2 : d2.size = (db k).data.size := by rw [patch_size, hs1]
  have hs3 : d3.size = (db k).data.size := by rw [patch_size, hs2]
  have hw0 : byteArrayReadU64 d4 off.toNat = pk.w0 := by
    rw [byteArrayReadU64_congr (a := d3) (fun j hj => patch_u64_read_other_byte d3 _ pk.w3 (by omega)),
        byteArrayReadU64_congr (a := d2) (fun j hj => patch_u64_read_other_byte d2 _ pk.w2 (by omega)),
        byteArrayReadU64_congr (a := d1) (fun j hj => patch_u64_read_other_byte d1 _ pk.w1 (by omega))]
    exact patch_u64_read_self d0 off.toNat pk.w0 (by omega)
  have hw1 : byteArrayReadU64 d4 (off.toNat + 8) = pk.w1 := by
    rw [byteArrayReadU64_congr (a := d3) (fun j hj => patch_u64_read_other_byte d3 _ pk.w3 (by omega)),
        byteArrayReadU64_congr (a := d2) (fun j hj => patch_u64_read_other_byte d2 _ pk.w2 (by omega))]
    exact patch_u64_read_self d1 (off.toNat + 8) pk.w1 (by omega)
  have hw2 : byteArrayReadU64 d4 (off.toNat + 16) = pk.w2 := by
    rw [byteArrayReadU64_congr (a := d3) (fun j hj => patch_u64_read_other_byte d3 _ pk.w3 (by omega))]
    exact patch_u64_read_self d2 (off.toNat + 16) pk.w2 (by omega)
  have hw3 : byteArrayReadU64 d4 (off.toNat + 24) = pk.w3 :=
    patch_u64_read_self d3 (off.toNat + 24) pk.w3 (by omega)
  cases pk with
  | mk p0 p1 p2 p3 =>
    unfold byteArrayReadPubkey
    rw [hw0, hw1, hw2, hw3]

/-- Every byte outside `[off, off + 32)` is preserved verbatim by `putPubkey`. -/
theorem apply_putPubkey_read_other_byte (db : AccountDb) (k : Pubkey) (off : UInt64) (pk : Pubkey)
    (hNoWrap : off.toNat + 32 < 2 ^ 64) {j : Nat} (hOut : j < off.toNat ∨ off.toNat + 32 ≤ j) :
    byteArrayRead
      (((Contract.words k (putPubkey off pk LeanSVM.Writes.nil).words).apply db k).data) j =
      byteArrayRead (db k).data j := by
  have hA1 : (off + 8).toNat = off.toNat + 8 := u64_add_ofNat_toNat (k := 8) (by omega)
  have hA2 : (off + 16).toNat = off.toNat + 16 := u64_add_ofNat_toNat (k := 16) (by omega)
  have hA3 : (off + 24).toNat = off.toNat + 24 := u64_add_ofNat_toNat (k := 24) (by omega)
  simp only [putPubkey, LeanSVM.Writes.put, LeanSVM.Writes.nil, Contract.words, Contract.apply,
    ↓reduceIte, hA1, hA2, hA3]
  rw [patch_u64_read_other_byte _ _ pk.w3 (by omega),
      patch_u64_read_other_byte _ _ pk.w2 (by omega),
      patch_u64_read_other_byte _ _ pk.w1 (by omega),
      patch_u64_read_other_byte _ _ pk.w0 (by omega)]

theorem apply_putPubkey_preserves_other_u64 (db : AccountDb) (k : Pubkey) (off : UInt64) (pk : Pubkey)
    (otherOff : Nat) (hNoWrap : off.toNat + 32 < 2 ^ 64)
    (hDisj : otherOff + 8 ≤ off.toNat ∨ off.toNat + 32 ≤ otherOff) :
    byteArrayReadU64
      (((Contract.words k (putPubkey off pk LeanSVM.Writes.nil).words).apply db k).data) otherOff =
      byteArrayReadU64 (db k).data otherOff :=
  byteArrayReadU64_congr fun j hj =>
    apply_putPubkey_read_other_byte db k off pk hNoWrap (by omega)

theorem apply_putPubkey_preserves_other_pubkey (db : AccountDb) (k : Pubkey) (off : UInt64) (pk : Pubkey)
    (otherOff : Nat) (hNoWrap : off.toNat + 32 < 2 ^ 64)
    (hDisj : otherOff + 32 ≤ off.toNat ∨ off.toNat + 32 ≤ otherOff) :
    byteArrayReadPubkey
      (((Contract.words k (putPubkey off pk LeanSVM.Writes.nil).words).apply db k).data) otherOff =
      byteArrayReadPubkey (db k).data otherOff :=
  byteArrayReadPubkey_congr fun j hj =>
    apply_putPubkey_read_other_byte db k off pk hNoWrap (by omega)

end LeanSVM.Verify.DslPubkeyQuery

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPubkeyQuery."
