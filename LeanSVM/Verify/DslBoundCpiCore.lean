import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.DslCpiBind
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslBoundCpiCore

Shared core primitives for `lean-svm#138` (`DslBoundCpiExt`) and `lean-svm#140` (`DslCreatePdaCpi`):
1. `TargetKey ι`: runtime or constant 32-byte pubkey target + `requireProgTarget`.
2. `IxAtom` / `IxBytes`: declarative little-endian stack-serialized CPI instruction payloads +
   byte-exact `IxBytes.write_spec`.
3. `PdaSpecN ι`: declarative 2/3/4-seed PDA signer spec (`writePdaSigner2`/`3`/`4`, 0 heap) +
   `pdaWrite_spec` framing theorem.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslBoundCpiExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslCpiEffect

/-! ### 1. Runtime & Constant Target Keys (`TargetKey`) -/

/-- Target pubkey for a bound CPI or account owner: compile-time constant or runtime `Query.Key ι`. -/
inductive TargetKey (ι : Type) where
  | const (pk : Pubkey)
  | key   (k : Query.Key ι)

namespace TargetKey
variable {ι : Type}

abbrev program : TargetKey ι := .key .program
abbrev account (i : ι) : TargetKey ι := .key (.account i)
abbrev owner (i : ι) : TargetKey ι := .key (.owner i)
abbrev field (i : ι) (off : UInt64) : TargetKey ι := .key (.field i off)

def eval (x : Query.Inputs ι) : TargetKey ι → Pubkey
  | .const pk => pk
  | .key k    => k.get x

def fits (x : Query.Inputs ι) : TargetKey ι → Prop
  | .const _ => True
  | .key k   => k.fits x

def read (s : SvmState) (p : Query.Cursor ι) : TargetKey ι → Pubkey
  | .const pk => pk
  | .key k    => readPubkey s (k.ptr p)

theorem read_eq_eval {l : Nat} {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (t : TargetKey ι) (hFit : t.fits x) :
    t.read s p = t.eval x := by
  cases t with
  | const _ => rfl
  | key k => exact hDec.key k hFit

end TargetKey

theorem pubkeyEq_eval_ext (a b : Ptr) (s : SvmState) :
    pubkeyEq a b s = .ok (decide (readPubkey s a = readPubkey s b)) s := by
  have hBool :
      (if (s.readU64 a != s.readU64 b) = true then false
       else if (s.readU64 (a + 8) != s.readU64 (b + 8)) = true then false
       else if (s.readU64 (a + 16) != s.readU64 (b + 16)) = true then false
       else s.readU64 (a + 24) == s.readU64 (b + 24)) =
      decide (readPubkey s a = readPubkey s b) := by
    unfold readPubkey
    by_cases h0 : s.readU64 a = s.readU64 b
    · by_cases h1 : s.readU64 (a + 8) = s.readU64 (b + 8)
      · by_cases h2 : s.readU64 (a + 16) = s.readU64 (b + 16)
        · by_cases h3 : s.readU64 (a + 24) = s.readU64 (b + 24)
          · simp [h0, h1, h2, h3]
          · simp only [h0, h1, h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              beq_eq_false_iff_ne.mpr h3]
            exact (decide_eq_false fun h => h3 (congrArg Pubkey.w3 h)).symm
        · simp only [h0, h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            bne_iff_ne.mpr h2]
          exact (decide_eq_false fun h => h2 (congrArg Pubkey.w2 h)).symm
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne.mpr h1]
        exact (decide_eq_false fun h => h1 (congrArg Pubkey.w1 h)).symm
    · simp only [bne_iff_ne.mpr h0, ↓reduceIte]
      exact (decide_eq_false fun h => h0 (congrArg Pubkey.w0 h)).symm
  rw [← hBool]
  unfold pubkeyEq
  simp only [rawLoadU64, Bind.bind, SolanaM.bind, Pure.pure]
  split
  · rfl
  · simp only [rawLoadU64, SolanaM.bind]
    split
    · rfl
    · simp only [rawLoadU64, SolanaM.bind]
      split
      · rfl
      · rfl

/-- Reducible `Query.Key.ptr` alias so `dsl_entry` beta-reduces `p.slot i` completely (0 heap). -/
@[dsl_unroll] abbrev keyPtrExt {ι : Type} (p : Query.Cursor ι) : Query.Key ι → Ptr
  | .program     => p.pid
  | .account i   => AccountView.keyPtr (p.slot i)
  | .owner i     => AccountView.ownerPtr (p.slot i)
  | .field i off => AccountView.dataPtr (p.slot i) + off

private theorem keyPtrExt_eq_ptr {ι : Type} (p : Query.Cursor ι) (k : Query.Key ι) :
    keyPtrExt p k = k.ptr p := by
  cases k with | program => rfl | account _ => rfl | owner _ => rfl | field _ _ => rfl

/-- Pin `program`'s 32-byte key against a constant or runtime `TargetKey ι`. -/
@[inline, dsl_unroll] def requireProgTarget {ι : Type} (program : AccountView) (target : TargetKey ι)
    (p : Query.Cursor ι) (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit :=
  match target with
  | .const pk => requirePubkeyEq program pk err
  | .key k => do
    let ok ← pubkeyEq (AccountView.keyPtr program) (keyPtrExt p k)
    SolanaM.require ok err

theorem requireProgTarget_ok_iff {ι : Type} (program : AccountView) (target : TargetKey ι)
    (p : Query.Cursor ι) (err : UInt64) (s s' : SvmState) :
    requireProgTarget program target p err s = .ok () s' ↔
      s' = s ∧ accKey s program = target.read s p := by
  cases target with
  | const pk =>
    simpa [requireProgTarget, TargetKey.read] using
      (requirePubkeyEq_ok_iff (acc := program) (expected := pk) (err := err) (s := s) (s' := s'))
  | key k =>
    unfold requireProgTarget TargetKey.read accKey
    simp only [Bind.bind, SolanaM.bind, keyPtrExt_eq_ptr, pubkeyEq_eval_ext, SolanaM.require]
    by_cases hEq : readPubkey s (AccountView.keyPtr program) = readPubkey s (k.ptr p)
    · simp only [hEq, decide_true, ↓reduceIte, SolanaM.pure, SvmStep.ok.injEq, true_and, and_true]
      exact ⟨Eq.symm, Eq.symm⟩
    · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, and_false,
        iff_false]
      rintro ⟨⟩

theorem requireProgTarget_reject {ι : Type} (program : AccountView) (target : TargetKey ι)
    (p : Query.Cursor ι) (err : UInt64) (s : SvmState)
    (hNe : accKey s program ≠ target.read s p) :
    requireProgTarget program target p err s = .err err s := by
  cases target with
  | const pk =>
    unfold requireProgTarget requirePubkeyEq accKey readPubkey at *
    cases pk with
    | mk w0 w1 w2 w3 =>
      simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, u64_add_0, SolanaM.require]
      have hF : (s.readU64 (AccountView.keyPtr program) == w0 &&
          s.readU64 (AccountView.keyPtr program + 8) == w1 &&
          s.readU64 (AccountView.keyPtr program + 16) == w2 &&
          s.readU64 (AccountView.keyPtr program + 24) == w3) = false := by
        cases hB : (s.readU64 (AccountView.keyPtr program) == w0 &&
            s.readU64 (AccountView.keyPtr program + 8) == w1 &&
            s.readU64 (AccountView.keyPtr program + 16) == w2 &&
            s.readU64 (AccountView.keyPtr program + 24) == w3) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hB
          exact absurd (by
            simp only [TargetKey.read, Pubkey.mk.injEq]
            exact ⟨hB.1.1.1, hB.1.1.2, hB.1.2, hB.2⟩) hNe
      simp [hF, SolanaM.fail]
  | key k =>
    unfold requireProgTarget TargetKey.read accKey at *
    simp only [Bind.bind, SolanaM.bind, keyPtrExt_eq_ptr, pubkeyEq_eval_ext, hNe, decide_false,
      SolanaM.require, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]

/-! ### 2. Declarative Stack-Serialized Instruction Data (`IxBytes`) -/

/-- Atomic little-endian instruction-data field (`u8` / `u16` / `u32` / `u64`). -/
inductive IxAtom where
  | u8  (v : UInt8)
  | u16 (v : UInt16)
  | u32 (v : UInt32)
  | u64 (v : UInt64)
  deriving DecidableEq, Repr

def u16ToLeBytesExt (v : UInt16) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8]

def IxAtom.byteLen : IxAtom → Nat
  | .u8 _  => 1
  | .u16 _ => 2
  | .u32 _ => 4
  | .u64 _ => 8
def IxAtom.toBytes : IxAtom → List UInt8
  | .u8 v  => [v]
  | .u16 v => u16ToLeBytesExt v
  | .u32 v => u32ToLeBytes v
  | .u64 v => u64ToLeBytes v
theorem IxAtom.toBytes_length (a : IxAtom) : a.toBytes.length = a.byteLen := by
  cases a with | u8 _ => rfl | u16 _ => rfl | u32 _ => rfl | u64 _ => rfl
abbrev IxAtom.write (buf : Ptr) (off : UInt64) : IxAtom → SolanaM Unit
  | .u8 v  => storeU8 buf off v
  | .u16 v => storeU16 buf off v
  | .u32 v => storeU32 buf off v
  | .u64 v => storeU64 buf off v
def writeIxAtoms (buf : Ptr) (off : UInt64) : List IxAtom → SolanaM Unit → SolanaM Unit
  | [],      done => done
  | a :: xs, done => a.write buf off >>= fun _ =>
      writeIxAtoms buf (off + UInt64.ofNat a.byteLen) xs done
def ixAtomsByteLen : List IxAtom → Nat
  | []      => 0
  | a :: xs => a.byteLen + ixAtomsByteLen xs
def ixAtomsToBytes : List IxAtom → List UInt8
  | []      => []
  | a :: xs => a.toBytes ++ ixAtomsToBytes xs

theorem ixAtomsToBytes_length (xs : List IxAtom) :
    (ixAtomsToBytes xs).length = ixAtomsByteLen xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [ixAtomsToBytes, ixAtomsByteLen, IxAtom.toBytes_length, ih]

structure IxBytes where
  atoms : List IxAtom
  len   : UInt64
  lenEq : len = UInt64.ofNat (ixAtomsByteLen atoms)
  emit  : Ptr → UInt64 → SolanaM Unit → SolanaM Unit
  valid : ∀ buf off done, emit buf off done = writeIxAtoms buf off atoms done

namespace IxBytes

def byteLen (xs : IxBytes) : Nat := ixAtomsByteLen xs.atoms
def toBytes (xs : IxBytes) : List UInt8 := ixAtomsToBytes xs.atoms

theorem toBytes_length (xs : IxBytes) : xs.toBytes.length = xs.byteLen :=
  ixAtomsToBytes_length xs.atoms

@[inline, dsl_unroll] def nil : IxBytes :=
  ⟨[], 0, rfl, fun _ _ done => done, fun _ _ _ => rfl⟩

@[inline, dsl_unroll] def u8 (v : UInt8) (next : IxBytes) : IxBytes :=
  ⟨.u8 v :: next.atoms, 1 + next.len, by
    rw [next.lenEq, ixAtomsByteLen, IxAtom.byteLen, UInt64.ofNat_add]
    rfl,
    fun buf off done => storeU8 buf off v >>= fun _ => next.emit buf (off + 1) done,
    fun buf off done => by simp [writeIxAtoms, IxAtom.write, IxAtom.byteLen, next.valid]⟩
@[inline, dsl_unroll] def u16 (v : UInt16) (next : IxBytes) : IxBytes :=
  ⟨.u16 v :: next.atoms, 2 + next.len, by
    rw [next.lenEq, ixAtomsByteLen, IxAtom.byteLen, UInt64.ofNat_add]
    rfl,
    fun buf off done => storeU16 buf off v >>= fun _ => next.emit buf (off + 2) done,
    fun buf off done => by simp [writeIxAtoms, IxAtom.write, IxAtom.byteLen, next.valid]⟩
@[inline, dsl_unroll] def u32 (v : UInt32) (next : IxBytes) : IxBytes :=
  ⟨.u32 v :: next.atoms, 4 + next.len, by
    rw [next.lenEq, ixAtomsByteLen, IxAtom.byteLen, UInt64.ofNat_add]
    rfl,
    fun buf off done => storeU32 buf off v >>= fun _ => next.emit buf (off + 4) done,
    fun buf off done => by simp [writeIxAtoms, IxAtom.write, IxAtom.byteLen, next.valid]⟩
@[inline, dsl_unroll] def u64 (v : UInt64) (next : IxBytes) : IxBytes :=
  ⟨.u64 v :: next.atoms, 8 + next.len, by
    rw [next.lenEq, ixAtomsByteLen, IxAtom.byteLen, UInt64.ofNat_add]
    rfl,
    fun buf off done => storeU64 buf off v >>= fun _ => next.emit buf (off + 8) done,
    fun buf off done => by simp [writeIxAtoms, IxAtom.write, IxAtom.byteLen, next.valid]⟩

end IxBytes

theorem add_ofNat_toNat_ext {a : UInt64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + UInt64.ofNat k).toNat = a.toNat + k := by
  have hk : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hk, Nat.mod_eq_of_lt h]

theorem u64_add_assoc_ext (a b c : UInt64) : a + b + c = a + (b + c) := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add, Nat.add_assoc]

theorem ne_of_toNat_ne_ext {a b : UInt64} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun e => h (congrArg UInt64.toNat e)

theorem memReadBytes_congr_ext {m₁ m₂ : Ptr → UInt8} {p : Ptr} {n : Nat}
    (hNW : p.toNat + n < 2 ^ 64)
    (hEq : ∀ k < n, m₁ (p + UInt64.ofNat k) = m₂ (p + UInt64.ofNat k)) :
    memReadBytes m₁ p n = memReadBytes m₂ p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [memReadBytes]
    have h0 := hEq 0 (Nat.zero_lt_succ k)
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
    rw [h0]
    congr 1
    have hp1 : (p + 1).toNat = p.toNat + 1 := add_ofNat_toNat_ext (k := 1) (by omega)
    apply ih (by omega)
    intro j hj
    have hAssoc : p + 1 + UInt64.ofNat j = p + UInt64.ofNat (j + 1) := by
      apply UInt64.toNat_inj.mp
      rw [add_ofNat_toNat_ext (by omega), hp1, add_ofNat_toNat_ext (by omega)]
      omega
    rw [hAssoc]
    exact hEq (j + 1) (Nat.succ_lt_succ hj)

private theorem memReadBytes_append_ext (m : Ptr → UInt8) (p : Ptr) (n₁ n₂ : Nat)
    (hNW : p.toNat + (n₁ + n₂) < 2 ^ 64) :
    memReadBytes m p (n₁ + n₂) =
      memReadBytes m p n₁ ++ memReadBytes m (p + UInt64.ofNat n₁) n₂ := by
  induction n₁ generalizing p with
  | zero => simp [memReadBytes, show UInt64.ofNat 0 = 0 from rfl]
  | succ k ih =>
    have hp1 : (p + 1).toNat = p.toNat + 1 := add_ofNat_toNat_ext (k := 1) (by omega)
    have hShift : p + 1 + UInt64.ofNat k = p + UInt64.ofNat (k + 1) := by
      apply UInt64.toNat_inj.mp
      rw [add_ofNat_toNat_ext (by omega), hp1, add_ofNat_toNat_ext (by omega)]
      omega
    have hSucc : Nat.succ k + n₂ = Nat.succ (k + n₂) := Nat.succ_add k n₂
    rw [hSucc]
    simp only [memReadBytes, List.cons_append]
    rw [ih (p + 1) (by omega), hShift]

private theorem writeU8_frame_ext (s : SvmState) (a : Ptr) (v : UInt8) (p : Ptr) (hNe : p ≠ a) :
    (s.writeU8 a v).mem p = s.mem p := by
  simp [SvmState.writeU8, hNe]

private theorem writeU16_mem_ext (s : SvmState) (a : Ptr) (v : UInt16)
    (hNW : a.toNat + 2 < 2 ^ 64) :
    memReadBytes (s.writeU16 a v).mem a 2 = u16ToLeBytesExt v ∧
    (∀ p, p.toNat < a.toNat ∨ a.toNat + 2 ≤ p.toNat → (s.writeU16 a v).mem p = s.mem p) := by
  have h1 : (a + 1).toNat = a.toNat + 1 := add_ofNat_toNat_ext (k := 1) (by omega)
  constructor
  · simp only [memReadBytes, u16ToLeBytesExt, SvmState.writeU16, SvmState.writeU8]
    have hNe01 : a ≠ a + 1 := ne_of_toNat_ne_ext (by omega)
    simp [hNe01]
  · intro p hp
    simp only [SvmState.writeU16, SvmState.writeU8]
    have h0 : p ≠ a := ne_of_toNat_ne_ext (by omega)
    have h1' : p ≠ a + 1 := ne_of_toNat_ne_ext (by omega)
    simp [h0, h1']

private theorem writeU32_mem_ext (s : SvmState) (a : Ptr) (v : UInt32)
    (hNW : a.toNat + 4 < 2 ^ 64) :
    memReadBytes (s.writeU32 a v).mem a 4 = u32ToLeBytes v ∧
    (∀ p, p.toNat < a.toNat ∨ a.toNat + 4 ≤ p.toNat → (s.writeU32 a v).mem p = s.mem p) := by
  have h1 : (a + 1).toNat = a.toNat + 1 := add_ofNat_toNat_ext (k := 1) (by omega)
  have h2 : (a + 2).toNat = a.toNat + 2 := add_ofNat_toNat_ext (k := 2) (by omega)
  have h3 : (a + 3).toNat = a.toNat + 3 := add_ofNat_toNat_ext (k := 3) (by omega)
  have hp2 : a + 1 + 1 = a + 2 := UInt64.toNat_inj.mp <| by
    rw [UInt64.toNat_add, h1, h2, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hp3 : a + 2 + 1 = a + 3 := UInt64.toNat_inj.mp <| by
    rw [UInt64.toNat_add, h2, h3, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hb0 : v.toUInt16.toUInt8 = v.toUInt8 := UInt8.toNat_inj.mp (by simp [UInt32.toNat_toUInt8])
  have hb2 : (v >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 :=
    UInt8.toNat_inj.mp (by simp [UInt32.toNat_toUInt8])
  have hb1 : (v.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 := UInt8.toNat_inj.mp <| by
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt32.toNat_toUInt16,
      UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (8 : UInt16).toNat % 16 = 8 from rfl, show (8 : UInt32).toNat % 32 = 8 from rfl]
    omega
  have hb3 : ((v >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 24).toUInt8 := UInt8.toNat_inj.mp <| by
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt32.toNat_toUInt16,
      UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (8 : UInt16).toNat % 16 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (24 : UInt32).toNat % 32 = 24 from rfl]
    omega
  have h01 : a ≠ a + 1 := ne_of_toNat_ne_ext (by omega)
  have h02 : a ≠ a + 2 := ne_of_toNat_ne_ext (by omega)
  have h03 : a ≠ a + 3 := ne_of_toNat_ne_ext (by omega)
  have h12 : a + 1 ≠ a + 2 := ne_of_toNat_ne_ext (by omega)
  have h13 : a + 1 ≠ a + 3 := ne_of_toNat_ne_ext (by omega)
  have h23 : a + 2 ≠ a + 3 := ne_of_toNat_ne_ext (by omega)
  constructor
  · simp [memReadBytes, hp2, hp3, u32ToLeBytes, SvmState.writeU32, SvmState.writeU16,
      SvmState.writeU8, hb0, hb1, hb2, hb3, h01, h02, h03, h12, h13, h23]
  · intro p hp
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, hp3]
    simp [ne_of_toNat_ne_ext (a := p) (b := a) (by omega),
      ne_of_toNat_ne_ext (a := p) (b := a + 1) (by omega),
      ne_of_toNat_ne_ext (a := p) (b := a + 2) (by omega),
      ne_of_toNat_ne_ext (a := p) (b := a + 3) (by omega)]

private theorem u32_split_u64_bytes (v : UInt64) :
    u32ToLeBytes v.toUInt32 ++ u32ToLeBytes (v >>> 32).toUInt32 = u64ToLeBytes v := by
  have hB : ∀ (n : Nat) (hn : n < 4),
      ((v.toUInt32 >>> UInt32.ofNat (8 * n)).toUInt8 = (v >>> UInt64.ofNat (8 * n)).toUInt8) ∧
      (((v >>> 32).toUInt32 >>> UInt32.ofNat (8 * n)).toUInt8 =
        (v >>> UInt64.ofNat (32 + 8 * n)).toUInt8) := by
    intro n hn
    have hMod32 : (UInt32.ofNat (8 * n)).toNat % 32 = 8 * n := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hMod64 : (UInt64.ofNat (8 * n)).toNat % 64 = 8 * n := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hMod64Hi : (UInt64.ofNat (32 + 8 * n)).toNat % 64 = 32 + 8 * n := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    constructor
    · apply UInt8.toNat_inj.mp
      simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt64.toNat_toUInt32,
        UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hMod32, hMod64]
      have hPow : 2 ^ (8 * n) * 2 ^ 8 ∣ 2 ^ 32 := by
        rw [← Nat.pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
      rcases hPow with ⟨k, hk⟩
      have hRe : 2 ^ 32 = (2 ^ 8 * k) * 2 ^ (8 * n) := by
        calc 2 ^ 32 = 2 ^ (8 * n) * 2 ^ 8 * k := hk
          _ = 2 ^ (8 * n) * (2 ^ 8 * k) := Nat.mul_assoc ..
          _ = (2 ^ 8 * k) * 2 ^ (8 * n) := Nat.mul_comm ..
      rw [hRe, Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
    · apply UInt8.toNat_inj.mp
      simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt64.toNat_toUInt32,
        UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        show (32 : UInt64).toNat % 64 = 32 from rfl, hMod32, hMod64Hi]
      have hLt : v.toNat / 2 ^ 32 < 2 ^ 32 := by
        have hv := v.toNat_lt
        omega
      rw [Nat.mod_eq_of_lt hLt, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have h0 := hB 0 (by decide)
  have h1 := hB 1 (by decide)
  have h2 := hB 2 (by decide)
  have h3 := hB 3 (by decide)
  unfold u32ToLeBytes u64ToLeBytes
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨h0.1, h1.1, h2.1, h3.1, h0.2, h1.2, h2.2, h3.2⟩

private theorem writeU64_mem_ext (s : SvmState) (a : Ptr) (v : UInt64)
    (hNW : a.toNat + 8 < 2 ^ 64) :
    memReadBytes (s.writeU64 a v).mem a 8 = u64ToLeBytes v ∧
    (∀ p, p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat → (s.writeU64 a v).mem p = s.mem p) := by
  have h4 : (a + 4).toNat = a.toNat + 4 := add_ofNat_toNat_ext (k := 4) (by omega)
  have hLo := writeU32_mem_ext s a v.toUInt32 (by omega)
  have hHi := writeU32_mem_ext (s.writeU32 a v.toUInt32) (a + 4) (v >>> 32).toUInt32 (by omega)
  constructor
  · rw [memReadBytes_append_ext _ a 4 4 (by omega)]
    have hFirst : memReadBytes (s.writeU64 a v).mem a 4 = u32ToLeBytes v.toUInt32 := by
      rw [← hLo.1]
      apply memReadBytes_congr_ext (by omega)
      intro k hk
      have hPk : (a + UInt64.ofNat k).toNat = a.toNat + k := add_ofNat_toNat_ext (by omega)
      exact hHi.2 _ (Or.inl (by omega))
    have hSecond : memReadBytes (s.writeU64 a v).mem (a + UInt64.ofNat 4) 4 =
        u32ToLeBytes (v >>> 32).toUInt32 := hHi.1
    rw [hFirst, hSecond]
    exact u32_split_u64_bytes v
  · intro p hp
    change ((s.writeU32 a v.toUInt32).writeU32 (a + 4) (v >>> 32).toUInt32).mem p = s.mem p
    rw [hHi.2 p (by omega), hLo.2 p (by omega)]

/-- Byte-exact soundness + memory framing for `writeIxAtoms` with continuation `done`. -/
theorem writeIxAtoms_spec (buf off : UInt64) (xs : List IxAtom) (done : SolanaM Unit) (s : SvmState)
    (hNW : (buf + off).toNat + ixAtomsByteLen xs < 2 ^ 64)
    (hOffNW : off.toNat + ixAtomsByteLen xs < 2 ^ 64) :
    ∃ t, writeIxAtoms buf off xs done s = done t ∧
      memReadBytes t.mem (buf + off) (ixAtomsByteLen xs) = ixAtomsToBytes xs ∧
      (∀ p, p.toNat < (buf + off).toNat ∨ (buf + off).toNat + ixAtomsByteLen xs ≤ p.toNat →
        t.mem p = s.mem p) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
      t.callerProgramId = s.callerProgramId ∧ t.cpiTrace = s.cpiTrace ∧
      t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.cpiBaselineMem = s.cpiBaselineMem ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧
      t.txDataAllocated = s.txDataAllocated ∧
      t.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ t.sysvars = s.sysvars := by
  induction xs generalizing off s with
  | nil => exact ⟨s, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons a rest ih =>
    have hLenDef : ixAtomsByteLen (a :: rest) = a.byteLen + ixAtomsByteLen rest := rfl
    have hAtom : ∃ s1, a.write buf off s = .ok () s1 ∧
        memReadBytes s1.mem (buf + off) a.byteLen = a.toBytes ∧
        (∀ p, p.toNat < (buf + off).toNat ∨ (buf + off).toNat + a.byteLen ≤ p.toNat →
          s1.mem p = s.mem p) ∧
        s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
        s1.callerProgramId = s.callerProgramId ∧ s1.cpiTrace = s.cpiTrace ∧
        s1.callerSlotPrivileges = s.callerSlotPrivileges ∧
        s1.cpiBaselineMem = s.cpiBaselineMem ∧ s1.linkedCalleeProgs = s.linkedCalleeProgs ∧
        s1.txDataAllocated = s.txDataAllocated ∧
        s1.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ s1.sysvars = s.sysvars := by
      cases a with
      | u8 v =>
        refine ⟨s.writeU8 (buf + off) v, rfl, ?_, fun p hp => writeU8_frame_ext s _ v p
          (ne_of_toNat_ne_ext (by
            dsimp [IxAtom.byteLen] at hp
            omega)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp [IxAtom.byteLen, memReadBytes, IxAtom.toBytes, SvmState.writeU8]
      | u16 v =>
        have hW := writeU16_mem_ext s (buf + off) v (by
          dsimp [IxAtom.byteLen] at hLenDef ⊢
          omega)
        exact ⟨s.writeU16 (buf + off) v, rfl, hW.1, hW.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | u32 v =>
        have hW := writeU32_mem_ext s (buf + off) v (by
          dsimp [IxAtom.byteLen] at hLenDef ⊢
          omega)
        exact ⟨s.writeU32 (buf + off) v, rfl, hW.1, hW.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | u64 v =>
        have hW := writeU64_mem_ext s (buf + off) v (by
          dsimp [IxAtom.byteLen] at hLenDef ⊢
          omega)
        exact ⟨s.writeU64 (buf + off) v, rfl, hW.1, hW.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s1, hA, hABytes, hAFrame, hSp1, hH1, hP1, hT1, hPr1, hB1, hL1, hTx1, hO1, hY1⟩ := hAtom
    have hNextOff : (off + UInt64.ofNat a.byteLen).toNat = off.toNat + a.byteLen :=
      add_ofNat_toNat_ext (by omega)
    have hNextPtr : buf + (off + UInt64.ofNat a.byteLen) =
        (buf + off) + UInt64.ofNat a.byteLen := (u64_add_assoc_ext buf off _).symm
    have hNextPtrNat : (buf + (off + UInt64.ofNat a.byteLen)).toNat =
        (buf + off).toNat + a.byteLen := by
      rw [hNextPtr, add_ofNat_toNat_ext (by omega)]
    obtain ⟨t, hR, hRBytes, hRFrame, hSp2, hH2, hP2, hT2, hPr2, hB2, hL2, hTx2, hO2, hY2⟩ :=
      ih (off + UInt64.ofNat a.byteLen) s1 (by omega) (by omega)
    refine ⟨t, ?_, ?_, ?_, hSp2.trans hSp1, hH2.trans hH1, hP2.trans hP1, hT2.trans hT1,
      hPr2.trans hPr1, hB2.trans hB1, hL2.trans hL1, hTx2.trans hTx1, hO2.trans hO1, hY2.trans hY1⟩
    · simp only [writeIxAtoms, Bind.bind, SolanaM.bind, hA, hR]
    · rw [hLenDef, memReadBytes_append_ext t.mem (buf + off) a.byteLen (ixAtomsByteLen rest)
        (by omega)]
      have hHead : memReadBytes t.mem (buf + off) a.byteLen = a.toBytes := by
        rw [← hABytes]
        apply memReadBytes_congr_ext (by omega)
        intro k hk
        have hPk : ((buf + off) + UInt64.ofNat k).toNat = (buf + off).toNat + k :=
          add_ofNat_toNat_ext (by omega)
        exact hRFrame _ (Or.inl (by omega))
      rw [hHead, ← hNextPtr, hRBytes]
      rfl
    · intro p hp
      rw [hRFrame p (by omega), hAFrame p (by omega)]

/-- Byte-exact soundness + memory framing for `IxBytes.emit`. -/
theorem IxBytes.write_spec (buf off : UInt64) (xs : IxBytes) (done : SolanaM Unit) (s : SvmState)
    (hNW : (buf + off).toNat + xs.byteLen < 2 ^ 64)
    (hOffNW : off.toNat + xs.byteLen < 2 ^ 64) :
    ∃ t, xs.emit buf off done s = done t ∧
      memReadBytes t.mem (buf + off) xs.byteLen = xs.toBytes ∧
      (∀ p, p.toNat < (buf + off).toNat ∨ (buf + off).toNat + xs.byteLen ≤ p.toNat →
        t.mem p = s.mem p) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
      t.callerProgramId = s.callerProgramId ∧ t.cpiTrace = s.cpiTrace ∧
      t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.cpiBaselineMem = s.cpiBaselineMem ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧
      t.txDataAllocated = s.txDataAllocated ∧
      t.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ t.sysvars = s.sysvars := by
  rw [xs.valid buf off done]
  exact writeIxAtoms_spec buf off xs.atoms done s hNW hOffNW

/-! ### 3. Optional PDA Signer Spec (`PdaSpecN`) -/

/-- Declarative PDA signer specification: 4B LE tag + 0/1/2 `Query.Key` pubkey seeds + 1B bump.
    Marshals onto the stack with 0 heap via `CPI.writePdaSigner2` / `3` / `4`. -/
structure PdaSpecN (ι : Type) where
  tag   : UInt32
  seed1 : Option (Query.Key ι) := none
  seed2 : Option (Query.Key ι) := none
  bump  : UInt8

namespace PdaSpecN
variable {ι : Type}

@[inline] def reserve (spec : PdaSpecN ι) : UInt64 :=
  match spec.seed1, spec.seed2 with
  | none,   none   => 56
  | some _, none   => 72
  | none,   some _ => 72
  | some _, some _ => 88

@[inline, dsl_unroll] def write (spec : PdaSpecN ι) (p : Query.Cursor ι) : SolanaM Ptr :=
  match spec.seed1, spec.seed2 with
  | none, none => do
    let sbuf ← stackAlloc 56
    CPI.writePdaSigner2 sbuf spec.tag spec.bump
  | some k1, none => do
    let sbuf ← stackAlloc 72
    CPI.writePdaSigner3 sbuf spec.tag (keyPtrExt p k1) spec.bump
  | none, some k2 => do
    let sbuf ← stackAlloc 72
    CPI.writePdaSigner3 sbuf spec.tag (keyPtrExt p k2) spec.bump
  | some k1, some k2 => do
    let sbuf ← stackAlloc 88
    CPI.writePdaSigner4 sbuf spec.tag (keyPtrExt p k1) (keyPtrExt p k2) spec.bump

def optReserve : Option (PdaSpecN ι) → UInt64
  | none     => 0
  | some pda => pda.reserve

@[inline, dsl_unroll] def withOpt (opt : Option (PdaSpecN ι)) (p : Query.Cursor ι)
    (k : Ptr → Ptr → SolanaM Unit) : SolanaM Unit :=
  match opt with
  | none     => k 0 0
  | some pda => pda.write p >>= fun grp => k grp 1

end PdaSpecN

theorem stackAlloc_ok_ext (s : SvmState) (r : UInt64)
    (hAl : ((r + 7) &&& 0xfffffffffffffff8) = r) :
    stackAlloc r s = .ok (s.stackSp - r) { s with stackSp := s.stackSp - r } := by
  simp [stackAlloc, rawStackAlloc, hAl]

private theorem add_k_below (base : Ptr) (sp r k w : Nat)
    (hBase : base.toNat = sp - r) (hR : r ≤ sp) (hSp : sp ≤ STACK_MEM_HI.toNat)
    (hKW : k + w ≤ r) :
    (base + UInt64.ofNat k).toNat + w ≤ sp ∧ (base + UInt64.ofNat k).toNat + w < 2 ^ 64 := by
  have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rw [add_ofNat_toNat_ext (by omega), hBase]
  omega

private theorem mem_above_u8 (st : SvmState) (a x : Ptr) (v : UInt8) (h : a.toNat < x.toNat) :
    (st.writeU8 a v).mem x = st.mem x :=
  writeU8_frame_ext st a v x (ne_of_toNat_ne_ext (by omega))

private theorem mem_above_u32 (st : SvmState) (a x : Ptr) (v : UInt32)
    (hNW : a.toNat + 4 < 2 ^ 64) (h : a.toNat + 4 ≤ x.toNat) :
    (st.writeU32 a v).mem x = st.mem x :=
  (writeU32_mem_ext st a v hNW).2 x (Or.inr h)

private theorem mem_above_u64 (st : SvmState) (a x : Ptr) (v : UInt64)
    (hNW : a.toNat + 8 < 2 ^ 64) (h : a.toNat + 8 ≤ x.toNat) :
    (st.writeU64 a v).mem x = st.mem x :=
  (writeU64_mem_ext st a v hNW).2 x (Or.inr h)

theorem pdaWrite_spec {ι : Type} (spec : PdaSpecN ι) (p : Query.Cursor ι) (s : SvmState)
    (hRoom : STACK_MEM_LO.toNat + spec.reserve.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ grp t, spec.write p s = .ok grp t ∧
      t.stackSp = s.stackSp - spec.reserve ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      t.cpiTrace = s.cpiTrace ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hW64 : ∀ (st0 : SvmState) (b off v x : Ptr) (r : Nat),
      b.toNat = s.stackSp.toNat - r → r ≤ s.stackSp.toNat → s.stackSp.toNat ≤ x.toNat →
      off.toNat + 8 ≤ r → (st0.writeU64 (b + off) v).mem x = st0.mem x := by
    intro st0 b off v x r hb hle hx ho
    have h := add_k_below b s.stackSp.toNat r off.toNat 8 hb hle hRoom.2 ho
    rw [UInt64.ofNat_toNat] at h
    exact mem_above_u64 st0 (b + off) x v h.2 (by omega)
  have hW8 : ∀ (st0 : SvmState) (b off x : Ptr) (v : UInt8) (r : Nat),
      b.toNat = s.stackSp.toNat - r → r ≤ s.stackSp.toNat → s.stackSp.toNat ≤ x.toNat →
      off.toNat + 1 ≤ r → (st0.writeU8 (b + off) v).mem x = st0.mem x := by
    intro st0 b off x v r hb hle hx ho
    have h := add_k_below b s.stackSp.toNat r off.toNat 1 hb hle hRoom.2 ho
    rw [UInt64.ofNat_toNat] at h
    exact mem_above_u8 st0 (b + off) x v (by omega)
  have hW32 : ∀ (st0 : SvmState) (b off x : Ptr) (v : UInt32) (r : Nat),
      b.toNat = s.stackSp.toNat - r → r ≤ s.stackSp.toNat → s.stackSp.toNat ≤ x.toNat →
      off.toNat + 4 ≤ r → (st0.writeU32 (b + off) v).mem x = st0.mem x := by
    intro st0 b off x v r hb hle hx ho
    have h := add_k_below b s.stackSp.toNat r off.toNat 4 hb hle hRoom.2 ho
    rw [UInt64.ofNat_toNat] at h
    exact mem_above_u32 st0 (b + off) x v h.2 (by omega)
  have h72Case : ∀ (k1 : Query.Key ι),
      STACK_MEM_LO.toNat + (72 : UInt64).toNat ≤ s.stackSp.toNat →
      ∃ grp t, (do
        let sbuf ← stackAlloc 72
        CPI.writePdaSigner3 sbuf spec.tag (keyPtrExt p k1) spec.bump) s = .ok grp t ∧
      t.stackSp = s.stackSp - 72 ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      t.cpiTrace = s.cpiTrace ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
    intro k1 hRm72
    have hA := stackAlloc_ok_ext s 72 rfl
    have hSp : (s.stackSp - 72).toNat = s.stackSp.toNat - 72 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    simp only [Bind.bind, SolanaM.bind, hA, CPI.writePdaSigner3,
      storeU32, storeU8, storeU64, rawStoreU32, rawStoreU8, rawStoreU64, Pure.pure, SolanaM.pure]
    refine ⟨s.stackSp - 72 + 56, _, rfl, rfl, fun x hx => ?_, rfl, rfl, rfl, rfl, rfl⟩
    simp only [u64_add_assoc_ext]
    rw [hW64 _ _ _ _ x 72 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 72 hSp (by omega) hx (by decide),
      hW64 _ _ _ _ x 72 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 72 hSp (by omega) hx (by decide),
      hW64 _ _ _ _ x 72 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 72 hSp (by omega) hx (by decide),
      hW64 _ _ _ _ x 72 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 72 hSp (by omega) hx (by decide),
      hW8 _ _ _ x _ 72 hSp (by omega) hx (by decide), hW32 _ _ _ x _ 72 hSp (by omega) hx (by decide)]
  cases hS1 : spec.seed1 with
  | none =>
    cases hS2 : spec.seed2 with
    | none =>
      simp only [PdaSpecN.reserve, PdaSpecN.write, hS1, hS2] at hRoom ⊢
      have hA := stackAlloc_ok_ext s 56 rfl
      have hSp : (s.stackSp - 56).toNat = s.stackSp.toNat - 56 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      simp only [Bind.bind, SolanaM.bind, hA, CPI.writePdaSigner2,
        storeU32, storeU8, storeU64, rawStoreU32, rawStoreU8, rawStoreU64, Pure.pure, SolanaM.pure]
      refine ⟨s.stackSp - 56 + 40, _, rfl, rfl, fun x hx => ?_, rfl, rfl, rfl, rfl, rfl⟩
      simp only [u64_add_assoc_ext]
      rw [hW64 _ _ _ _ x 56 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 56 hSp (by omega) hx (by decide),
      hW64 _ _ _ _ x 56 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 56 hSp (by omega) hx (by decide),
      hW64 _ _ _ _ x 56 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 56 hSp (by omega) hx (by decide),
      hW8 _ _ _ x _ 56 hSp (by omega) hx (by decide), hW32 _ _ _ x _ 56 hSp (by omega) hx (by decide)]
    | some k2 =>
      simp only [PdaSpecN.reserve, PdaSpecN.write, hS1, hS2] at hRoom ⊢
      exact h72Case k2 hRoom.1
  | some k1 =>
    cases hS2 : spec.seed2 with
    | none =>
      simp only [PdaSpecN.reserve, PdaSpecN.write, hS1, hS2] at hRoom ⊢
      exact h72Case k1 hRoom.1
    | some k2 =>
      simp only [PdaSpecN.reserve, PdaSpecN.write, hS1, hS2] at hRoom ⊢
      have hA := stackAlloc_ok_ext s 88 rfl
      have hSp : (s.stackSp - 88).toNat = s.stackSp.toNat - 88 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      simp only [Bind.bind, SolanaM.bind, hA, CPI.writePdaSigner4,
        storeU32, storeU8, storeU64, rawStoreU32, rawStoreU8, rawStoreU64, Pure.pure, SolanaM.pure]
      refine ⟨s.stackSp - 88 + 72, _, rfl, rfl, fun x hx => ?_, rfl, rfl, rfl, rfl, rfl⟩
      simp only [u64_add_assoc_ext]
      rw [hW64 _ _ _ _ x 88 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 88 hSp (by omega) hx (by decide),
      hW64 _ _ _ _ x 88 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 88 hSp (by omega) hx (by decide),
      hW64 _ _ _ _ x 88 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 88 hSp (by omega) hx (by decide),
      hW64 _ _ _ _ x 88 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 88 hSp (by omega) hx (by decide),
      hW64 _ _ _ _ x 88 hSp (by omega) hx (by decide), hW64 _ _ _ _ x 88 hSp (by omega) hx (by decide),
      hW8 _ _ _ x _ 88 hSp (by omega) hx (by decide), hW32 _ _ _ x _ 88 hSp (by omega) hx (by decide)]

end LeanSVM.Verify.DslBoundCpiExt
