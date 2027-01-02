import LeanSVM.Verify.DslPdaExtSpec
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaSeedTable

What `PdaSeeds.writeTable` leaves on the stack (`lean-svm#137`). The check with a given bump, the canonical
check and the signer group all write this table, so they agree on the seeds by construction:
- `PdaSeeds.writeTable_frame`: only the 144 bytes of the table change.
- `PdaSeeds.writeTable_exec`: the four seed entries decode to `PdaSeeds.flatBytes`, nothing at or above the old
  stack pointer changes, and the bump entry holds what the caller passed.
- `decodeSignerSeedGroup_snoc`: one more entry adds its bytes at the end.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

theorem ne_of_toNat_ne {a b : UInt64} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun e => h (congrArg UInt64.toNat e)

theorem memReadBytes_congr {m₁ m₂ : UInt64 → UInt8} {p : UInt64} :
    ∀ (n : Nat), (∀ i : Nat, i < n → m₁ (p + UInt64.ofNat i) = m₂ (p + UInt64.ofNat i)) →
      memReadBytes m₁ p n = memReadBytes m₂ p n
  | 0, _ => rfl
  | k + 1, h => by
    simp only [memReadBytes, show m₁ p = m₂ p from by simpa using h 0 (Nat.zero_lt_succ k)]
    congr 1
    refine memReadBytes_congr k fun i hi => ?_
    have hAdd : p + 1 + UInt64.ofNat i = p + UInt64.ofNat (i + 1) := by
      rw [UInt64.add_assoc]
      congr 1
      rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm]
    rw [hAdd]
    exact h (i + 1) (Nat.succ_lt_succ hi)

theorem memReadBytes_4_writeU32_same (s : SvmState) (a : UInt64) (v : UInt32)
    (hNW : a.toNat + 4 ≤ 2 ^ 64) : memReadBytes (s.writeU32 a v).mem a 4 = u32ToLeBytes v := by
  have h1 : (a + 1).toNat = a.toNat + 1 := u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
  have h2 : (a + 2).toNat = a.toNat + 2 := u64_add_ofNat_toNat_noWrap (k := 2) (by omega)
  have h11 : (a + 1 + 1).toNat = a.toNat + 2 := by
    simpa [h1] using u64_add_ofNat_toNat_noWrap (a := a + 1) (k := 1) (by omega)
  have hp2 : a + 1 + 1 = a + 2 := UInt64.toNat_inj.mp (h11.trans h2.symm)
  have h21 : (a + 2 + 1).toNat = a.toNat + 3 := by
    simpa [h2] using u64_add_ofNat_toNat_noWrap (a := a + 2) (k := 1) (by omega)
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
  simp only [memReadBytes, hp2, u32ToLeBytes, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hb0, hb1, hb2, hb3,
    beq_false_of_ne (ne_of_toNat_ne (a := a) (b := a + 1) (by omega)),
    beq_false_of_ne (ne_of_toNat_ne (a := a) (b := a + 2) (by omega)),
    beq_false_of_ne (ne_of_toNat_ne (a := a) (b := a + 2 + 1) (by omega)),
    beq_false_of_ne (ne_of_toNat_ne (a := a + 1) (b := a + 2) (by omega)),
    beq_false_of_ne (ne_of_toNat_ne (a := a + 1) (b := a + 2 + 1) (by omega)),
    beq_false_of_ne (ne_of_toNat_ne (a := a + 2) (b := a + 2 + 1) (by omega))]

theorem writeU32_out (s : SvmState) (a x : UInt64) (v : UInt32) (hNW : a.toNat + 4 ≤ 2 ^ 64)
    (hOut : x.toNat < a.toNat ∨ a.toNat + 4 ≤ x.toNat) : (s.writeU32 a v).mem x = s.mem x :=
  mem_writeU32_outside s a x v hNW fun hIn => by
    unfold inSpan at hIn
    have : (4 : UInt64).toNat = 4 := rfl
    omega

theorem writeU64_out (s : SvmState) (a x v : UInt64) (hNW : a.toNat + 8 ≤ 2 ^ 64)
    (hOut : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) : (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_span s a x v hNW fun hIn => by
    unfold inSpan at hIn
    have : (8 : UInt64).toNat = 8 := rfl
    omega

theorem readU64_congr {s₁ s₂ : SvmState} {p : Ptr} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hEq : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s₁.mem x = s₂.mem x) :
    s₁.readU64 p = s₂.readU64 p := by
  apply u64ToLeBytes_injective
  rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64,
    ← memReadBytes_8_eq_u64ToLeBytes, ← memReadBytes_8_eq_u64ToLeBytes]
  refine memReadBytes_congr 8 fun i hi => ?_
  have hpi := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
  exact hEq (p + UInt64.ofNat i) (by omega) (by omega)

theorem readPubkey_congr {s₁ s₂ : SvmState} {p : Ptr} (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hEq : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → s₁.mem x = s₂.mem x) :
    readPubkey s₁ p = readPubkey s₂ p := by
  apply pubkeyToBytes_injective
  rw [← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes]
  refine memReadBytes_congr 32 fun i hi => ?_
  have hpi := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
  exact hEq (p + UInt64.ofNat i) (by omega) (by omega)

def writeU64Table (buf : Ptr) : Nat → List UInt64 → SvmState → SvmState
  | _, [], s => s
  | off, v :: rest, s => writeU64Table buf (off + 8) rest (s.writeU64 (buf + UInt64.ofNat off) v)

theorem writeU64Table_meta (buf : Ptr) :
    ∀ (off : Nat) (vs : List UInt64) (s : SvmState),
      (writeU64Table buf off vs s).stackSp = s.stackSp ∧ SameMeta s (writeU64Table buf off vs s)
  | _, [], _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | off, _ :: rest, _ => writeU64Table_meta buf (off + 8) rest _

theorem writeU64Table_out (buf : Ptr) :
    ∀ (off : Nat) (vs : List UInt64) (s : SvmState) (x : Ptr),
      buf.toNat + off + 8 * vs.length ≤ 2 ^ 64 →
      (x.toNat < buf.toNat + off ∨ buf.toNat + off + 8 * vs.length ≤ x.toNat) →
      (writeU64Table buf off vs s).mem x = s.mem x
  | _, [], _, _, _, _ => rfl
  | off, v :: rest, s, x, hNW, hOut => by
    simp only [writeU64Table, List.length_cons] at hNW hOut ⊢
    have hOff := u64_add_ofNat_toNat_noWrap (a := buf) (k := off) (by omega)
    rw [writeU64Table_out buf (off + 8) rest _ x (by omega) (by omega),
      writeU64_out s (buf + UInt64.ofNat off) x v (by omega) (by omega)]

theorem writeU64Table_get (buf : Ptr) :
    ∀ (off : Nat) (vs : List UInt64) (s : SvmState) (i : Nat) (hi : i < vs.length),
      buf.toNat + off + 8 * vs.length ≤ 2 ^ 64 →
      (writeU64Table buf off vs s).readU64 (buf + UInt64.ofNat (off + 8 * i)) = vs[i]
  | off, v :: rest, s, 0, _, hNW => by
    simp only [writeU64Table, List.length_cons, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hNW ⊢
    have hOff := u64_add_ofNat_toNat_noWrap (a := buf) (k := off) (by omega)
    rw [readU64_congr (by omega) fun x _ hx2 =>
        writeU64Table_out buf (off + 8) rest _ x (by omega) (Or.inl (by omega)),
      SvmState.readU64_writeU64_same]
  | off, _ :: rest, s, i + 1, hi, hNW => by
    simp only [writeU64Table, List.length_cons, List.getElem_cons_succ] at hNW hi ⊢
    rw [show off + 8 * (i + 1) = off + 8 + 8 * i from by omega]
    exact writeU64Table_get buf (off + 8) rest _ i (Nat.lt_of_succ_lt_succ hi) (by omega)

theorem writeU8_meta (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU8 a v).stackSp = s.stackSp ∧ SameMeta s (s.writeU8 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writeU32_meta (s : SvmState) (a : UInt64) (v : UInt32) :
    (s.writeU32 a v).stackSp = s.stackSp ∧ SameMeta s (s.writeU32 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writeBytes_meta (s : SvmState) (p : UInt64) (bs : List UInt8) :
    (s.writeBytes p bs).stackSp = s.stackSp ∧ SameMeta s (s.writeBytes p bs) := by
  induction bs generalizing s p with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons _ _ ih => exact ih _ _

/-- One more seed entry adds its bytes at the end of the group. -/
theorem decodeSignerSeedGroup_snoc (mem : UInt64 → UInt8) :
    ∀ (n : Nat) (base : UInt64) (bs : List UInt8), decodeSignerSeedGroup mem base n = some bs →
      let entry := base + UInt64.ofNat (16 * n)
      (memReadU64 mem (entry + 8) > MAX_PDA_SEED_LEN ||
        (memReadU64 mem (entry + 8) != 0 && memReadU64 mem entry == 0)) = false →
      decodeSignerSeedGroup mem base (n + 1) =
        some (bs ++ memReadBytes mem (memReadU64 mem entry) (memReadU64 mem (entry + 8)).toNat)
  | 0, base, bs, h, hOk => by
    cases h
    simp only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hOk ⊢
    simp only [decodeSignerSeedGroup, hOk, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append]
  | k + 1, base, bs, h, hOk => by
    have hE : base + UInt64.ofNat (16 * (k + 1)) = base + 16 + UInt64.ofNat (16 * k) := by
      rw [UInt64.add_assoc]
      congr 1
      rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add]
      congr 1
      omega
    rw [hE] at hOk ⊢
    rw [decodeSignerSeedGroup] at h ⊢
    split at h
    · cases h
    · rename_i hHead
      rw [ite_eq_right hHead]
      cases hRest : decodeSignerSeedGroup mem (base + 16) k with
      | none =>
        rw [hRest] at h
        cases h
      | some rest =>
        rw [hRest] at h
        cases h
        rw [decodeSignerSeedGroup_snoc mem k (base + 16) rest hRest hOk]
        simp only [List.append_assoc]

/-- `writeTable` always succeeds. It changes only its own 144-byte buffer, and the stack pointer. -/
theorem PdaSeeds.writeTable_frame {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) (bumpPtr : Ptr → Ptr)
    (bumpVal : UInt8) (s : SvmState)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ t : SvmState, seeds.writeTable p bumpPtr bumpVal s = .ok (s.stackSp - 144) t ∧
      t = { s with mem := t.mem, stackSp := s.stackSp - 144 } ∧
      ∀ a : Ptr, a.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a := by
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have hSpLt : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  obtain ⟨buf, hBufEq⟩ : ∃ b : UInt64, b = s.stackSp - 144 := ⟨_, rfl⟩
  have hBufNat : buf.toNat = s.stackSp.toNat - 144 := by
    rw [hBufEq, UInt64.toNat_sub_of_le s.stackSp 144 (UInt64.le_iff_toNat_le.mpr (by omega)), h144]
  have h112 : (buf + 112).toNat = buf.toNat + 112 := u64_add_ofNat_toNat_noWrap (k := 112) (by omega)
  have h116 : (buf + 116).toNat = buf.toNat + 116 := u64_add_ofNat_toNat_noWrap (k := 116) (by omega)
  let s1 := seeds.seed1.pair p (buf + 112) (buf + 120)
  let s2 := seeds.seed2.pair p (buf + 112) (buf + 128)
  let s3 := seeds.seed3.pair p (buf + 112) (buf + 136)
  let descs : List UInt64 := [buf + 112, 4, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, bumpPtr buf, 1]
  let cvals : List UInt64 := [seeds.seed1.constVal, seeds.seed2.constVal, seeds.seed3.constVal]
  rw [← hBufEq]
  refine ⟨writeU64Table buf 120 cvals (((writeU64Table buf 0 descs { s with stackSp := buf }).writeU32
    (buf + 112) seeds.tag).writeU8 (buf + 116) bumpVal), ?_, rfl, fun a ha => ?_⟩
  · have hAlloc : stackAlloc 144 s = .ok buf { s with stackSp := buf } := by
      rw [hBufEq]
      rfl
    unfold PdaSeeds.writeTable
    simp only [Bind.bind, SolanaM.bind, hAlloc, storeU64, storeU32, storeU8, rawStoreU64, rawStoreU32, rawStoreU8]
    rfl
  · rw [writeU64Table_out buf 120 cvals _ a (by
      simp only [cvals, List.length_cons, List.length_nil]
      omega) (by
      simp only [cvals, List.length_cons, List.length_nil]
      omega)]
    simp only [SvmState.writeU8, beq_false_of_ne (ne_of_toNat_ne (a := a) (b := buf + 116) (by omega)),
      Bool.false_eq_true, ↓reduceIte]
    rw [writeU32_out _ (buf + 112) a seeds.tag (by omega) (by omega), writeU64Table_out buf 0 descs _ a (by
      simp only [descs, List.length_cons, List.length_nil]
      omega) (by
      simp only [descs, List.length_cons, List.length_nil]
      omega)]

/-- Entry `i` of a seed table at `base` is empty or points at or above address `lo`. -/
def SeedEntryAbove (mem : UInt64 → UInt8) (base : UInt64) (lo i : Nat) : Prop :=
  let entry := base + UInt64.ofNat (16 * i)
  memReadU64 mem (entry + 8) = 0 ∨
    (lo ≤ (memReadU64 mem entry).toNat ∧
      (memReadU64 mem entry).toNat + (memReadU64 mem (entry + 8)).toNat ≤ 2 ^ 64)

/-- The state after `PdaSeeds.writeTable`, for any bump entry. The accounts are read at `s₀`, and `s` differs from it
    only below its stack pointer: an earlier check leaves such a state. -/
theorem PdaSeeds.writeTable_exec_from {ι : Type} {l : Nat} (seeds : PdaSeeds ι) (bumpPtr : Ptr → Ptr)
    (bumpVal : UInt8) {x : Query.Inputs ι} {p : Query.Cursor ι} {s₀ s : SvmState}
    (hDec : Query.Decodes l x p s₀) (hKept : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → s.mem a = s₀.mem a)
    (hFits : seeds.fits x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPtrs : seeds.ptrsAbove p s.stackSp) :
    let buf := s.stackSp - 144
    ∃ t : SvmState, seeds.writeTable p bumpPtr bumpVal s = .ok buf t ∧
      SameMeta s t ∧ t.stackSp = buf ∧ (∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a) ∧
      decodeSignerSeedGroup t.mem buf 4 = some (seeds.flatBytes x) ∧
      memReadU64 t.mem (buf + 64) = bumpPtr buf ∧ memReadU64 t.mem (buf + 72) = 1 ∧
      t.mem (buf + 116) = bumpVal ∧
      t.readBytes (seeds.prog.ptr p) 32 = pubkeyToBytes (seeds.prog.get x) ∧
      ∀ i < 4, SeedEntryAbove t.mem buf buf.toNat i := by
  dsimp only
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have hSpLo : (144 : UInt64).toNat ≤ s.stackSp.toNat :=
    h144 ▸ Nat.le_trans (Nat.le_add_left 144 STACK_MEM_LO.toNat) hRoom.1
  have hSpLt : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  obtain ⟨buf, hBufEq⟩ : ∃ b : UInt64, b = s.stackSp - 144 := ⟨_, rfl⟩
  have hBufNat : buf.toNat = s.stackSp.toNat - 144 := by
    rw [hBufEq, UInt64.toNat_sub_of_le s.stackSp 144 (UInt64.le_iff_toNat_le.mpr hSpLo), h144]
  have h112 : (buf + 112).toNat = buf.toNat + 112 := u64_add_ofNat_toNat_noWrap (k := 112) (by omega)
  have h116 : (buf + 116).toNat = buf.toNat + 116 := u64_add_ofNat_toNat_noWrap (k := 116) (by omega)
  have h120 : (buf + 120).toNat = buf.toNat + 120 := u64_add_ofNat_toNat_noWrap (k := 120) (by omega)
  have h128 : (buf + 128).toNat = buf.toNat + 128 := u64_add_ofNat_toNat_noWrap (k := 128) (by omega)
  have h136 : (buf + 136).toNat = buf.toNat + 136 := u64_add_ofNat_toNat_noWrap (k := 136) (by omega)
  have hStackLoPos : 0 < STACK_MEM_LO.toNat := by decide
  have hZero : (0 : UInt64).toNat = 0 := rfl
  have hBufNe0 : buf ≠ 0 := ne_of_toNat_ne (by omega)
  have h112Ne0 : buf + 112 ≠ 0 := ne_of_toNat_ne (by omega)
  have h120Ne0 : buf + 120 ≠ 0 := ne_of_toNat_ne (by omega)
  have h128Ne0 : buf + 128 ≠ 0 := ne_of_toNat_ne (by omega)
  have h136Ne0 : buf + 136 ≠ 0 := ne_of_toNat_ne (by omega)
  let s1Pair := seeds.seed1.pair p (buf + 112) (buf + 120)
  let s2Pair := seeds.seed2.pair p (buf + 112) (buf + 128)
  let s3Pair := seeds.seed3.pair p (buf + 112) (buf + 136)
  let bPtr := bumpPtr buf
  let descs : List UInt64 :=
    [buf + 112, 4, s1Pair.1, s1Pair.2, s2Pair.1, s2Pair.2, s3Pair.1, s3Pair.2, bPtr, 1]
  let cvals : List UInt64 := [seeds.seed1.constVal, seeds.seed2.constVal, seeds.seed3.constVal]
  obtain ⟨sA, hsA⟩ : ∃ t : SvmState, t = { s with stackSp := buf } := ⟨_, rfl⟩
  obtain ⟨sTab, hsTab⟩ : ∃ t : SvmState, t = writeU64Table buf 0 descs sA := ⟨_, rfl⟩
  obtain ⟨sTag, hsTag⟩ : ∃ t : SvmState, t = sTab.writeU32 (buf + 112) seeds.tag := ⟨_, rfl⟩
  obtain ⟨sBmp, hsBmp⟩ : ∃ t : SvmState, t = sTag.writeU8 (buf + 116) bumpVal := ⟨_, rfl⟩
  obtain ⟨sPre, hsPre⟩ : ∃ t : SvmState, t = writeU64Table buf 120 cvals sBmp := ⟨_, rfl⟩
  have hPreMeta : sPre.stackSp = buf ∧ SameMeta s sPre := by
    have hmA : sA.stackSp = buf ∧ SameMeta s sA := by
      rw [hsA]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hmTab := hsTab ▸ writeU64Table_meta buf 0 descs sA
    have hmTag := hsTag ▸ writeU32_meta sTab (buf + 112) seeds.tag
    have hmBmp := hsBmp ▸ writeU8_meta sTag (buf + 116) bumpVal
    have hmPre := hsPre ▸ writeU64Table_meta buf 120 cvals sBmp
    exact ⟨hmPre.1.trans (hmBmp.1.trans (hmTag.1.trans (hmTab.1.trans hmA.1))),
      hmA.2.trans (hmTab.2.trans (hmTag.2.trans (hmBmp.2.trans hmPre.2)))⟩
  have hNWTab : buf.toNat + 0 + 8 * descs.length ≤ 2 ^ 64 := by
    simp only [descs, List.length_cons, List.length_nil]
    omega
  have hNWCval : buf.toNat + 120 + 8 * cvals.length ≤ 2 ^ 64 := by
    simp only [cvals, List.length_cons, List.length_nil]
    omega
  have hNW112 : (buf + 112).toNat + 4 ≤ 2 ^ 64 := by omega
  have hPreAbove : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → sPre.mem a = s.mem a := fun a ha => by
    have hOutC : a.toNat < buf.toNat + 120 ∨ buf.toNat + 120 + 8 * cvals.length ≤ a.toNat := by
      simp only [cvals, List.length_cons, List.length_nil]
      exact Or.inr (by omega)
    have hOutT : a.toNat < buf.toNat + 0 ∨ buf.toNat + 0 + 8 * descs.length ≤ a.toNat := by
      simp only [descs, List.length_cons, List.length_nil]
      exact Or.inr (by omega)
    have hm0 : sPre.mem a = sBmp.mem a := hsPre ▸ writeU64Table_out buf 120 cvals sBmp a hNWCval hOutC
    have hm1 : sBmp.mem a = sTag.mem a := by
      simp [hsBmp, SvmState.writeU8, ne_of_toNat_ne (a := a) (b := buf + 116) (by omega)]
    have hm2 : sTag.mem a = sTab.mem a :=
      hsTag ▸ writeU32_out sTab (buf + 112) a seeds.tag hNW112 (Or.inr (by omega))
    have hm3 : sTab.mem a = s.mem a := by
      rw [hsTab, writeU64Table_out buf 0 descs sA a hNWTab hOutT, hsA]
    exact hm0.trans (hm1.trans (hm2.trans hm3))
  have hPreRead : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → sPre.mem a = s₀.mem a := fun a ha =>
    (hPreAbove a ha).trans (hKept a ha)
  have hPreDesc : ∀ (i : Nat) (hi : i < 10),
      memReadU64 sPre.mem (buf + UInt64.ofNat (8 * i)) = descs[i] := fun i hi => by
    rw [memReadU64_eq_readU64]
    have hbk := u64_add_ofNat_toNat_noWrap (a := buf) (k := 8 * i) (by omega)
    have hEq : sPre.readU64 (buf + UInt64.ofNat (8 * i)) = sTab.readU64 (buf + UInt64.ofNat (8 * i)) :=
      readU64_congr (by omega) fun a ha1 ha2 => by
        have hm0 : sPre.mem a = sBmp.mem a :=
          hsPre ▸ writeU64Table_out buf 120 cvals sBmp a hNWCval (Or.inl (by omega))
        have hm1 : sBmp.mem a = sTag.mem a := by
          simp [hsBmp, SvmState.writeU8, ne_of_toNat_ne (a := a) (b := buf + 116) (by omega)]
        exact hm0.trans (hm1.trans (hsTag ▸ writeU32_out sTab (buf + 112) a seeds.tag hNW112 (Or.inl (by omega))))
    rw [hEq, hsTab]
    simpa [Nat.zero_add] using writeU64Table_get buf 0 descs sA i hi hNWTab
  have hPreCval : ∀ (i : Nat) (hi : i < 3),
      sPre.readU64 (buf + UInt64.ofNat (120 + 8 * i)) = cvals[i] := fun i hi => by
    rw [hsPre]
    exact writeU64Table_get buf 120 cvals sBmp i hi hNWCval
  have hTagBytes : memReadBytes sPre.mem (buf + 112) 4 = u32ToLeBytes seeds.tag := by
    rw [← memReadBytes_4_writeU32_same sTab (buf + 112) seeds.tag hNW112]
    refine memReadBytes_congr 4 fun i hi => ?_
    have hbi := u64_add_ofNat_toNat_noWrap (a := buf + 112) (k := i) (by omega)
    have hm0 : sPre.mem (buf + 112 + UInt64.ofNat i) = sBmp.mem (buf + 112 + UInt64.ofNat i) :=
      hsPre ▸ writeU64Table_out buf 120 cvals sBmp _ hNWCval (Or.inl (by omega))
    rw [hm0]
    simp [hsBmp, SvmState.writeU8, ne_of_toNat_ne (a := buf + 112 + UInt64.ofNat i) (b := buf + 116) (by omega), hsTag]
  have hBumpConst : sPre.mem (buf + 116) = bumpVal := by
    have hm0 : sPre.mem (buf + 116) = sBmp.mem (buf + 116) :=
      hsPre ▸ writeU64Table_out buf 120 cvals sBmp (buf + 116) hNWCval (Or.inl (by omega))
    rw [hm0]
    simp [hsBmp, SvmState.writeU8]
  have hItemSeed : ∀ (item : PdaSeedItem ι) (cSlot : Ptr),
      item.fits x → item.ptrAbove p s.stackSp →
      cSlot ≠ 0 → sPre.readU64 cSlot = item.constVal →
      let pair := item.pair p (buf + 112) cSlot
      (pair.2 > MAX_PDA_SEED_LEN || (pair.2 != 0 && pair.1 == 0)) = false ∧
      memReadBytes sPre.mem pair.1 pair.2.toNat = item.bytes x := fun item cSlot hF hP hCNe0 hCVal => by
    cases item with
    | none => exact ⟨by simp [PdaSeedItem.pair, MAX_PDA_SEED_LEN], rfl⟩
    | key k =>
      have hkLo := hP.1
      have hkNe0 : k.ptr p ≠ 0 := ne_of_toNat_ne (by omega)
      refine ⟨by simp [PdaSeedItem.pair, MAX_PDA_SEED_LEN, hkNe0], ?_⟩
      change memReadBytes sPre.mem (k.ptr p) 32 = pubkeyToBytes (k.get x)
      rw [memReadBytes_32_eq_pubkeyToBytes,
        readPubkey_congr hP.2 fun a ha1 _ => hPreRead a (Nat.le_trans hP.1 ha1), hDec.key k hF]
    | u64Ix off =>
      have hLo := hP.1
      have hNe0 : p.ix.ptr + off ≠ 0 := ne_of_toNat_ne (by omega)
      have hFitIx : off.toNat + 8 ≤ x.ix.size := by
        have hMod : (UInt64.ofNat x.ix.size).toNat ≤ x.ix.size := by
          rw [UInt64.toNat_ofNat']
          exact Nat.mod_le _ _
        exact Nat.le_trans hF hMod
      have hLoad := hDec.argAt off hFitIx
      simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hLoad
      refine ⟨by simp [PdaSeedItem.pair, MAX_PDA_SEED_LEN, hNe0], ?_⟩
      change memReadBytes sPre.mem (p.ix.ptr + off) 8 = u64ToLeBytes (byteArrayReadU64 x.ix off.toNat)
      rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64,
        readU64_congr hP.2 fun a ha1 _ => hPreRead a (Nat.le_trans hP.1 ha1), hLoad.1]
    | u64Field i off =>
      have hLo := hP.1
      have hNe0 : AccountView.dataPtr (p.slot i) + off ≠ 0 := ne_of_toNat_ne (by omega)
      have hLoad := hDec.word i off hF
      simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hLoad
      refine ⟨by simp [PdaSeedItem.pair, MAX_PDA_SEED_LEN, hNe0], ?_⟩
      change memReadBytes sPre.mem (AccountView.dataPtr (p.slot i) + off) 8 =
        u64ToLeBytes (byteArrayReadU64 (x.acct i).data off.toNat)
      rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64,
        readU64_congr hP.2 fun a ha1 _ => hPreRead a (Nat.le_trans hP.1 ha1), hLoad.1]
    | u64Const v =>
      refine ⟨by simp [PdaSeedItem.pair, MAX_PDA_SEED_LEN, hCNe0], ?_⟩
      change memReadBytes sPre.mem cSlot 8 = u64ToLeBytes v
      rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64, hCVal]
      rfl
  obtain ⟨hS1Ok, hS1Bytes⟩ := hItemSeed seeds.seed1 (buf + 120) hFits.2.1 hPtrs.2.1 h120Ne0
    (hPreCval 0 (by decide))
  obtain ⟨hS2Ok, hS2Bytes⟩ := hItemSeed seeds.seed2 (buf + 128) hFits.2.2.1 hPtrs.2.2.1 h128Ne0
    (hPreCval 1 (by decide))
  obtain ⟨hS3Ok, hS3Bytes⟩ := hItemSeed seeds.seed3 (buf + 136) hFits.2.2.2 hPtrs.2.2.2 h136Ne0
    (hPreCval 2 (by decide))
  have hDecodeSeeds : decodeSignerSeedGroup sPre.mem buf 4 = some (seeds.flatBytes x) := by
    have hD0 : memReadU64 sPre.mem buf = buf + 112 := by
      have h0 := hPreDesc 0 (by decide)
      rwa [show (8 * 0 : Nat) = 0 from rfl, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
    simp only [decodeSignerSeedGroup, u64_add_assoc,
      show (16 : UInt64) + 8 = 24 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
      show (32 : UInt64) + 8 = 40 from rfl, show (32 : UInt64) + 16 = 48 from rfl,
      show (48 : UInt64) + 8 = 56 from rfl,
      hD0,
      show memReadU64 sPre.mem (buf + 8) = 4 from hPreDesc 1 (by decide),
      show memReadU64 sPre.mem (buf + 16) = s1Pair.1 from hPreDesc 2 (by decide),
      show memReadU64 sPre.mem (buf + 24) = s1Pair.2 from hPreDesc 3 (by decide),
      show memReadU64 sPre.mem (buf + 32) = s2Pair.1 from hPreDesc 4 (by decide),
      show memReadU64 sPre.mem (buf + 40) = s2Pair.2 from hPreDesc 5 (by decide),
      show memReadU64 sPre.mem (buf + 48) = s3Pair.1 from hPreDesc 6 (by decide),
      show memReadU64 sPre.mem (buf + 56) = s3Pair.2 from hPreDesc 7 (by decide),
      s1Pair, s2Pair, s3Pair, hS1Ok, hS2Ok, hS3Ok,
      hTagBytes, hS1Bytes, hS2Bytes, hS3Bytes,
      show ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && buf + 112 == 0)) = false from by
        simp [MAX_PDA_SEED_LEN, h112Ne0],
      Bool.false_eq_true, ↓reduceIte,
      show (4 : UInt64).toNat = 4 from rfl,
      List.append_nil, List.append_assoc, PdaSeeds.flatBytes]
  have hProgBytes : sPre.readBytes (seeds.prog.ptr p) 32 = pubkeyToBytes (seeds.prog.get x) := by
    rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_32_eq_pubkeyToBytes,
      readPubkey_congr hPtrs.1.2 fun a ha1 _ => hPreRead a (Nat.le_trans hPtrs.1.1 ha1),
      hDec.key seeds.prog hFits.1]
  have hItemAbove : ∀ (item : PdaSeedItem ι) (cSlot : Ptr), item.ptrAbove p s.stackSp →
      buf.toNat ≤ cSlot.toNat → cSlot.toNat + 8 ≤ 2 ^ 64 →
      (item.pair p (buf + 112) cSlot).2 = 0 ∨ (buf.toNat ≤ (item.pair p (buf + 112) cSlot).1.toNat ∧
        (item.pair p (buf + 112) cSlot).1.toNat + (item.pair p (buf + 112) cSlot).2.toNat ≤ 2 ^ 64) :=
    fun item cSlot hP hLo hNW => by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    cases item with
    | none => exact Or.inl rfl
    | key k => exact Or.inr ⟨Nat.le_trans (by omega) hP.1, hP.2⟩
    | u64Ix off => exact Or.inr ⟨Nat.le_trans (by omega) hP.1, hP.2⟩
    | u64Field i off => exact Or.inr ⟨Nat.le_trans (by omega) hP.1, hP.2⟩
    | u64Const v => exact Or.inr ⟨hLo, hNW⟩
  have hEntries : ∀ i < 4, SeedEntryAbove sPre.mem buf buf.toNat i := fun i hi => by
    have hE : buf + UInt64.ofNat (16 * i) + 8 = buf + UInt64.ofNat (8 * (2 * i + 1)) := by
      rw [UInt64.add_assoc]
      congr 1
      rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add]
      congr 1
      omega
    unfold SeedEntryAbove
    dsimp only
    rw [hE, hPreDesc (2 * i + 1) (by omega), show 16 * i = 8 * (2 * i) from by omega, hPreDesc (2 * i) (by omega)]
    match i, hi with
    | 0, _ => exact Or.inr ⟨by
        change buf.toNat ≤ (buf + 112).toNat
        omega, by
        change (buf + 112).toNat + 4 ≤ 2 ^ 64
        omega⟩
    | 1, _ => exact hItemAbove seeds.seed1 (buf + 120) hPtrs.2.1 (by omega) (by omega)
    | 2, _ => exact hItemAbove seeds.seed2 (buf + 128) hPtrs.2.2.1 (by omega) (by omega)
    | 3, _ => exact hItemAbove seeds.seed3 (buf + 136) hPtrs.2.2.2 (by omega) (by omega)
  have hAlloc : stackAlloc 144 s = .ok buf sA := by
    rw [hsA, hBufEq]
    rfl
  rw [← hBufEq]
  refine ⟨sPre, ?_, hPreMeta.2, hPreMeta.1, hPreAbove, hDecodeSeeds, hPreDesc 8 (by decide),
    hPreDesc 9 (by decide), hBumpConst, hProgBytes, hEntries⟩
  unfold PdaSeeds.writeTable
  simp only [Bind.bind, SolanaM.bind, hAlloc, storeU64, storeU32, storeU8, rawStoreU64, rawStoreU32, rawStoreU8]
  rw [hsPre, hsBmp, hsTag, hsTab]
  rfl

/-- `writeTable_exec_from` in the state where the accounts are read. -/
theorem PdaSeeds.writeTable_exec {ι : Type} {l : Nat} (seeds : PdaSeeds ι) (bumpPtr : Ptr → Ptr) (bumpVal : UInt8)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hFits : seeds.fits x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPtrs : seeds.ptrsAbove p s.stackSp) :
    let buf := s.stackSp - 144
    ∃ t : SvmState, seeds.writeTable p bumpPtr bumpVal s = .ok buf t ∧
      SameMeta s t ∧ t.stackSp = buf ∧ (∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a) ∧
      decodeSignerSeedGroup t.mem buf 4 = some (seeds.flatBytes x) ∧
      memReadU64 t.mem (buf + 64) = bumpPtr buf ∧ memReadU64 t.mem (buf + 72) = 1 ∧
      t.mem (buf + 116) = bumpVal ∧
      t.readBytes (seeds.prog.ptr p) 32 = pubkeyToBytes (seeds.prog.get x) ∧
      ∀ i < 4, SeedEntryAbove t.mem buf buf.toNat i :=
  seeds.writeTable_exec_from bumpPtr bumpVal hDec (fun _ _ => rfl) hFits hRoom hPtrs

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
