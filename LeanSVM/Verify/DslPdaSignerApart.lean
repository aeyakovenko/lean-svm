import LeanSVM.Verify.DslPdaSigner

/-!
# LeanSVM.Verify.DslPdaSignerApart

`PdaSigner.signs_apart`: signer seeds sign for the same address in two memories that hold the same seeds, even if other
bytes of the accounts differ. An instruction that makes several calls needs it: a call changes accounts, and the seeds
that were written before it are used again in the next one.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaQuery

/-- Two memories hold the same bytes where the seed is read. A constant seed is on the stack, with the table. -/
def PdaSeedItem.SameIn {ι : Type} (p : Query.Cursor ι) (m₁ m₂ : Ptr → UInt8) : PdaSeedItem ι → Prop
  | .none => True
  | .key k => ∀ a, inSpan (k.ptr p) 32 a → m₁ a = m₂ a
  | .u64Ix off => ∀ a, inSpan (p.ix.ptr + off) 8 a → m₁ a = m₂ a
  | .u64Field i off => ∀ a, inSpan (AccountView.dataPtr (p.slot i) + off) 8 a → m₁ a = m₂ a
  | .u64Const _ => True

private theorem bytes_same {m₁ m₂ : Ptr → UInt8} {p : Ptr} (n : Nat) (fits : p.toNat + n ≤ 2 ^ 64)
    (same : ∀ a : Ptr, p.toNat ≤ a.toNat → a.toNat < p.toNat + n → m₁ a = m₂ a) :
    memReadBytes m₁ p n = memReadBytes m₂ p n :=
  memReadBytes_congr n fun i hi => by
    have := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
    exact same _ (by omega) (by omega)

private theorem word_same {m₁ m₂ : Ptr → UInt8} {p : Ptr} (fits : p.toNat + 8 ≤ 2 ^ 64)
    (same : ∀ a : Ptr, p.toNat ≤ a.toNat → a.toNat < p.toNat + 8 → m₁ a = m₂ a) :
    memReadU64 m₁ p = memReadU64 m₂ p := by
  apply u64ToLeBytes_injective
  rw [← memReadBytes_8_eq_u64ToLeBytes, ← memReadBytes_8_eq_u64ToLeBytes]
  exact bytes_same 8 fits same

/-- A seed table reads the same in two memories with the same entries and the same bytes behind them. -/
private theorem decode_same {m₁ m₂ : Ptr → UInt8} : ∀ (n : Nat) (base : Ptr),
    (∀ i < n, let entry := base + UInt64.ofNat (16 * i)
      memReadU64 m₁ entry = memReadU64 m₂ entry ∧ memReadU64 m₁ (entry + 8) = memReadU64 m₂ (entry + 8) ∧
      memReadBytes m₁ (memReadU64 m₁ entry) (memReadU64 m₁ (entry + 8)).toNat =
        memReadBytes m₂ (memReadU64 m₁ entry) (memReadU64 m₁ (entry + 8)).toNat) →
    decodeSignerSeedGroup m₁ base n = decodeSignerSeedGroup m₂ base n
  | 0, _, _ => rfl
  | n + 1, base, same => by
    have rest := decode_same n (base + 16) fun i hi => by
      have h := same (i + 1) (by omega)
      have at_ : base + UInt64.ofNat (16 * (i + 1)) = base + 16 + UInt64.ofNat (16 * i) := by
        rw [UInt64.add_assoc]
        congr 1
        rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add]
        congr 1
        omega
      rwa [at_] at h
    have h := same 0 (by omega)
    simp only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
    simp only [decodeSignerSeedGroup]
    rw [h.2.2, rest, h.1, h.2.1]

/-- The entries of the table that `writeTable` writes. -/
private theorem table_entries {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) (bumpPtr : Ptr → Ptr) (bump : UInt8)
    {s t : SvmState} {buf : Ptr}
    (room : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : seeds.writeTable p bumpPtr bump s = .ok buf t) :
    buf = s.stackSp - 144 ∧ ∀ i (hi : i < 10), t.readU64 (buf + UInt64.ofNat (8 * i)) =
      [buf + 112, 4, (seeds.seed1.pair p (buf + 112) (buf + 120)).1, (seeds.seed1.pair p (buf + 112) (buf + 120)).2,
        (seeds.seed2.pair p (buf + 112) (buf + 128)).1, (seeds.seed2.pair p (buf + 112) (buf + 128)).2,
        (seeds.seed3.pair p (buf + 112) (buf + 136)).1, (seeds.seed3.pair p (buf + 112) (buf + 136)).2,
        bumpPtr buf, 1][i] := by
  have e144 : (144 : UInt64).toNat = 144 := rfl
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨b, at_⟩ : ∃ b : UInt64, b = s.stackSp - 144 := ⟨_, rfl⟩
  have size : b.toNat = s.stackSp.toNat - 144 := by
    rw [at_, UInt64.toNat_sub_of_le s.stackSp 144 (UInt64.le_iff_toNat_le.mpr (by omega)), e144]
  have h112 : (b + 112).toNat = b.toNat + 112 := u64_add_ofNat_toNat_noWrap (k := 112) (by omega)
  have h116 : (b + 116).toNat = b.toNat + 116 := u64_add_ofNat_toNat_noWrap (k := 116) (by omega)
  let descs : List UInt64 := [b + 112, 4, (seeds.seed1.pair p (b + 112) (b + 120)).1,
    (seeds.seed1.pair p (b + 112) (b + 120)).2, (seeds.seed2.pair p (b + 112) (b + 128)).1,
    (seeds.seed2.pair p (b + 112) (b + 128)).2, (seeds.seed3.pair p (b + 112) (b + 136)).1,
    (seeds.seed3.pair p (b + 112) (b + 136)).2, bumpPtr b, 1]
  let cvals : List UInt64 := [seeds.seed1.constVal, seeds.seed2.constVal, seeds.seed3.constVal]
  have made : seeds.writeTable p bumpPtr bump s = .ok b (writeU64Table b 120 cvals (((writeU64Table b 0 descs
      { s with stackSp := b }).writeU32 (b + 112) seeds.tag).writeU8 (b + 116) bump)) := by
    have alloc : stackAlloc 144 s = .ok b { s with stackSp := b } := by
      rw [at_]
      rfl
    unfold PdaSeeds.writeTable
    simp only [Bind.bind, SolanaM.bind, alloc, storeU64, storeU32, storeU8, rawStoreU64, rawStoreU32, rawStoreU8]
    rfl
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (made.symm.trans run)
  refine ⟨at_, fun i hi => ?_⟩
  have here := u64_add_ofNat_toNat_noWrap (a := b) (k := 8 * i) (by omega)
  refine (readU64_congr (by omega) fun a low high => ?_).trans ((congrArg _ (by rw [Nat.zero_add])).trans
    (writeU64Table_get b 0 descs { s with stackSp := b } i hi (by
      change _ + 0 + 80 ≤ _
      omega)))
  rw [writeU64Table_out b 120 cvals _ a (by
    change _ + 120 + 24 ≤ _
    omega) (.inl (by omega))]
  simp only [SvmState.writeU8, beq_false_of_ne (ne_of_toNat_ne (a := a) (b := b + 116) (by omega)),
    Bool.false_eq_true, ↓reduceIte]
  exact writeU32_out _ (b + 112) a seeds.tag (by omega) (.inl (by omega))

/-- The bytes of one seed, in two memories that hold the same seeds. `slot` is where the table keeps a constant. -/
private theorem item_same {ι : Type} {p : Query.Cursor ι} {m₁ m₂ : Ptr → UInt8} {sp empty slot : Ptr}
    (item : PdaSeedItem ι) (same : item.SameIn p m₁ m₂) (above : item.ptrAbove p sp) (fits : slot.toNat + 8 ≤ 2 ^ 64)
    (stack : ∀ a : Ptr, slot.toNat ≤ a.toNat → a.toNat < slot.toNat + 8 → m₁ a = m₂ a) :
    memReadBytes m₁ (item.pair p empty slot).1 (item.pair p empty slot).2.toNat =
      memReadBytes m₂ (item.pair p empty slot).1 (item.pair p empty slot).2.toNat := by
  cases item with
  | none => rfl
  | key k => exact bytes_same 32 above.2 fun a low high => same a ⟨low, high⟩
  | u64Ix off => exact bytes_same 8 above.2 fun a low high => same a ⟨low, high⟩
  | u64Field i off => exact bytes_same 8 above.2 fun a low high => same a ⟨low, high⟩
  | u64Const v => exact bytes_same 8 fits stack

namespace PdaSigner
variable {ι : Type}

/-- What `write` left: the group, and the table above it. -/
private theorem written (signer : PdaSigner ι) {p : Query.Cursor ι} {s t : SvmState} {group : Ptr}
    (room : STACK_MEM_LO.toNat + 160 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : signer.write p s = .ok group t) :
    ∃ (buf : Ptr) (u : SvmState), signer.toPdaSeeds.writeTable p (fun buf => buf + 116) signer.bump s = .ok buf u ∧
      t.stackSp = group ∧ group.toNat = s.stackSp.toNat - 160 ∧ buf.toNat = s.stackSp.toNat - 144 ∧
      t.readU64 group = buf ∧ t.readU64 (group + 8) = 5 ∧ ∀ a : Ptr, buf.toNat ≤ a.toNat → t.mem a = u.mem a := by
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e144 : (144 : UInt64).toNat = 144 := rfl
  obtain ⟨u, table, shape, -⟩ := signer.toPdaSeeds.writeTable_frame p (fun buf => buf + 116) signer.bump s
    ⟨by omega, room.2⟩
  obtain ⟨buf, at_⟩ : ∃ b : UInt64, b = s.stackSp - 144 := ⟨_, rfl⟩
  have size : buf.toNat = s.stackSp.toNat - 144 := by
    rw [at_, UInt64.toNat_sub_of_le s.stackSp 144 (UInt64.le_iff_toNat_le.mpr (by omega)), e144]
  rw [← at_] at table
  have sp : u.stackSp = buf := by
    rw [shape, at_]
  have alloc : stackAlloc 16 u = .ok (buf - 16) { u with stackSp := buf - 16 } := by
    rw [← sp]
    rfl
  have made : signer.write p s = .ok (buf - 16) ((({ u with stackSp := buf - 16 } : SvmState).writeU64 (buf - 16)
      buf).writeU64 (buf - 16 + 8) 5) := by
    unfold write
    simp only [Bind.bind, SolanaM.bind, table, alloc, storeU64, rawStoreU64, u64_add_0]
    rfl
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (made.symm.trans run)
  have low : (buf - 16).toNat = buf.toNat - 16 := by
    rw [UInt64.toNat_sub_of_le buf 16 (UInt64.le_iff_toNat_le.mpr (by omega)), e16]
  have next : (buf - 16 + 8).toNat = (buf - 16).toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  refine ⟨buf, u, table, rfl, by omega, size, ?_, SvmState.readU64_writeU64_same .., fun a ha => ?_⟩
  · exact (readU64_congr (by omega) fun a _ high => writeU64_out _ _ a _ (by omega) (.inl (by omega))).trans
      (SvmState.readU64_writeU64_same ..)
  · exact (writeU64_out _ _ a _ (by omega) (.inr (by omega))).trans
      (writeU64_out _ _ a _ (by omega) (.inr (by omega)))

/-- **Seeds sign alike in two memories that hold the same seeds.** Both hold what `write` left on the stack (`stack₁`,
`stack₂`), and each seed and the address `key` read alike in both. Nothing else of the accounts matters. -/
theorem signs_apart (signer : PdaSigner ι) {p : Query.Cursor ι} {s t : SvmState} {group key : Ptr}
    {caller : List UInt8}
    (room : STACK_MEM_LO.toNat + 160 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ptrs : signer.toPdaSeeds.ptrsAbove p s.stackSp) (run : signer.write p s = .ok group t) {m₁ m₂ : Ptr → UInt8}
    (stack₁ : ∀ a : Ptr, t.stackSp.toNat ≤ a.toNat → a.toNat < s.stackSp.toNat → m₁ a = t.mem a)
    (stack₂ : ∀ a : Ptr, t.stackSp.toNat ≤ a.toNat → a.toNat < s.stackSp.toNat → m₂ a = t.mem a)
    (one : signer.seed1.SameIn p m₁ m₂) (two : signer.seed2.SameIn p m₁ m₂) (three : signer.seed3.SameIn p m₁ m₂)
    (address : memReadBytes m₁ key 32 = memReadBytes m₂ key 32) :
    cpiSignedBySeeds m₁ caller key group 1 = cpiSignedBySeeds m₂ caller key group 1 := by
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨buf, u, table, sp, low, size, first, count, kept⟩ := signer.written room run
  obtain ⟨-, entries⟩ := table_entries signer.toPdaSeeds p _ signer.bump ⟨by omega, room.2⟩ table
  rw [sp] at stack₁ stack₂
  have both (a : Ptr) (h1 : group.toNat ≤ a.toNat) (h2 : a.toNat < s.stackSp.toNat) : m₁ a = m₂ a :=
    (stack₁ a h1 h2).trans (stack₂ a h1 h2).symm
  have next : (group + 8).toNat = group.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have word₁ (a : Ptr) (h1 : group.toNat ≤ a.toNat) (h2 : a.toNat + 8 ≤ s.stackSp.toNat) :
      memReadU64 m₁ a = t.readU64 a := by
    rw [← memReadU64_eq_readU64]
    exact word_same (by omega) fun x hx hy => stack₁ x (by omega) (by omega)
  have table₁ : memReadU64 m₁ group = buf := (word₁ _ (Nat.le_refl _) (by omega)).trans first
  have five₁ : memReadU64 m₁ (group + 8) = 5 := (word₁ _ (by omega) (by omega)).trans count
  have table₂ : memReadU64 m₂ group = buf :=
    (word_same (by omega) fun x hx hy => both x (by omega) (by omega)).symm.trans table₁
  have five₂ : memReadU64 m₂ (group + 8) = 5 :=
    (word_same (by omega) fun x hx hy => both x (by omega) (by omega)).symm.trans five₁
  have h112 : (buf + 112).toNat = buf.toNat + 112 := u64_add_ofNat_toNat_noWrap (k := 112) (by omega)
  have h116 : (buf + 116).toNat = buf.toNat + 116 := u64_add_ofNat_toNat_noWrap (k := 116) (by omega)
  have h120 : (buf + 120).toNat = buf.toNat + 120 := u64_add_ofNat_toNat_noWrap (k := 120) (by omega)
  have h128 : (buf + 128).toNat = buf.toNat + 128 := u64_add_ofNat_toNat_noWrap (k := 128) (by omega)
  have h136 : (buf + 136).toNat = buf.toNat + 136 := u64_add_ofNat_toNat_noWrap (k := 136) (by omega)
  have entry (i : Nat) (hi : i < 10) : memReadU64 m₁ (buf + UInt64.ofNat (8 * i)) =
      u.readU64 (buf + UInt64.ofNat (8 * i)) := by
    have here := u64_add_ofNat_toNat_noWrap (a := buf) (k := 8 * i) (by omega)
    exact (word₁ _ (by omega) (by omega)).trans (readU64_congr (by omega) fun a ha _ => kept a (by omega))
  have seeds : decodeSignerSeedGroup m₁ buf 5 = decodeSignerSeedGroup m₂ buf 5 := by
    refine decode_same 5 buf fun i hi => ?_
    have at_ : buf + UInt64.ofNat (16 * i) = buf + UInt64.ofNat (8 * (2 * i)) := by
      congr 2
      omega
    have at8 : buf + UInt64.ofNat (16 * i) + 8 = buf + UInt64.ofNat (8 * (2 * i + 1)) := by
      rw [UInt64.add_assoc]
      congr 1
      rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add]
      congr 1
      omega
    have n1 := u64_add_ofNat_toNat_noWrap (a := buf) (k := 8 * (2 * i)) (by omega)
    have n2 := u64_add_ofNat_toNat_noWrap (a := buf) (k := 8 * (2 * i + 1)) (by omega)
    dsimp only
    rw [at8, at_]
    refine ⟨word_same (by omega) fun x hx hy => both x (by omega) (by omega),
      word_same (by omega) fun x hx hy => both x (by omega) (by omega), ?_⟩
    rw [entry (2 * i) (by omega), entry (2 * i + 1) (by omega), entries (2 * i) (by omega),
      entries (2 * i + 1) (by omega)]
    match i, hi with
    | 0, _ => exact bytes_same (p := buf + 112) 4 (by omega) fun a ha hb => both a (by omega) (by omega)
    | 1, _ => exact item_same _ one ptrs.2.1 (by omega) fun a ha hb => both a (by omega) (by omega)
    | 2, _ => exact item_same _ two ptrs.2.2.1 (by omega) fun a ha hb => both a (by omega) (by omega)
    | 3, _ => exact item_same _ three ptrs.2.2.2 (by omega) fun a ha hb => both a (by omega) (by omega)
    | 4, _ => exact bytes_same (p := buf + 116) 1 (by omega) fun a ha hb => both a (by omega) (by omega)
  unfold cpiSignedBySeeds
  simp only [show (1 : UInt64).toNat = 1 from rfl, cpiSignedBySeedsLoop, table₁, table₂, five₁, five₂,
    show (5 : UInt64).toNat = 5 from rfl, seeds, address]

end PdaSigner
end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
