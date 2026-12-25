/-
  LeanSVM.Verify.SplTokenSpecs
  High-level, ready-to-use compiled SPL Token v1 & System Program CPI + `commitTx` specs
  built on `LeanSVM.CPI`, `LeanSVM.Verify.Cpi`, `LeanSVM.Verify.InputCpiSpecs`,
  `LeanSVM.Verify.CommitLift`, and `LeanSVM.Verify.ChainExt`:
    1. SPL Vault Balance Conservation Helpers (`splAmount_add_preserves_le`, `splAmount_sub_preserves_le`).
    2. Compiled `CPI.tokenTransferChecked` & `CPI.tokenTransferCheckedSigned` State-Level Specs
       (`SplTransferFootprint`, `tokenTransferChecked_ok`, `tokenTransferCheckedSigned_ok`,
       `tokenTransferCheckedSigned_pda_seed_unique`).
    3. Direct `commitTx` Chain-Level Lifts for `TransferChecked` & PDA-Signed Vault Safety
       (`SplTransferSlots`, `commitTx_tokenTransferChecked_ok`, `commitTx_tokenTransferCheckedSigned_ok`,
       `commitTx_tokenTransferCheckedSigned_pda_unique`).
    4. Compiled Vault Creation (`CPI.systemAllocateSigned` + `CPI.systemAssignSigned` +
       `CPI.tokenInitializeAccount3`) State-Level & Chain-Level `commitTx` Specs
       (`systemAllocateSigned_ok`, `systemAssignSigned_ok`, `tokenInitializeAccount3_ok`,
       `commitTx_createVaultTokenAccount_ok`).
    5. GENERAL (native `wSOL` + non-native, delegated + non-delegated, no `hDel0`/`hNonNat`/`hSrcInit`/
       `hDstInit`) `TransferChecked` specs: `defaultCpiHandler_splTransferChecked_full`,
       `tokenTransferChecked_general_ok`, `tokenTransferCheckedSigned_general_ok(_spec)`,
       `SplTransferSlotsGen`, `commitTx_tokenTransferChecked_general_ok`,
       `commitTx_tokenTransferCheckedSigned_general_ok`.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  0 `sorry`, 0 warnings, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps.
-/
import LeanSVM.CPI
import LeanSVM.Verify.InputCpiSpecs

namespace LeanSVM.Verify.SplTokenSpecs

open LeanSVM LeanSVM.Verify

/-! ### 1. SPL Vault Balance Conservation Helpers -/

/-- Adding the same non-overflowing `amt` preserves `V ≤ T` (both `Nat` and `UInt64`). -/
theorem splAmount_add_preserves_le {V T V' T' amt : UInt64}
    (hLe : V.toNat ≤ T.toNat) (hNoOv : T.toNat + amt.toNat < 2 ^ 64)
    (hV' : V' = V + amt) (hT' : T' = T + amt) :
    V'.toNat ≤ T'.toNat ∧ V' ≤ T' := by
  subst hV' hT'
  have h : (V + amt).toNat ≤ (T + amt).toNat := by
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap hNoOv]; omega
  exact ⟨h, UInt64.le_iff_toNat_le.mpr h⟩

/-- Subtracting the same `amt ≤ V` preserves `V ≤ T` (both `Nat` and `UInt64`). -/
theorem splAmount_sub_preserves_le {V T V' T' amt : UInt64}
    (hLe : V.toNat ≤ T.toNat) (hAmt : amt.toNat ≤ V.toNat)
    (hV' : V' = V - amt) (hT' : T' = T - amt) :
    V'.toNat ≤ T'.toNat ∧ V' ≤ T' := by
  subst hV' hT'
  have h : (V - amt).toNat ≤ (T - amt).toNat := by
    rw [u64_sub_toNat_noWrap hAmt, u64_sub_toNat_noWrap (by omega)]; omega
  exact ⟨h, UInt64.le_iff_toNat_le.mpr h⟩

/-! ### 2. Compact Byte, Stack-Frame, & 3-Seed PDA Helpers -/

/-- Exact 16-byte account-region write footprint of a non-native, delegate-zero SPL transfer. -/
def SplTransferFootprint (src dst : AccountView) (x : UInt64) : Prop :=
  inSpan (AccountView.dataPtr src + 64) 8 x ∨ inSpan (AccountView.dataPtr dst + 64) 8 x

theorem ptr_add {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64)
    (hc : c.toNat = n := by rfl) : (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

theorem pk_eq_abv {s1 s2 : SvmState} (p : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s2.mem x) : readPubkey s1 p = readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hNW fun x hx => hAbv x (by unfold inSpan at hx; omega)

theorem key_eq_abv {s1 s2 : SvmState} (acc : AccountView)
    (hLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hNW : acc.toNat + 88 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s2.mem x) : accKey s1 acc = accKey s2 acc := by
  have := keyPtr_toNat_of_lt (a := acc) (by omega); exact pk_eq_abv _ (by omega) (by omega) hAbv

theorem owner_eq_abv {s1 s2 : SvmState} (acc : AccountView)
    (hLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hNW : acc.toNat + 88 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s2.mem x) : accOwner s1 acc = accOwner s2 acc := by
  have := ownerPtr_toNat_of_lt (a := acc) (by omega); exact pk_eq_abv _ (by omega) (by omega) hAbv

theorem u32_eq_abv {s1 s2 : SvmState} (p : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s2.mem x) : s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hNW fun x hx => hAbv x (by unfold inSpan at hx; omega)

theorem memReadU64_eq_of_span {m1 m2 : UInt64 → UInt8} {a : UInt64}
    (hNW : a.toNat + 8 ≤ 2 ^ 64) (h : ∀ x, inSpan a 8 x → m1 x = m2 x) :
    memReadU64 m1 a = memReadU64 m2 a :=
  readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := m1 }) (s2 := { SvmState.empty with mem := m2 }) hNW h

theorem u64_eq_abv {s1 s2 : SvmState} (p : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s2.mem x) : s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx => hAbv x (by unfold inSpan at hx; omega)

theorem readPubkey_eq_of_32bytes {s1 s2 : SvmState} {p q : Ptr}
    (hp : p.toNat + 32 < 2 ^ 64) (hq : q.toNat + 32 < 2 ^ 64)
    (h : ∀ i < 32, s1.mem (p + UInt64.ofNat i) = s2.mem (q + UInt64.ofNat i)) :
    readPubkey s1 p = readPubkey s2 q := by
  have hGo : ∀ (n k : Nat), k + n ≤ 32 →
      memReadBytes s1.mem (p + UInt64.ofNat k) n = memReadBytes s2.mem (q + UInt64.ofNat k) n := fun n => by
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro k hk; unfold memReadBytes; rw [h k (by omega)]; congr 1
      have hStep : ∀ (a : Ptr), a.toNat + 32 < 2 ^ 64 → a + UInt64.ofNat k + 1 = a + UInt64.ofNat (k + 1) := fun a ha => by
        apply UInt64.toNat_inj.mp
        have h1 := u64_add_ofNat_toNat_noWrap (a := a) (k := k) (by omega)
        have h2 := u64_add_ofNat_toNat_noWrap (a := a) (k := k + 1) (by omega)
        rw [ptr_add 1 1 (by omega), h1, h2]; omega
      rw [hStep p hp, hStep q hq]; exact ih (k + 1) (by omega)
  have hEq := hGo 32 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0,
      memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes] at hEq
  exact pubkeyToBytes_injective hEq

theorem stackAlloc_ok {n : UInt64} {s s' : SvmState} {p : Ptr}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hGe : n.toNat ≤ s.stackSp.toNat)
    (hOk : stackAlloc n s = .ok p s') :
    p = s.stackSp - n ∧ p.toNat + n.toNat = s.stackSp.toNat ∧ s' = { s with stackSp := p } := by
  unfold stackAlloc rawStackAlloc at hOk; rw [hAlign] at hOk; cases hOk
  exact ⟨rfl, by rw [u64_sub_toNat_noWrap hGe]; omega, rfl⟩

theorem loadU64_ok_elim {p off : UInt64} {s s' : SvmState} {v : UInt64}
    (h : loadU64 p off s = .ok v s') : v = s.readU64 (p + off) ∧ s' = s := by cases h; exact ⟨rfl, rfl⟩
theorem storeU8_ok_elim {p off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : storeU8 p off v s = .ok () s') : s' = s.writeU8 (p + off) v := by cases h; rfl
theorem storeU32_ok_elim {p off : UInt64} {v : UInt32} {s s' : SvmState}
    (h : storeU32 p off v s = .ok () s') : s' = s.writeU32 (p + off) v := by cases h; rfl
theorem storeU64_ok_elim {p off v : UInt64} {s s' : SvmState}
    (h : storeU64 p off v s = .ok () s') : s' = s.writeU64 (p + off) v := by cases h; rfl
theorem require_ok_elim {cond : Bool} {err : UInt64} {s s' : SvmState}
    (h : SolanaM.require cond err s = .ok () s') : cond = true ∧ s' = s := by
  unfold SolanaM.require at h; cases cond <;> simp [SolanaM.fail] at h; cases h; exact ⟨rfl, rfl⟩

theorem writeU64_readU64_disj (s : SvmState) (b p q v : UInt64)
    (hP : b.toNat + p.toNat + 8 ≤ 2 ^ 64) (hQ : b.toNat + q.toNat + 8 ≤ 2 ^ 64)
    (hDisj : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU64 (b + q) v).readU64 (b + p) = s.readU64 (b + p) := by
  have hp := u64_add_toNat_noWrap (a := b) (b := p) (by omega)
  have hq := u64_add_toNat_noWrap (a := b) (b := q) (by omega)
  exact readU64_writeU64_disjoint_span s _ _ v (by omega) (by omega) (by unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; omega)

theorem writeU64_mem_outside_buf (s : SvmState) (b off v x : UInt64) (len : Nat)
    (hNW : b.toNat + len ≤ 2 ^ 64) (hFit : off.toNat + 8 ≤ len) (hx : ¬ inSpanNat b len x) :
    (s.writeU64 (b + off) v).mem x = s.mem x := by
  have ho := u64_add_toNat_noWrap (a := b) (b := off) (by omega)
  exact mem_writeU64_outside_span s _ x v (by omega) fun hin =>
    hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩

theorem store4_u64_spec {a v0 v1 v2 v3 : UInt64} {s : SvmState} (hNW : a.toNat + 32 ≤ 2 ^ 64) :
    let s' := writePubkey s a ⟨v0, v1, v2, v3⟩
    s'.readU64 a = v0 ∧ s'.readU64 (a + 8) = v1 ∧ s'.readU64 (a + 16) = v2 ∧ s'.readU64 (a + 24) = v3 ∧
    (∀ x : UInt64, ¬ inSpanNat a 32 x → s'.mem x = s.mem x) := by
  have hr := readPubkey_writePubkey_same s a ⟨v0, v1, v2, v3⟩ hNW
  unfold readPubkey at hr; injection hr with h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3, fun x hx => mem_writePubkey_outside_span s a x _ hNW
    fun hin => hx ⟨hin.1, by have := hin.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩⟩

theorem cpiAddrWritable_of_owned_owner (origMem proposedMem : UInt64 → UInt8)
    (inv : CpiInvocation) (info : CpiAccountInfo) (a : UInt64)
    (hMem : info ∈ cpiActiveInfos origMem inv) (hWrt : cpiMetaAllowsWrite origMem inv info = true)
    (hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr = true) (hIn : a - info.ownerPtr < 32) :
    cpiAddrWritable origMem proposedMem inv a = true := by
  unfold cpiAddrWritable; refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf; simp [hWrt, hOwn, CpiWriteWindow.contains, hIn]

theorem cpiAddrWritable_of_owned_len (origMem proposedMem : UInt64 → UInt8)
    (inv : CpiInvocation) (info : CpiAccountInfo) (a : UInt64)
    (hMem : info ∈ cpiActiveInfos origMem inv) (hWrt : cpiMetaAllowsWrite origMem inv info = true)
    (hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr = true) (hIn : a - (info.lamportsPtr + 8) < 8) :
    cpiAddrWritable origMem proposedMem inv a = true := by
  unfold cpiAddrWritable; refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf; simp [hWrt, hOwn, CpiWriteWindow.contains, hIn]

theorem cpiAddrWritable_of_owned_lamports (origMem proposedMem : UInt64 → UInt8)
    (inv : CpiInvocation) (info : CpiAccountInfo) (a : UInt64)
    (hMem : info ∈ cpiActiveInfos origMem inv) (hWrt : cpiMetaAllowsWrite origMem inv info = true)
    (hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr = true) (hIn : a - info.lamportsPtr < 8) :
    cpiAddrWritable origMem proposedMem inv a = true := by
  unfold cpiAddrWritable; refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf; simp [hWrt, hOwn, CpiWriteWindow.contains, hIn]

theorem cpiAddrWritable_of_owned_alloc_data (origMem proposedMem : UInt64 → UInt8)
    (inv : CpiInvocation) (info : CpiAccountInfo) (space a : UInt64)
    (hMem : info ∈ cpiActiveInfos origMem inv) (hWrt : cpiMetaAllowsWrite origMem inv info = true)
    (hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr = true)
    (hLen0 : info.dataLen = 0) (hNewLen : memReadU64 proposedMem (info.infoPtr + 16) = space)
    (hSpLe : space ≤ MAX_PERMITTED_DATA_INCREASE) (hIn : a - info.dataPtr < space) :
    cpiAddrWritable origMem proposedMem inv a = true := by
  unfold cpiAddrWritable
  refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf
  have hGt : space > 0 := by
    have hlt := UInt64.lt_iff_toNat_lt.mp hIn
    have h0 : (0 : UInt64).toNat = 0 := rfl
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hCap : cpiCappedDataLen 0 space = space := by
    unfold cpiCappedDataLen
    simp [hGt, hSpLe]
  have hLeMax : space ≤ MAX_ACCOUNT_DATA_LEN := by
    have hle : MAX_PERMITTED_DATA_INCREASE ≤ MAX_ACCOUNT_DATA_LEN := by decide
    exact UInt64.le_trans hSpLe hle
  have hWb : cpiWritebackDataLen 0 space = space := by
    unfold cpiWritebackDataLen
    simp [hCap, hLeMax]
  simp [hWrt, hOwn, hNewLen, hLen0, hWb, CpiWriteWindow.contains, hIn]

def mirrorWritePdaSigner3 (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr := sbuf + 8; let signersArr := sbuf + 56
  storeU32 sbuf 0 tagU32; storeU8 sbuf 4 bump
  storeU64 seedsArr 0 sbuf; storeU64 seedsArr 8 4; storeU64 seedsArr 16 keySeedPtr
  storeU64 seedsArr 24 32; storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr; storeU64 signersArr 8 3
  return signersArr

def Pda3BufAt (s : SvmState) (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) : Prop :=
  s.readU32 sbuf = tagU32 ∧ s.mem (sbuf + 4) = bump ∧
  s.readU64 (sbuf + 8) = sbuf ∧ s.readU64 (sbuf + 16) = 4 ∧
  s.readU64 (sbuf + 24) = keySeedPtr ∧ s.readU64 (sbuf + 32) = 32 ∧
  s.readU64 (sbuf + 40) = sbuf + 4 ∧ s.readU64 (sbuf + 48) = 1 ∧
  s.readU64 (sbuf + 56) = sbuf + 8 ∧ s.readU64 (sbuf + 64) = 3

theorem mirrorWritePdaSigner3_ok_spec (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr)
    (bump : UInt8) (s s' : SvmState) (ret : Ptr) (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (hOk : mirrorWritePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok ret s') :
    ret = sbuf + 56 ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧ s'.slot = s.slot ∧
    Pda3BufAt s' sbuf tagU32 keySeedPtr bump ∧ (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) := by
  unfold mirrorWritePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at hOk
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, u64_add_0, u64_add_assoc,
    show (8 : UInt64) + 8 = 16 from rfl, show (8 : UInt64) + 16 = 24 from rfl, show (8 : UInt64) + 24 = 32 from rfl,
    show (8 : UInt64) + 32 = 40 from rfl, show (8 : UInt64) + 40 = 48 from rfl, show (56 : UInt64) + 8 = 64 from rfl] at hOk
  cases hOk
  have hD : ∀ (st : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 72 → q.toNat + 8 ≤ 72 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → (st.writeU64 (sbuf + q) v).readU64 (sbuf + p) = st.readU64 (sbuf + p) :=
    fun st p q v hp hq hd => writeU64_readU64_disj st sbuf p q v (by omega) (by omega) hd
  have hO := fun st off v x hf hx => writeU64_mem_outside_buf st sbuf off v x 72 hNW hf hx
  have hM : ∀ (st : SvmState) (off v x : UInt64), 8 ≤ off.toNat → off.toNat + 8 ≤ 72 → x.toNat < sbuf.toNat + 8 →
      (st.writeU64 (sbuf + off) v).mem x = st.mem x := fun st off v x h1 h2 hx => by
    have ho := u64_add_toNat_noWrap (a := sbuf) (b := off) (by omega)
    exact mem_writeU64_outside_span st _ x v (by omega) fun hin => by unfold inSpan at hin; omega
  have h4 := ptr_add (b := sbuf) 4 4 (by omega)
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SvmState.readU64_writeU64_same _ _ _⟩, fun x hx => ?_⟩
  · rw [readU32_eq_of_memEqRange (s2 := s.writeU32 sbuf tagU32) (by omega) (fun x hx => by
      unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl
      rw [hM _ 64 _ x (by decide) (by decide) (by omega), hM _ 56 _ x (by decide) (by decide) (by omega),
          hM _ 48 _ x (by decide) (by decide) (by omega), hM _ 40 _ x (by decide) (by decide) (by omega),
          hM _ 32 _ x (by decide) (by decide) (by omega), hM _ 24 _ x (by decide) (by decide) (by omega),
          hM _ 16 _ x (by decide) (by decide) (by omega), hM _ 8 _ x (by decide) (by decide) (by omega),
          mem_writeU8_ne _ _ x _ (fun heq => by subst heq; omega)]), readU32_writeU32_same]
  · rw [hM _ 64 _ _ (by decide) (by decide) (by omega), hM _ 56 _ _ (by decide) (by decide) (by omega),
        hM _ 48 _ _ (by decide) (by decide) (by omega), hM _ 40 _ _ (by decide) (by decide) (by omega),
        hM _ 32 _ _ (by decide) (by decide) (by omega), hM _ 24 _ _ (by decide) (by decide) (by omega),
        hM _ 16 _ _ (by decide) (by decide) (by omega), hM _ 8 _ _ (by decide) (by decide) (by omega), mem_writeU8_same]
  · rw [hD _ 8 64 _ (by decide) (by decide) (by decide), hD _ 8 56 _ (by decide) (by decide) (by decide),
        hD _ 8 48 _ (by decide) (by decide) (by decide), hD _ 8 40 _ (by decide) (by decide) (by decide),
        hD _ 8 32 _ (by decide) (by decide) (by decide), hD _ 8 24 _ (by decide) (by decide) (by decide),
        hD _ 8 16 _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  · rw [hD _ 16 64 _ (by decide) (by decide) (by decide), hD _ 16 56 _ (by decide) (by decide) (by decide),
        hD _ 16 48 _ (by decide) (by decide) (by decide), hD _ 16 40 _ (by decide) (by decide) (by decide),
        hD _ 16 32 _ (by decide) (by decide) (by decide), hD _ 16 24 _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  · rw [hD _ 24 64 _ (by decide) (by decide) (by decide), hD _ 24 56 _ (by decide) (by decide) (by decide),
        hD _ 24 48 _ (by decide) (by decide) (by decide), hD _ 24 40 _ (by decide) (by decide) (by decide),
        hD _ 24 32 _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  · rw [hD _ 32 64 _ (by decide) (by decide) (by decide), hD _ 32 56 _ (by decide) (by decide) (by decide),
        hD _ 32 48 _ (by decide) (by decide) (by decide), hD _ 32 40 _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  · rw [hD _ 40 64 _ (by decide) (by decide) (by decide), hD _ 40 56 _ (by decide) (by decide) (by decide),
        hD _ 40 48 _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  · rw [hD _ 48 64 _ (by decide) (by decide) (by decide), hD _ 48 56 _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  · rw [hD _ 56 64 _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  · rw [hO _ 64 _ x (by decide) hx, hO _ 56 _ x (by decide) hx, hO _ 48 _ x (by decide) hx,
        hO _ 40 _ x (by decide) hx, hO _ 32 _ x (by decide) hx, hO _ 24 _ x (by decide) hx,
        hO _ 16 _ x (by decide) hx, hO _ 8 _ x (by decide) hx,
        mem_writeU8_ne _ _ x _ (fun heq => hx ⟨by rw [heq, h4]; omega, by rw [heq, h4]; omega⟩),
        mem_writeU32_outside _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)]

theorem pda3_stores_bind_ok {k : SolanaM Unit} {sbuf keySeedPtr : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s sPost : SvmState} (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (hOk : (do storeU32 sbuf 0 tagU32; storeU8 sbuf 4 bump
               storeU64 (sbuf + 8) 0 sbuf; storeU64 (sbuf + 8) 8 4; storeU64 (sbuf + 8) 16 keySeedPtr
               storeU64 (sbuf + 8) 24 32; storeU64 (sbuf + 8) 32 (sbuf + 4); storeU64 (sbuf + 8) 40 1
               storeU64 (sbuf + 56) 0 (sbuf + 8); storeU64 (sbuf + 56) 8 3; k) s = .ok () sPost) :
    ∃ s', s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.txDataAllocated = s.txDataAllocated ∧ s'.slot = s.slot ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
      Pda3BufAt s' sbuf tagU32 keySeedPtr bump ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) ∧ k s' = .ok () sPost := by
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s1, h1, hOk⟩; have hs1 := storeU32_ok_elim h1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, h2, hOk⟩; have hs2 := storeU8_ok_elim h2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, h3, hOk⟩; have hs3 := storeU64_ok_elim h3
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, h4, hOk⟩; have hs4 := storeU64_ok_elim h4
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s5, h5, hOk⟩; have hs5 := storeU64_ok_elim h5
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s6, h6, hOk⟩; have hs6 := storeU64_ok_elim h6
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s7, h7, hOk⟩; have hs7 := storeU64_ok_elim h7
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s8, h8, hOk⟩; have hs8 := storeU64_ok_elim h8
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s9, h9, hOk⟩; have hs9 := storeU64_ok_elim h9
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s10, h10, hK⟩; have hs10 := storeU64_ok_elim h10
  have hM : mirrorWritePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok (sbuf + 56) s10 := by
    rw [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]; rfl
  obtain ⟨_, hSp, hH, hC, hT, hSl, hBuf, hOut⟩ := mirrorWritePdaSigner3_ok_spec sbuf tagU32 keySeedPtr bump s s10 (sbuf + 56) hNW hM
  have hPriv : s10.callerSlotPrivileges = s.callerSlotPrivileges := by
    rw [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
    rfl
  have hOrig : s10.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
    rw [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
    rfl
  exact ⟨s10, hSp, hH, hC, hT, hSl, hPriv, hOrig, hBuf, hOut, hK⟩

theorem pda3_derive_from_buf {s s0 : SvmState} {sbuf keySeedPtr keyPtr : Ptr}
    {tagU32 : UInt32} {bump : UInt8} {progBytes : List UInt8}
    (hSbufPos : 0 < sbuf.toNat) (hSbufNW : sbuf.toNat + 72 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hKeyLo : ACC_MEM_LO.toNat ≤ keyPtr.toNat) (hKeyNW : keyPtr.toNat + 32 < 2 ^ 64)
    (hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = s0.mem x)
    (hBuf : Pda3BufAt s sbuf tagU32 keySeedPtr bump)
    (hSigned : cpiSignedBySeeds s.mem progBytes keyPtr (sbuf + 56) 1 = true) :
    pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) progBytes =
      pubkeyToBytes (readPubkey s0 keyPtr) ∧
    ConcreteIsOffCurvePda (readPubkey s0 keyPtr) := by
  have hOffS : ConcreteIsOffCurvePda (readPubkey s keyPtr) := cpiSignedBySeeds_implies_offCurve hSigned
  have hOff : ConcreteIsOffCurvePda (readPubkey s0 keyPtr) := by
    rwa [pk_eq_abv keyPtr hKeyLo (by omega) hAbv] at hOffS
  refine ⟨?_, hOff⟩
  rcases hBuf with ⟨hTag, hBump, hA0, hL0, hA1, hL1, hA2, hL2, hS0, hSL⟩
  have hNe : ∀ c : UInt64, c.toNat ≤ 64 → sbuf + c ≠ 0 := fun c hc h => by
    have := congrArg UInt64.toNat h; rw [u64_add_toNat_noWrap (by omega)] at this; change _ = 0 at this; omega
  have hSeedNe : keySeedPtr ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h; change keySeedPtr.toNat = 0 at this
    have : 0 < ACC_MEM_LO.toNat := by decide
    omega
  have hSbufNe : sbuf ≠ 0 := fun h => by have := congrArg UInt64.toNat h; change sbuf.toNat = 0 at this; omega
  unfold cpiSignedBySeeds cpiSignedBySeedsLoop at hSigned
  simp only [show ((1 : UInt64) == 0) = false by decide, show decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false by decide,
    beq_false_of_ne (hNe 56 (by decide)), Bool.false_or, show (1 : UInt64).toNat = 1 from rfl, cpiSignedBySeedsLoop] at hSigned
  have hS0' : memReadU64 s.mem (sbuf + 56) = sbuf + 8 := hS0
  have hSL' : memReadU64 s.mem (sbuf + 56 + 8) = 3 := by rw [u64_add_assoc, show (56 : UInt64) + 8 = 64 from rfl]; exact hSL
  simp only [hS0', hSL', show decide ((3 : UInt64) > MAX_PDA_SEEDS) = false by decide,
    show ((3 : UInt64) != 0) = true by decide, beq_false_of_ne (hNe 8 (by decide)), Bool.true_and, Bool.false_or, Bool.or_false] at hSigned
  by_cases hPL : (progBytes.length != 32) = true
  · simp [hPL] at hSigned
  · simp only [hPL, Bool.false_eq_true, ↓reduceIte, show (3 : UInt64).toNat = 3 from rfl] at hSigned
    have hA0' : memReadU64 s.mem (sbuf + 8) = sbuf := hA0
    have hL0' : memReadU64 s.mem (sbuf + 8 + 8) = 4 := by rw [u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl]; exact hL0
    have hA1' : memReadU64 s.mem (sbuf + 8 + 16) = keySeedPtr := by rw [u64_add_assoc, show (8 : UInt64) + 16 = 24 from rfl]; exact hA1
    have hL1' : memReadU64 s.mem (sbuf + 8 + 16 + 8) = 32 := by rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 8) = 32 from rfl]; exact hL1
    have hA2' : memReadU64 s.mem (sbuf + 8 + 16 + 16) = sbuf + 4 := by rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 16) = 40 from rfl]; exact hA2
    have hL2' : memReadU64 s.mem (sbuf + 8 + 16 + 16 + 8) = 1 := by rw [u64_add_assoc, u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + (16 + 8)) = 48 from rfl]; exact hL2
    have hDec : decodeSignerSeedGroup s.mem (sbuf + 8) 3 =
        some (memReadBytes s.mem sbuf 4 ++ (memReadBytes s.mem keySeedPtr 32 ++ memReadBytes s.mem (sbuf + 4) 1)) := by
      simp only [decodeSignerSeedGroup, hA0', hL0', hA1', hL1', hA2', hL2',
        show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
        show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show ((4 : UInt64) != 0) = true by decide,
        show ((32 : UInt64) != 0) = true by decide, show ((1 : UInt64) != 0) = true by decide,
        beq_false_of_ne hSbufNe, beq_false_of_ne hSeedNe, beq_false_of_ne (hNe 4 (by decide)),
        Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl, List.append_nil]
    rw [hDec] at hSigned; dsimp only at hSigned
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigned
    have hEq := hSigned.1
    rw [memReadBytes_4_eq_u32ToLeBytes, memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes,
        show memReadU32 s.mem sbuf = s.readU32 sbuf from rfl, hTag,
        pk_eq_abv keySeedPtr hSeedLo (by omega) hAbv, pk_eq_abv keyPtr hKeyLo (by omega) hAbv] at hEq
    simp only [memReadBytes, hBump] at hEq
    unfold pdaDerive pda3SeedsBytes; simpa only [List.append_assoc] using hEq

theorem pda3Buf_transfer {s1 s2 : SvmState} {sbuf : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hNW : sbuf.toNat + 72 ≤ 2 ^ 64) (hEq : ∀ x, inSpanNat sbuf 72 x → s2.mem x = s1.mem x)
    (hB : Pda3BufAt s1 sbuf tagU32 keySeedPtr bump) : Pda3BufAt s2 sbuf tagU32 keySeedPtr bump := by
  have hR64 : ∀ c : UInt64, c.toNat + 8 ≤ 72 → s2.readU64 (sbuf + c) = s1.readU64 (sbuf + c) := fun c hc => by
    have hcN := u64_add_toNat_noWrap (a := sbuf) (b := c) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have h4 := ptr_add (b := sbuf) 4 4 (by omega)
  rcases hB with ⟨h0, h1, h2, h3, h4', h5, h6, h7, h8, h9⟩
  exact ⟨(readU32_eq_of_memEqRange (by omega) fun x hx => hEq x ⟨hx.1, by have := hx.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩).trans h0,
    (hEq _ ⟨by omega, by omega⟩).trans h1, (hR64 8 (by decide)).trans h2, (hR64 16 (by decide)).trans h3,
    (hR64 24 (by decide)).trans h4', (hR64 32 (by decide)).trans h5, (hR64 40 (by decide)).trans h6,
    (hR64 48 (by decide)).trans h7, (hR64 56 (by decide)).trans h8, (hR64 64 (by decide)).trans h9⟩

theorem stack_preserves_above_accLo {s s' : SvmState} {p : Ptr} {n : Nat}
    (hHi : p.toNat + n ≤ STACK_MEM_HI.toNat) (hOut : ∀ x : UInt64, ¬ inSpanNat p n x → s'.mem x = s.mem x) :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := fun x hx =>
  hOut x fun hin => by
    unfold inSpanNat at hin; have hLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    omega

theorem decodeOneInfo_eq {sPrep sInfo s0 : SvmState} {ptr : Ptr} {acc : AccountView}
    (hNW : ptr.toNat + 51 < 2 ^ 64) (hEq : ∀ x, inSpanNat ptr 51 x → sPrep.mem x = sInfo.mem x)
    (h0 : sInfo.readU64 ptr = AccountView.keyPtr acc) (h1 : sInfo.readU64 (ptr + 8) = acc + ABI.accLamportsOffset)
    (h2 : sInfo.readU64 (ptr + 16) = s0.readU64 (acc + ABI.accDataLenOffset))
    (h3 : sInfo.readU64 (ptr + 24) = AccountView.dataPtr acc) (h4 : sInfo.readU64 (ptr + 32) = AccountView.ownerPtr acc)
    (h5 : sInfo.mem (ptr + 48) = s0.mem (acc + ABI.accIsSignerOffset))
    (h6 : sInfo.mem (ptr + 49) = s0.mem (acc + ABI.accIsWritableOffset)) :
    ({ infoPtr := ptr, keyPtr := memReadU64 sPrep.mem ptr, lamportsPtr := memReadU64 sPrep.mem (ptr + 8),
       dataLen := memReadU64 sPrep.mem (ptr + 16), dataPtr := memReadU64 sPrep.mem (ptr + 24),
       ownerPtr := memReadU64 sPrep.mem (ptr + 32), isSigner := sPrep.mem (ptr + 48) != 0,
       isWritable := sPrep.mem (ptr + 49) != 0 } : CpiAccountInfo) =
    { infoPtr := ptr, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
      dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
      ownerPtr := AccountView.ownerPtr acc, isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0,
      isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } := by
  have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (ptr + off) = sInfo.readU64 (ptr + off) := fun off ho => by
    have hO := u64_add_toNat_noWrap (a := ptr) (b := off) (by omega); rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have hR8 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (ptr + off) = sInfo.mem (ptr + off) := fun off ho =>
    hEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  rw [show memReadU64 sPrep.mem ptr = sInfo.readU64 ptr from by simpa [u64_add_0] using hR64 0 (by decide),
      hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide),
      hR8 48 (by decide), hR8 49 (by decide), h0, h1, h2, h3, h4, h5, h6]

theorem accHeader_eq_of_above {s1 s2 : SvmState} {acc : AccountView}
    (hLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hNW : acc.toNat + 88 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s2.mem x) :
    s1.readU64 (acc + ABI.accDataLenOffset) = s2.readU64 (acc + ABI.accDataLenOffset) ∧
    s1.mem (acc + ABI.accIsSignerOffset) = s2.mem (acc + ABI.accIsSignerOffset) ∧
    s1.mem (acc + ABI.accIsWritableOffset) = s2.mem (acc + ABI.accIsWritableOffset) := by
  have h80 := ptr_add (b := acc) ABI.accDataLenOffset 80 (by omega)
  have h1 := ptr_add (b := acc) ABI.accIsSignerOffset 1 (by omega)
  have h2 := ptr_add (b := acc) ABI.accIsWritableOffset 2 (by omega)
  exact ⟨u64_eq_abv _ (by omega) (by omega) hAbv, hAbv _ (by omega), hAbv _ (by omega)⟩

def accCallerSigner (s : SvmState) (acc : AccountView) : Bool :=
  match s.callerSlotPrivileges (acc + ABI.accLamportsOffset) with
  | some p => p.1
  | none => match s.callerSlotPrivileges (AccountView.keyPtr acc) with
    | some p => p.1
    | none => s.mem (acc + ABI.accIsSignerOffset) != 0

def accCallerWritable (s : SvmState) (acc : AccountView) : Bool :=
  match s.callerSlotPrivileges (acc + ABI.accLamportsOffset) with
  | some p => p.2
  | none => match s.callerSlotPrivileges (AccountView.keyPtr acc) with
    | some p => p.2
    | none => s.mem (acc + ABI.accIsWritableOffset) != 0

private theorem cpiCallerPrivileges_eq_accCaller_core {s0 sPrep : SvmState} {acc : AccountView}
    {info : CpiAccountInfo} (hLam : info.lamportsPtr = acc + ABI.accLamportsOffset)
    (hKey : info.keyPtr = AccountView.keyPtr acc) (hNW : acc.toNat + 72 < 2 ^ 64)
    (hSig : sPrep.mem (acc + ABI.accIsSignerOffset) = s0.mem (acc + ABI.accIsSignerOffset))
    (hWrt : sPrep.mem (acc + ABI.accIsWritableOffset) = s0.mem (acc + ABI.accIsWritableOffset)) :
    cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem info =
      (accCallerSigner s0 acc, accCallerWritable s0 acc) := by
  have h72 := ptr_add (b := acc) ABI.accLamportsOffset 72 hNW
  have h1 := ptr_add (b := acc) ABI.accIsSignerOffset 1 (by omega)
  have h2 := ptr_add (b := acc) ABI.accIsWritableOffset 2 (by omega)
  have h71 : (71 : UInt64).toNat = 71 := rfl
  have h70 : (70 : UInt64).toNat = 70 := rfl
  have e1 : (acc + ABI.accLamportsOffset) - 71 = acc + ABI.accIsSignerOffset := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), h72, h1, h71]
    omega
  have e2 : (acc + ABI.accLamportsOffset) - 70 = acc + ABI.accIsWritableOffset := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), h72, h2, h70]
    omega
  unfold cpiCallerPrivileges accCallerSigner accCallerWritable
  rw [hLam, hKey]
  cases hP1 : s0.callerSlotPrivileges (acc + ABI.accLamportsOffset) with
  | some p =>
    cases p
    rfl
  | none =>
    cases hP2 : s0.callerSlotPrivileges (AccountView.keyPtr acc) with
    | some p =>
      cases p
      rfl
    | none => rw [e1, e2, hSig, hWrt]

theorem cpiCallerPrivileges_eq_accCaller_hi {s0 sPrep : SvmState} {acc : AccountView}
    {info : CpiAccountInfo} (hLam : info.lamportsPtr = acc + ABI.accLamportsOffset)
    (hKey : info.keyPtr = AccountView.keyPtr acc) (hLo : STACK_MEM_HI.toNat ≤ acc.toNat)
    (hNW : acc.toNat + 72 < 2 ^ 64)
    (hAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) :
    cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem info =
      (accCallerSigner s0 acc, accCallerWritable s0 acc) := by
  have h1 := ptr_add (b := acc) ABI.accIsSignerOffset 1 (by omega)
  have h2 := ptr_add (b := acc) ABI.accIsWritableOffset 2 (by omega)
  exact cpiCallerPrivileges_eq_accCaller_core hLam hKey hNW
    (hAbv _ (by
      rw [h1]
      omega))
    (hAbv _ (by
      rw [h2]
      omega))

theorem cpiCallerPrivileges_eq_accCaller {s0 sPrep : SvmState} {acc : AccountView}
    {info : CpiAccountInfo} (hLam : info.lamportsPtr = acc + ABI.accLamportsOffset)
    (hKey : info.keyPtr = AccountView.keyPtr acc) (hLo : ACC_MEM_LO.toNat ≤ acc.toNat)
    (hNW : acc.toNat + 72 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) :
    cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem info =
      (accCallerSigner s0 acc, accCallerWritable s0 acc) := by
  have h1 := ptr_add (b := acc) ABI.accIsSignerOffset 1 (by omega)
  have h2 := ptr_add (b := acc) ABI.accIsWritableOffset 2 (by omega)
  exact cpiCallerPrivileges_eq_accCaller_core hLam hKey hNW
    (hAbv _ (by
      rw [h1]
      omega))
    (hAbv _ (by
      rw [h2]
      omega))

theorem accCallerWritable_of_cpi {s0 sPrep : SvmState} {acc : AccountView}
    {info : CpiAccountInfo} (hLam : info.lamportsPtr = acc + ABI.accLamportsOffset)
    (hKey : info.keyPtr = AccountView.keyPtr acc) (hLo : ACC_MEM_LO.toNat ≤ acc.toNat)
    (hNW : acc.toNat + 72 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x)
    (hW : (cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem info).2 = true) :
    accCallerWritable s0 acc = true := by
  rw [cpiCallerPrivileges_eq_accCaller hLam hKey hLo hNW hAbv] at hW
  exact hW

theorem accCallerSigner_false_of_cpi {s0 sPrep : SvmState} {acc : AccountView}
    {info : CpiAccountInfo} (hLam : info.lamportsPtr = acc + ABI.accLamportsOffset)
    (hKey : info.keyPtr = AccountView.keyPtr acc) (hLo : ACC_MEM_LO.toNat ≤ acc.toNat)
    (hNW : acc.toNat + 72 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x)
    (hS : accCallerSigner s0 acc = false) :
    (cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem info).1 = false := by
  rw [cpiCallerPrivileges_eq_accCaller hLam hKey hLo hNW hAbv]
  exact hS

theorem accCallerSigner_eq_of_above {s1 s2 : SvmState} {acc : AccountView}
    (hPriv : s1.callerSlotPrivileges = s2.callerSlotPrivileges)
    (hLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hNW : acc.toNat + 88 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s2.mem x) :
    accCallerSigner s1 acc = accCallerSigner s2 acc := by
  have h1 := ptr_add (b := acc) ABI.accIsSignerOffset 1 (by omega)
  unfold accCallerSigner
  rw [hPriv, hAbv _ (by omega)]

theorem accCallerWritable_eq_of_above {s1 s2 : SvmState} {acc : AccountView}
    (hPriv : s1.callerSlotPrivileges = s2.callerSlotPrivileges)
    (hLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hNW : acc.toNat + 88 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s2.mem x) :
    accCallerWritable s1 acc = accCallerWritable s2 acc := by
  have h2 := ptr_add (b := acc) ABI.accIsWritableOffset 2 (by omega)
  unfold accCallerWritable
  rw [hPriv, hAbv _ (by omega)]

theorem writable_nz_of_cpi {mem : UInt64 → UInt8} {inv : CpiInvocation} {idx : Nat}
    {info : CpiAccountInfo} (hW : cpiCalleeIsWritable mem inv idx info = true) :
    (cpiCallerPrivileges inv.callerSlotPrivileges mem info).2 = true := by
  unfold cpiCalleeIsWritable at hW
  split at hW
  · cases hW
  · rename_i hNot
    cases h : (cpiCallerPrivileges inv.callerSlotPrivileges mem info).2 with
    | false =>
      simp [h] at hNot
    | true => rfl

theorem signedBySeeds_of_cpi_nonSigner {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {idx : Nat} {info : CpiAccountInfo}
    (hNS : (cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 = false)
    (hS : cpiCalleeIsSigner mem inv idx info = true) :
    cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = true := by
  unfold cpiCalleeIsSigner at hS
  split at hS
  · cases hS
  · dsimp only at hS
    split at hS
    · simp only [hNS, Bool.false_or, Bool.and_eq_true] at hS
      exact hS.1.2
    · cases hS

/-! ### 3. SPL Token `TransferChecked` State-Level Specs & PDA Signer Safety -/

def mirrorExecTransferChecked (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0; let mint ← loadU64 accs4Ptr 8
  let dest ← loadU64 accs4Ptr 16; let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  storeU8 data 0 12; storeU64 data 1 amount; storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

abbrev tcInfo (s : SvmState) (ip acc : UInt64) : CpiAccountInfo :=
  { infoPtr := ip, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
    dataLen := s.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
    ownerPtr := AccountView.ownerPtr acc, isSigner := s.mem (acc + ABI.accIsSignerOffset) != 0,
    isWritable := s.mem (acc + ABI.accIsWritableOffset) != 0 }

/-- `a` lies behind the data of one of `accs` that the calling program owns, so a successful call that passes it
    may have cleared that byte (`cpiClears`). Read from the state before the call. An account the System program
    owns is never cut, since no SBF program runs under the System program's id. -/
def BehindData (s : SvmState) (accs : List AccountView) (a : UInt64) : Bool :=
  accs.any fun acc =>
    (memReadBytes s.mem (AccountView.ownerPtr acc) 32 == s.callerProgramId &&
      !memIsZero32 s.mem (AccountView.ownerPtr acc)) &&
    (CpiCut.mk (AccountView.dataPtr acc) (s.readU64 (acc + ABI.accDataLenOffset))
      ((s.callerSlotOrigDataLens acc).getD (s.readU64 (acc + ABI.accDataLenOffset)) +
        MAX_PERMITTED_DATA_INCREASE)).contains a

/-- A call clears nothing when the caller owns none of the accounts whose infos it passes. -/
theorem cpiClears_false_of_foreign {s : SvmState} {inv : CpiInvocation}
    (foreign : ∀ info ∈ inv.infos, memReadBytes s.mem info.ownerPtr 32 ≠ inv.callerProgramId) (a : UInt64) :
    cpiClears s inv a = false := by
  unfold cpiClears cpiCuts
  rw [List.any_eq_false]
  intro cut member _
  obtain ⟨info, kept, -⟩ := List.mem_map.mp member
  obtain ⟨active, ours⟩ := List.mem_filter.mp kept
  rw [Bool.and_eq_true, Bool.and_eq_true] at ours
  exact foreign info (cpiActiveInfos_mem active) (beq_iff_eq.mp ours.1.2)

/-- The calling program owns none of `accs`, so a call that passes them clears nothing. -/
def OwnsNone (s : SvmState) (accs : List AccountView) : Prop :=
  ∀ acc ∈ accs, memReadBytes s.mem (AccountView.ownerPtr acc) 32 ≠ s.callerProgramId

/-- No byte is behind the data of accounts the caller does not own. -/
theorem behindData_false_of_foreign {s : SvmState} {accs : List AccountView} (foreign : OwnsNone s accs) (a : UInt64) :
    BehindData s accs a = false := by
  unfold BehindData
  rw [List.any_eq_false]
  intro acc listed
  rw [beq_eq_false_iff_ne.mpr (foreign acc listed), Bool.false_and, Bool.false_and]
  decide

theorem behindData_cons (s : SvmState) (acc : AccountView) (accs : List AccountView) (x : UInt64) :
    BehindData s (acc :: accs) x = (BehindData s [acc] x || BehindData s accs x) := by
  simp [BehindData]

/-- Nothing is behind the data of an account of the System program. -/
theorem behindData_false_of_system {s : SvmState} {acc : AccountView}
    (system : memIsZero32 s.mem (AccountView.ownerPtr acc) = true) (x : UInt64) : BehindData s [acc] x = false := by
  unfold BehindData
  rw [List.any_cons, List.any_nil, Bool.or_false, system, Bool.not_true, Bool.and_false, Bool.false_and]

/-- What a call clears is `BehindData` of the accounts whose infos it passes, read from any earlier state with the
    same input region. -/
theorem cpiClears_false_of_behindData {s0 s : SvmState} {inv : CpiInvocation} {accs : List AccountView}
    (same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = s0.mem x)
    (pid : inv.callerProgramId = s0.callerProgramId)
    (orig : s.callerSlotOrigDataLens = s0.callerSlotOrigDataLens)
    (infos : ∀ info ∈ inv.infos, ∃ acc ∈ accs, info.lamportsPtr = acc + ABI.accLamportsOffset ∧
      info.dataPtr = AccountView.dataPtr acc ∧ info.ownerPtr = AccountView.ownerPtr acc ∧
      info.dataLen = s0.readU64 (acc + ABI.accDataLenOffset))
    (fits : ∀ acc ∈ accs, ACC_MEM_LO.toNat ≤ acc.toNat ∧ acc.toNat + 88 ≤ 2 ^ 64)
    {x : UInt64} (clear : BehindData s0 accs x = false) : cpiClears s inv x = false := by
  unfold cpiClears cpiCuts
  rw [List.any_eq_false]
  intro cut member contains
  obtain ⟨info, kept, rfl⟩ := List.mem_map.mp member
  obtain ⟨active, ours⟩ := List.mem_filter.mp kept
  obtain ⟨acc, listed, lamports, data, owner, size⟩ := infos info (cpiActiveInfos_mem active)
  obtain ⟨low, high⟩ := fits acc listed
  have h40 : (AccountView.ownerPtr acc).toNat = acc.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
  have h80 : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 :=
    u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have cell : info.lamportsPtr + 8 = acc + ABI.accDataLenOffset := by
    rw [lamports, u64_add_assoc]
    rfl
  have length : memReadU64 s.mem (info.lamportsPtr + 8) = s0.readU64 (acc + ABI.accDataLenOffset) := by
    rw [cell, memReadU64_eq_readU64]
    refine SplTokenSpecs.memReadU64_eq_of_span (by omega) fun y inside => same y ?_
    unfold inSpan at inside
    omega
  have owners : memReadBytes s.mem info.ownerPtr 32 = memReadBytes s0.mem (AccountView.ownerPtr acc) 32 := by
    rw [owner, memReadBytes_32_eq_pubkeyToBytes s, memReadBytes_32_eq_pubkeyToBytes s0,
      pk_eq_abv (AccountView.ownerPtr acc) (by omega) (by omega) same]
  have dataAt : info.dataPtr - ABI.accDataOffset = acc := by
    rw [data]
    exact UInt64.add_sub_cancel _ _
  have no := List.any_eq_false.mp clear acc listed
  apply no
  rw [Bool.and_eq_true, Bool.and_eq_true] at ours
  have zeros : memIsZero32 s.mem info.ownerPtr = memIsZero32 s0.mem (AccountView.ownerPtr acc) := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [memIsZero32_iff_readPubkey, memIsZero32_iff_readPubkey, owner,
      pk_eq_abv (AccountView.ownerPtr acc) (by omega) (by omega) same]
  have owned : (memReadBytes s0.mem (AccountView.ownerPtr acc) 32 == s0.callerProgramId &&
      !memIsZero32 s0.mem (AccountView.ownerPtr acc)) = true := by
    rw [← owners, ← zeros, ← pid, Bool.and_eq_true]
    exact ⟨ours.1.2, ours.2⟩
  rw [owned, Bool.true_and]
  unfold cpiCutOf at contains
  rw [length, dataAt, orig, size, data] at contains
  exact contains

/-- `BehindData` reads only owners and data lengths of the input region. -/
theorem behindData_congr {s1 s2 : SvmState} {accs : List AccountView}
    (same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s2.mem x)
    (pid : s1.callerProgramId = s2.callerProgramId) (orig : s1.callerSlotOrigDataLens = s2.callerSlotOrigDataLens)
    (fits : ∀ acc ∈ accs, ACC_MEM_LO.toNat ≤ acc.toNat ∧ acc.toNat + 88 < 2 ^ 64) (x : UInt64) :
    BehindData s1 accs x = BehindData s2 accs x := by
  have each : ∀ acc ∈ accs, memReadBytes s1.mem (AccountView.ownerPtr acc) 32 =
        memReadBytes s2.mem (AccountView.ownerPtr acc) 32 ∧
      memIsZero32 s1.mem (AccountView.ownerPtr acc) = memIsZero32 s2.mem (AccountView.ownerPtr acc) ∧
      s1.readU64 (acc + ABI.accDataLenOffset) = s2.readU64 (acc + ABI.accDataLenOffset) := fun acc listed => by
    obtain ⟨low, high⟩ := fits acc listed
    have h40 : (AccountView.ownerPtr acc).toNat = acc.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
    have h80 : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 :=
      u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [memReadBytes_32_eq_pubkeyToBytes s1, memReadBytes_32_eq_pubkeyToBytes s2,
        pk_eq_abv (AccountView.ownerPtr acc) (by omega) (by omega) same]
    · refine Bool.eq_iff_iff.mpr ?_
      rw [memIsZero32_iff_readPubkey, memIsZero32_iff_readPubkey,
        pk_eq_abv (AccountView.ownerPtr acc) (by omega) (by omega) same]
    · exact readU64_eq_of_memEqRange (by omega) fun y inside => same y (by unfold inSpan at inside; omega)
  unfold BehindData
  rw [pid, orig]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true]
  refine ⟨fun ⟨acc, listed, holds⟩ => ⟨acc, listed, ?_⟩, fun ⟨acc, listed, holds⟩ => ⟨acc, listed, ?_⟩⟩
  · rwa [(each acc listed).1, (each acc listed).2.1, (each acc listed).2.2] at holds
  · rwa [(each acc listed).1, (each acc listed).2.1, (each acc listed).2.2]

/-- No byte below an account's data is behind it: the owner, the lamports and the data length are not. -/
theorem behindData_below_data (s : SvmState) (acc : AccountView) (fits : acc.toNat + 88 < 2 ^ 64) {x : UInt64}
    (below : x.toNat < acc.toNat + 88) : BehindData s [acc] x = false := by
  have at88 : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  unfold BehindData CpiCut.contains
  rw [List.any_cons, List.any_nil, Bool.or_false]
  have no : decide (AccountView.dataPtr acc ≤ x) = false := by
    rw [decide_eq_false_iff_not, UInt64.le_iff_toNat_le, at88]
    omega
  simp only [no, Bool.and_false, Bool.false_and]

/-- The owner, lamports, data length and the 165 bytes of data of a token account: what a transfer writes back. -/
def TokenAccountBytes (acc : AccountView) (x : UInt64) : Prop :=
  acc.toNat + 40 ≤ x.toNat ∧ x.toNat < acc.toNat + 253

/-- Where the frame of a token transfer speaks: not behind the data of a passed account of the caller, or in the
    owner, lamports, data length or data of the source or the destination. -/
def TransferKeeps (s : SvmState) (source mint dest authority : AccountView) (x : UInt64) : Prop :=
  BehindData s [source, mint, dest, authority] x = false ∨ TokenAccountBytes source x ∨ TokenAccountBytes dest x

theorem writeMeta_slot {m : Ptr} {a : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m a w sg s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h; cases h; rfl

theorem writeAccountInfo_slot {p : Ptr} {a : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p a s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h; rfl

theorem writeInstruction_slot {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h; cases h; rfl

theorem writeMeta_rent {m : Ptr} {a : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m a w sg s = .ok () s') : s'.rent = s.rent := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h
  rfl

theorem writeAccountInfo_rent {p : Ptr} {a : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p a s = .ok () s') : s'.rent = s.rent := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8
    storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h
  rfl

theorem writeInstruction_rent {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') : s'.rent = s.rent := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h
  cases h
  rfl

theorem writeMeta_callerSlotPrivileges {m : Ptr} {a : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m a w sg s = .ok () s') : s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h
  rfl

theorem writeAccountInfo_callerSlotPrivileges {p : Ptr} {a : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p a s = .ok () s') : s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h
  rfl

theorem writeInstruction_callerSlotPrivileges {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') :
    s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h
  cases h
  rfl

theorem mirrorWritePdaSigner3_callerSlotPrivileges {sbuf : Ptr} {tagU32 : UInt32}
    {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState} {ret : Ptr}
    (h : mirrorWritePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok ret s') :
    s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold mirrorWritePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at h
  cases h
  rfl

theorem writeMeta_callerSlotOrigDataLens {m : Ptr} {a : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m a w sg s = .ok () s') : s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h
  rfl

theorem writeAccountInfo_callerSlotOrigDataLens {p : Ptr} {a : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p a s = .ok () s') : s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h
  rfl

theorem writeInstruction_callerSlotOrigDataLens {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') :
    s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h
  cases h
  rfl

theorem mirrorWritePdaSigner3_callerSlotOrigDataLens {sbuf : Ptr} {tagU32 : UInt32}
    {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState} {ret : Ptr}
    (h : mirrorWritePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok ret s') :
    s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold mirrorWritePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at h
  cases h
  rfl

theorem mirrorWritePdaSigner3_rent {sbuf : Ptr} {tagU32 : UInt32}
    {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState} {ret : Ptr}
    (h : mirrorWritePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok ret s') :
    s'.rent = s.rent := by
  unfold mirrorWritePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at h
  cases h
  rfl

/-- For SPL Token v1 `TransferChecked` (`op = 12`) with `inv.infos = [src, mint, dst, auth]`,
    `inv.metasLen = 4`, `inv.metasPtr ≠ 0`, and metas `0..3` matching `src..auth`, any
    succeeding `defaultCpiHandler mem inv = (0, mem')` resolves `src` to `src`, `mint` to
    `mint` (since `165 ≠ 82`), `dst` to `dst` (when `src.key ≠ dst.key`) or `src` (self-transfer),
    and `auth` to an element `auth' ∈ [src, mint, dst, auth]` with `auth'.key = auth.key`. -/
theorem resolveDefaultCpiInfos_splTransferChecked_of_metas4
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = [src, mint, dst, auth])
    (hMLen : inv.metasLen = 4) (hMPtr : inv.metasPtr ≠ 0)
    (hM0 : memReadU64 mem inv.metasPtr = src.keyPtr)
    (hM1 : memReadU64 mem (inv.metasPtr + 16) = mint.keyPtr)
    (hM2 : memReadU64 mem (inv.metasPtr + 16 + 16) = dst.keyPtr)
    (hM3 : memReadU64 mem (inv.metasPtr + 16 + 16 + 16) = auth.keyPtr)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    ∃ dst' auth',
      (dst' = src ∨ dst' = dst) ∧
      (memEq32 mem src.keyPtr dst.keyPtr = false → dst' = dst) ∧
      (memEq32 mem src.keyPtr dst.keyPtr = true → dst' = src) ∧
      (auth' = src ∨ auth' = mint ∨ auth' = dst ∨ auth' = auth) ∧
      memEq32 mem auth'.keyPtr auth.keyPtr = true ∧
      resolveDefaultCpiInfos mem inv = some [src, mint, dst', auth'] := by
  obtain ⟨mint', dst', auth', hMintMem, hDstMem, hAuthMem, _, hDstKey, hAuthKey, hRes⟩ :=
    resolveDefaultCpiInfos_metas4_any mem inv src mint dst auth [] hInfos hMLen hMPtr
      (by rw [hM0]; exact memEq32_self mem src.keyPtr)
      (by rw [hM1]; exact memEq32_self mem mint.keyPtr)
      (by rw [hM2]; exact memEq32_self mem dst.keyPtr)
      (by rw [hM3]; exact memEq32_self mem auth.keyPtr)
  rcases defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint' dst' auth' []
      hProg hLen hOp hRes hOk with
    ⟨_, _, _, _, _, _, hSrcSz, hDstSz, hMintSz, _⟩
  have hMintEq : mint' = mint := by
    rcases hMintMem with hEq | hEq
    · rw [hEq] at hMintSz
      rw [hSrcSz] at hMintSz
      cases hMintSz
    · exact hEq
  rw [hMintEq] at hRes hMintSz
  have hDstOr : dst' = src ∨ dst' = dst := by
    rcases hDstMem with hEq | hEq | hEq
    · exact Or.inl hEq
    · rw [hEq] at hDstSz
      rw [hMintSz] at hDstSz
      cases hDstSz
    · exact Or.inr hEq
  refine ⟨dst', auth', hDstOr, ?_, ?_, hAuthMem, hAuthKey, hRes⟩
  · intro hNe
    rcases hDstOr with hEq | hEq
    · rw [hEq] at hDstKey
      rw [hDstKey] at hNe
      cases hNe
    · exact hEq
  · intro hEq
    rcases hDstOr with hEqD | hEqD
    · exact hEqD
    · rw [hEqD] at hRes
      have hRes2 : resolveDefaultCpiInfos mem inv = some [src, mint, src, auth'] := by
        unfold resolveDefaultCpiInfos at hRes ⊢
        have hCond : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
          simp [hMLen, hMPtr]
        have h4 : (4 : UInt64).toNat = 4 := rfl
        rw [hCond, hMLen, h4, hInfos] at hRes ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, decodeCpiMetas, resolveCpiMetaInfos] at hRes ⊢
        have hS2 : memEq32 mem src.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16)) = true := by
          rw [hM2]
          exact hEq
        have hS0 : memEq32 mem src.keyPtr (memReadU64 mem inv.metasPtr) = true := by
          rw [hM0]
          exact memEq32_self mem src.keyPtr
        have hFind0 : [src, mint, dst, auth].find?
            (fun info => memEq32 mem info.keyPtr (memReadU64 mem inv.metasPtr)) = some src := by
          rw [List.find?_cons, hS0]
        have hFind2 : [src, mint, dst, auth].find?
            (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16))) = some src := by
          rw [List.find?_cons, hS2]
        rw [hFind0, hFind2] at hRes ⊢
        have hF1 : ∃ r1, [src, mint, dst, auth].find?
            (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16))) = some r1 := by
          cases hf : [src, mint, dst, auth].find?
              (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16))) with
          | some r1 => exact ⟨r1, rfl⟩
          | none =>
            have hNone := List.find?_eq_none.mp hf mint (by simp)
            rw [hM1, memEq32_self] at hNone
            cases hNone (by decide)
        have hF3 : ∃ r3, [src, mint, dst, auth].find?
            (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16 + 16))) = some r3 := by
          cases hf : [src, mint, dst, auth].find?
              (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16 + 16))) with
          | some r3 => exact ⟨r3, rfl⟩
          | none =>
            have hNone := List.find?_eq_none.mp hf auth (by simp)
            rw [hM3, memEq32_self] at hNone
            cases hNone (by decide)
        rcases hF1 with ⟨r1, hF1⟩
        rcases hF3 with ⟨r3, hF3⟩
        simp only [hF1, hF3, Option.some.injEq, List.cons.injEq, true_and, and_true] at hRes ⊢
        exact ⟨hRes.1, hRes.2.2⟩
      rw [hRes2] at hRes
      simp only [Option.some.injEq, List.cons.injEq] at hRes
      exact hEqD.trans hRes.2.2.1.symm

private theorem resolveDefaultCpiInfos_splTransferChecked_dest_active
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth auth' : CpiAccountInfo)
    (hPriv : cpiPrivilegesValid mem inv = true)
    (hInfos : inv.infos = [src, mint, dst, auth])
    (hMLen : inv.metasLen = 4) (hMPtr : inv.metasPtr ≠ 0)
    (hM0 : memReadU64 mem inv.metasPtr = src.keyPtr)
    (hM1 : memReadU64 mem (inv.metasPtr + 16) = mint.keyPtr)
    (hM2 : memReadU64 mem (inv.metasPtr + 16 + 16) = dst.keyPtr)
    (hM3 : memReadU64 mem (inv.metasPtr + 16 + 16 + 16) = auth.keyPtr)
    (hRes : resolveDefaultCpiInfos mem inv = some [src, mint, dst, auth'])
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hMintSz : mint.dataLen = 82) (hDstSz : dst.dataLen = 165)
    (hWrt : cpiMetaAllowsWrite mem inv dst = true) :
    dst ∈ cpiActiveInfos mem inv := by
  have hMintNeDst : memEq32 mem mint.keyPtr dst.keyPtr = false := by
    cases hm : memEq32 mem mint.keyPtr dst.keyPtr
    · rfl
    · exfalso
      have hRes' := hRes
      unfold resolveDefaultCpiInfos at hRes'
      have hCond : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
        simp [hMLen, hMPtr]
      have h4 : (4 : UInt64).toNat = 4 := rfl
      rw [hCond, hMLen, h4, hInfos] at hRes'
      simp only [Bool.false_eq_true, ↓reduceIte, decodeCpiMetas, resolveCpiMetaInfos,
        hM0, hM1, hM2, hM3] at hRes'
      have hFind0 : [src, mint, dst, auth].find?
          (fun info => memEq32 mem info.keyPtr src.keyPtr) = some src := by
        rw [List.find?_cons, memEq32_self]
      have hFind2 : [src, mint, dst, auth].find?
          (fun info => memEq32 mem info.keyPtr dst.keyPtr) = some mint := by
        rw [List.find?_cons, hNotSelf, List.find?_cons, hm]
      rw [hFind0, hFind2] at hRes'
      have hF1 : ∃ r1, [src, mint, dst, auth].find?
          (fun info => memEq32 mem info.keyPtr mint.keyPtr) = some r1 := by
        cases hf : [src, mint, dst, auth].find?
            (fun info => memEq32 mem info.keyPtr mint.keyPtr) with
        | some r1 => exact ⟨r1, rfl⟩
        | none =>
          have hNone := List.find?_eq_none.mp hf mint (by simp)
          rw [memEq32_self] at hNone
          cases hNone (by decide)
      have hF3 : ∃ r3, [src, mint, dst, auth].find?
          (fun info => memEq32 mem info.keyPtr auth.keyPtr) = some r3 := by
        cases hf : [src, mint, dst, auth].find?
            (fun info => memEq32 mem info.keyPtr auth.keyPtr) with
        | some r3 => exact ⟨r3, rfl⟩
        | none =>
          have hNone := List.find?_eq_none.mp hf auth (by simp)
          rw [memEq32_self] at hNone
          cases hNone (by decide)
      rcases hF1 with ⟨r1, hf1⟩
      rcases hF3 with ⟨r3, hf3⟩
      rw [hf1, hf3] at hRes'
      simp only [Option.some.injEq, List.cons.injEq] at hRes'
      have hEqDM : mint = dst := hRes'.2.2.1
      rw [hEqDM, hDstSz] at hMintSz
      cases hMintSz
  refine mem_cpiActiveInfos_of_writable_find? mem inv dst hPriv hWrt ?_
  rw [hInfos, List.find?_cons, hNotSelf, List.find?_cons, hMintNeDst, List.find?_cons,
    memEq32_self]

theorem mirrorExecTransferChecked_base_of_model
    {hCpi : VerifyCpiHandler}
    (hModel : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 12 → hCpi mem inv = defaultCpiHandler mem inv)
    {tokProg source mint dest authority : AccountView} {accs4Ptr signersPtr : Ptr}
    {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 344 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc0 : s0.readU64 accs4Ptr = source) (hAcc1 : s0.readU64 (accs4Ptr + 8) = mint)
    (hAcc2 : s0.readU64 (accs4Ptr + 16) = dest) (hAcc3 : s0.readU64 (accs4Ptr + 24) = authority)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 88 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 < 2 ^ 64)
    (hOk : mirrorExecTransferChecked tokProg accs4Ptr amount decimals signersPtr s0 = .ok () sPost) :
    let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
    let b := s0.stackSp - 344
    ∃ sPrep sI0 sI2 : SvmState, ∃ proposedMem : UInt64 → UInt8,
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sI0.mem x = s0.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sI2.mem x = s0.mem x) ∧
      (∀ x : UInt64, ¬ inSpanNat b 344 x → sPrep.mem x = s0.mem x) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
      sPrep.stackSp = b ∧ sPrep.cpiHandler = hCpi ∧ sPrep.callerProgramId = s0.callerProgramId ∧
      sPrep.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sPrep.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧
      sPost.stackSp = b ∧ sPost.cpiHandler = s0.cpiHandler ∧
      sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
      let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 signersPtr signersLen sPrep.callerProgramId
        sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot sPrep.epochStartTimestamp
        sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp sPrep.rent
        sPrep.callerSlotOrigDataLens
      inv.progKeyPtr = AccountView.keyPtr tokProg ∧ inv.dataPtr = b + 328 ∧ inv.dataLen = 10 ∧
      sPrep.mem (b + 328) = 12 ∧ memReadU64 sPrep.mem (b + 328 + 1) = amount ∧
      inv.infos = [tcInfo s0 (b + 104) source, tcInfo sI0 (b + 160) mint, tcInfo s0 (b + 216) dest, tcInfo sI2 (b + 272) authority] ∧
      (inv.metasPtr = b + 40 ∧ inv.metasLen = 4 ∧ inv.metasPtr ≠ 0 ∧
        memReadU64 sPrep.mem (b + 40) = AccountView.keyPtr source ∧
        memReadU64 sPrep.mem (b + 40 + 16) = AccountView.keyPtr mint ∧
        memReadU64 sPrep.mem (b + 40 + 16 + 16) = AccountView.keyPtr dest ∧
        memReadU64 sPrep.mem (b + 40 + 16 + 16 + 16) = AccountView.keyPtr authority) ∧
      isSplTokenV1Inv sPrep.mem inv ∧ cpiPrivilegesValid sPrep.mem inv = true ∧
      defaultCpiHandler sPrep.mem inv = (0, proposedMem) ∧
      (∀ a : UInt64, sPost.mem a =
        if cpiAddrWritable sPrep.mem proposedMem inv a (cpiModeOf sPrep inv) then
          proposedMem a
        else if cpiClears sPrep inv a then 0 else sPrep.mem a) := by
  unfold mirrorExecTransferChecked at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v0, sL0, hL0, hOk⟩; obtain ⟨rfl, hsL0⟩ := loadU64_ok_elim hL0; rw [hsL0] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v1, sL1, hL1, hOk⟩; obtain ⟨rfl, hsL1⟩ := loadU64_ok_elim hL1; rw [hsL1] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v2, sL2, hL2, hOk⟩; obtain ⟨rfl, hsL2⟩ := loadU64_ok_elim hL2; rw [hsL2] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v3, sL3, hL3, hOk⟩; obtain ⟨rfl, hsL3⟩ := loadU64_ok_elim hL3; rw [hsL3] at hOk
  rw [u64_add_0, hAcc0, hAcc1, hAcc2, hAcc3] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, s1, hAlloc, hOk⟩
  have ⟨hBufEq, hBufHi, hs1Eq⟩ := stackAlloc_ok (n := 344) (by decide) (by have : (344 : UInt64).toNat = 344 := rfl; omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩; have hsD0 := storeU8_ok_elim hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hOk⟩; have hsD1 := storeU64_ok_elim hD1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD2, hD2, hOk⟩; have hsD2 := storeU8_ok_elim hD2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM0, hM0, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM2, hM2, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM3, hM3, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI0, hI0, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI2, hI2, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI3, hI3, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, sPost', hSys, hReq⟩
  rcases require_ok_elim hReq with ⟨hRc0, hEqPost⟩; subst hEqPost; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
    show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
  have hBufNW : b.toNat + 344 ≤ STACK_MEM_HI.toNat := by have : (344 : UInt64).toNat = 344 := rfl; omega
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hP : ∀ c : UInt64, c.toNat ≤ 344 → (b + c).toNat = b.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have h328 := ptr_add (b := b) 328 328 (by omega)
  have h329 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [ptr_add 1 1 (by omega), h328]
  have h337 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [ptr_add 9 9 (by omega), h328]
  have hWData : ∀ x, ¬ inSpanNat (b + 328) 10 x → sD2.mem x = s0.mem x := fun x hx => by
    rw [hsD2, hsD1, hsD0, hs1Eq, u64_add_0,
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h, h337]; omega, by rw [h, h337]; omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩),
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h]; omega, by rw [h]; omega⟩)]
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [ptr_add 40 40 (by omega)]; omega) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [ptr_add 56 56 (by omega)]; omega) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [ptr_add 72 72 (by omega)]; omega) hM2
  have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [ptr_add 88 88 (by omega)]; omega) hM3
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by rw [ptr_add 104 104 (by omega)]; omega) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by rw [ptr_add 160 160 (by omega)]; omega) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (by rw [ptr_add 216 216 (by omega)]; omega) hI2
  have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (by rw [ptr_add 272 272 (by omega)]; omega) hI3
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 → ¬ inSpanNat b 344 x → ¬ inSpanNat (b + c) len x :=
    fun c len x hcl hx hin => hx ⟨by have := hin.1; rw [hP c (by omega)] at this; omega, by have := hin.2; rw [hP c (by omega)] at this; omega⟩
  have hPrepOut : ∀ x, ¬ inSpanNat b 344 x → sPrep.mem x = s0.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx), hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx), hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx), hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx), hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
  have hAboveEq := stack_preserves_above_accLo hBufNW hPrepOut
  have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
      (∀ x, ¬ inSpanNat (b + c) len x → st2.mem x = st1.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = s0.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = s0.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
    rw [h1 x fun hin => by unfold inSpanNat at hin; rw [hP c (by omega)] at hin; omega]; exact h2 x hx
  have hAbvM3 := hStepAbv _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2 (hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
    (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2 (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 (stack_preserves_above_accLo (by omega) hWData))))
  have hAbvI0 := hStepAbv _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM3
  have hAbvI1 := hStepAbv _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
  have hAbvI2 := hStepAbv _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAbvI1
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 → c2.toNat + l2 ≤ 344 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) → ∀ x, inSpanNat (b + c1) l1 x → ¬ inSpanNat (b + c2) l2 x :=
    fun c1 l1 c2 l2 h1 h2 hd x hx hin => by unfold inSpanNat at hx hin; rw [hP c1 (by omega)] at hx; rw [hP c2 (by omega)] at hin; omega
  have hDataEq : ∀ x, inSpanNat (b + 328) 10 x → sPrep.mem x = sD2.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
  have hOp12 : sPrep.mem (b + 328) = 12 := by
    rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hsD2, hsD1, hsD0, u64_add_0,
        mem_writeU8_ne _ _ _ _ (fun h => by have := congrArg UInt64.toNat h; omega),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by unfold inSpan at hin; omega), mem_writeU8_same]
  have hAmt : memReadU64 sPrep.mem (b + 328 + 1) = amount := by
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      rw [hDataEq x ⟨by omega, by omega⟩, hsD2, mem_writeU8_ne _ _ x _ (fun h => by subst h; omega)]),
      hsD1, SvmState.readU64_writeU64_same]
  have hRS0 := accHeader_eq_of_above hSrcLo (by omega) hAbvM3
  have hRS2 := accHeader_eq_of_above hDstLo (by omega) hAbvI1
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := s0) (ptr := b + 104) (acc := source) (by rw [ptr_add 104 104 (by omega)]; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [ptr_add 104 104 (by omega)] at hx; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
    (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
  have hInfo1 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI1) (s0 := sI0) (ptr := b + 160) (acc := mint) (by rw [ptr_add 160 160 (by omega)]; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [ptr_add 160 160 (by omega)] at hx; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 216 51 (by decide) (by decide) (by decide) x hx)])
    hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.1
    hS_I1.2.2.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.2.2.1
  have hInfo2 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI2) (s0 := s0) (ptr := b + 216) (acc := dest) (by rw [ptr_add 216 216 (by omega)]; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [ptr_add 216 216 (by omega)] at hx; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
    hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.1
    (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1) (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2)
  have hInfo3 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI3) (s0 := sI2) (ptr := b + 272) (acc := authority) (by rw [ptr_add 272 272 (by omega)]; omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [ptr_add 272 272 (by omega)] at hx; omega))
    hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.1
    hS_I3.2.2.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hPrivValid, proposedMem, hHandCall, hSpPost, hHandPost, hCallerPost, hSlotPost, hMemPost, _, _⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep sPost hSys
  have hPrepSp : sPrep.stackSp = b := by rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hsD2, hsD1, hsD0, hs1Eq]; rfl
  have hPrepHand : sPrep.cpiHandler = hCpi := by rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1, hsD2, hsD1, hsD0, hs1Eq]; exact hHand
  have hPrepCaller : sPrep.callerProgramId = s0.callerProgramId := by rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1, hsD2, hsD1, hsD0, hs1Eq]; rfl
  have hPrepSlot : sPrep.slot = s0.slot := by
    rw [writeInstruction_slot hIx, writeAccountInfo_slot hI3, writeAccountInfo_slot hI2,
        writeAccountInfo_slot hI1, writeAccountInfo_slot hI0, writeMeta_slot hM3,
        writeMeta_slot hM2, writeMeta_slot hM1, writeMeta_slot hM0, hsD2, hsD1, hsD0, hs1Eq]
    rfl
  have hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := by
    rw [writeInstruction_callerSlotPrivileges hIx, writeAccountInfo_callerSlotPrivileges hI3,
        writeAccountInfo_callerSlotPrivileges hI2, writeAccountInfo_callerSlotPrivileges hI1,
        writeAccountInfo_callerSlotPrivileges hI0, writeMeta_callerSlotPrivileges hM3,
        writeMeta_callerSlotPrivileges hM2, writeMeta_callerSlotPrivileges hM1,
        writeMeta_callerSlotPrivileges hM0, hsD2, hsD1, hsD0, hs1Eq]
    rfl
  have hPrepOrig : sPrep.callerSlotOrigDataLens = s0.callerSlotOrigDataLens := by
    rw [writeInstruction_callerSlotOrigDataLens hIx, writeAccountInfo_callerSlotOrigDataLens hI3,
        writeAccountInfo_callerSlotOrigDataLens hI2, writeAccountInfo_callerSlotOrigDataLens hI1,
        writeAccountInfo_callerSlotOrigDataLens hI0, writeMeta_callerSlotOrigDataLens hM3,
        writeMeta_callerSlotOrigDataLens hM2, writeMeta_callerSlotOrigDataLens hM1,
        writeMeta_callerSlotOrigDataLens hM0, hsD2, hsD1, hsD0, hs1Eq]
    rfl
  let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := hS_Ix.2.2.2.2.1
  have hInvMPtr : inv.metasPtr = b + 40 := hS_Ix.2.2.2.2.2.1
  have hInvMLen : inv.metasLen = 4 := hS_Ix.2.2.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 328 := hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 10 := hS_Ix.2.2.2.2.2.2.2.2.1
  have hMPtrNe0 : inv.metasPtr ≠ 0 := by
    rw [hInvMPtr]
    intro h0
    have h40 := congrArg UInt64.toNat h0
    rw [hP 40 (by decide)] at h40
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h0n : (0 : UInt64).toNat = 0 := rfl
    omega
  have hMetaSpan : ∀ c : UInt64, c.toNat + 8 ≤ 344 →
      ∀ x, inSpan (b + c) 8 x → inSpanNat (b + c) 10 x := fun c hc x hx => by
    unfold inSpan at hx
    unfold inSpanNat
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact ⟨hx.1, by omega⟩
  have hMetaRead0 : memReadU64 sPrep.mem (b + 40) = AccountView.keyPtr source := by
    rw [memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM0)
      (by rw [hP 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega)
      fun x hx => ?_).trans hS_M0.2.2.2.2.1
    have hx10 := hMetaSpan 40 (by decide) x hx
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hx10 hin
          rw [hP 40 (by decide)] at hx10
          have : (40 : UInt64).toNat = 40 := rfl
          omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 272 51 (by decide) (by decide) (by decide) x hx10),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 216 51 (by decide) (by decide) (by decide) x hx10),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 160 51 (by decide) (by decide) (by decide) x hx10),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 104 51 (by decide) (by decide) (by decide) x hx10),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 40 10 88 10 (by decide) (by decide) (by decide) x hx10),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 40 10 72 10 (by decide) (by decide) (by decide) x hx10),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 40 10 56 10 (by decide) (by decide) (by decide) x hx10)]
  have hMetaRead1 : memReadU64 sPrep.mem (b + 40 + 16) = AccountView.keyPtr mint := by
    rw [show b + 40 + 16 = b + 56 by rw [u64_add_assoc]; rfl, memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM1)
      (by rw [hP 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega)
      fun x hx => ?_).trans hS_M1.2.2.2.2.1
    have hx10 := hMetaSpan 56 (by decide) x hx
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hx10 hin
          rw [hP 56 (by decide)] at hx10
          have : (56 : UInt64).toNat = 56 := rfl
          omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 272 51 (by decide) (by decide) (by decide) x hx10),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 216 51 (by decide) (by decide) (by decide) x hx10),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 160 51 (by decide) (by decide) (by decide) x hx10),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 104 51 (by decide) (by decide) (by decide) x hx10),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 56 10 88 10 (by decide) (by decide) (by decide) x hx10),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 56 10 72 10 (by decide) (by decide) (by decide) x hx10)]
  have hMetaRead2 : memReadU64 sPrep.mem (b + 40 + 16 + 16) = AccountView.keyPtr dest := by
    rw [show b + 40 + 16 + 16 = b + 72 by simp only [u64_add_assoc]; rfl, memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM2)
      (by rw [hP 72 (by decide)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
      fun x hx => ?_).trans hS_M2.2.2.2.2.1
    have hx10 := hMetaSpan 72 (by decide) x hx
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hx10 hin
          rw [hP 72 (by decide)] at hx10
          have : (72 : UInt64).toNat = 72 := rfl
          omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 272 51 (by decide) (by decide) (by decide) x hx10),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 216 51 (by decide) (by decide) (by decide) x hx10),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 160 51 (by decide) (by decide) (by decide) x hx10),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 104 51 (by decide) (by decide) (by decide) x hx10),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 72 10 88 10 (by decide) (by decide) (by decide) x hx10)]
  have hMetaRead3 : memReadU64 sPrep.mem (b + 40 + 16 + 16 + 16) = AccountView.keyPtr authority := by
    rw [show b + 40 + 16 + 16 + 16 = b + 88 by simp only [u64_add_assoc]; rfl, memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM3)
      (by rw [hP 88 (by decide)]; have : (88 : UInt64).toNat = 88 := rfl; omega)
      fun x hx => ?_).trans hS_M3.2.2.2.2.1
    have hx10 := hMetaSpan 88 (by decide) x hx
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hx10 hin
          rw [hP 88 (by decide)] at hx10
          have : (88 : UInt64).toNat = 88 := rfl
          omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 10 272 51 (by decide) (by decide) (by decide) x hx10),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 10 216 51 (by decide) (by decide) (by decide) x hx10),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 10 160 51 (by decide) (by decide) (by decide) x hx10),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 10 104 51 (by decide) (by decide) (by decide) x hx10)]
  have hInvInfos : inv.infos = [tcInfo s0 (b + 104) source, tcInfo sI0 (b + 160) mint, tcInfo s0 (b + 216) dest, tcInfo sI2 (b + 272) authority] := by
    show decodeCpiInfos sPrep.mem (b + 104) 4 = _
    unfold decodeCpiInfos; rw [hInfo0, show b + 104 + 56 = b + 160 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo1, show b + 160 + 56 = b + 216 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo2, show b + 216 + 56 = b + 272 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo3]; rfl
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, hInvProg]
    have := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    exact (pk_eq_abv _ (by omega) (by omega) hAboveEq).trans hTokId
  have hDefOk : defaultCpiHandler sPrep.mem inv = (0, proposedMem) := by
    rw [hPrepHand] at hHandCall
    exact (hModel sPrep.mem inv hProgSpl (hInvDP ▸ hOp12)).symm.trans hHandCall
  subst hBufEq
  exact ⟨sPrep, sI0, sI2, proposedMem, hAbvI0, hAbvI2, hPrepOut, hAboveEq, hPrepSp, hPrepHand, hPrepCaller,
    hPrepPriv, hPrepOrig, hSpPost.trans hPrepSp, hHandPost.trans (hPrepHand.trans hHand.symm), hCallerPost.trans hPrepCaller,
    hSlotPost.trans hPrepSlot, hInvProg, hInvDP, hInvDL, hOp12, hAmt, hInvInfos,
    ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMetaRead0, hMetaRead1, hMetaRead2, hMetaRead3⟩,
    hProgSpl, hPrivValid, hDefOk, hMemPost⟩

/-- `mirrorExecTransferChecked_base_of_model` for a CPI handler that satisfies `CpiPolicyAgave`. -/
theorem mirrorExecTransferChecked_base
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest authority : AccountView} {accs4Ptr signersPtr : Ptr}
    {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 344 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc0 : s0.readU64 accs4Ptr = source) (hAcc1 : s0.readU64 (accs4Ptr + 8) = mint)
    (hAcc2 : s0.readU64 (accs4Ptr + 16) = dest) (hAcc3 : s0.readU64 (accs4Ptr + 24) = authority)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 88 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 < 2 ^ 64)
    (hOk : mirrorExecTransferChecked tokProg accs4Ptr amount decimals signersPtr s0 = .ok () sPost) :
    let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
    let b := s0.stackSp - 344
    ∃ sPrep sI0 sI2 : SvmState, ∃ proposedMem : UInt64 → UInt8,
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sI0.mem x = s0.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sI2.mem x = s0.mem x) ∧
      (∀ x : UInt64, ¬ inSpanNat b 344 x → sPrep.mem x = s0.mem x) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
      sPrep.stackSp = b ∧ sPrep.cpiHandler = hCpi ∧ sPrep.callerProgramId = s0.callerProgramId ∧
      sPrep.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sPrep.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧
      sPost.stackSp = b ∧ sPost.cpiHandler = s0.cpiHandler ∧
      sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
      let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 signersPtr signersLen sPrep.callerProgramId
        sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot sPrep.epochStartTimestamp
        sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp sPrep.rent
        sPrep.callerSlotOrigDataLens
      inv.progKeyPtr = AccountView.keyPtr tokProg ∧ inv.dataPtr = b + 328 ∧ inv.dataLen = 10 ∧
      sPrep.mem (b + 328) = 12 ∧ memReadU64 sPrep.mem (b + 328 + 1) = amount ∧
      inv.infos = [tcInfo s0 (b + 104) source, tcInfo sI0 (b + 160) mint, tcInfo s0 (b + 216) dest, tcInfo sI2
          (b + 272) authority] ∧
      (inv.metasPtr = b + 40 ∧ inv.metasLen = 4 ∧ inv.metasPtr ≠ 0 ∧
        memReadU64 sPrep.mem (b + 40) = AccountView.keyPtr source ∧
        memReadU64 sPrep.mem (b + 40 + 16) = AccountView.keyPtr mint ∧
        memReadU64 sPrep.mem (b + 40 + 16 + 16) = AccountView.keyPtr dest ∧
        memReadU64 sPrep.mem (b + 40 + 16 + 16 + 16) = AccountView.keyPtr authority) ∧
      isSplTokenV1Inv sPrep.mem inv ∧ cpiPrivilegesValid sPrep.mem inv = true ∧
      defaultCpiHandler sPrep.mem inv = (0, proposedMem) ∧
      (∀ a : UInt64, sPost.mem a =
        if cpiAddrWritable sPrep.mem proposedMem inv a (cpiModeOf sPrep inv) then
          proposedMem a
        else if cpiClears sPrep inv a then 0 else sPrep.mem a) :=
  mirrorExecTransferChecked_base_of_model (fun mem inv token _ => hPol.1 mem inv (Or.inl token))
    hHand hSpLo hSpHi hAcc0 hAcc1 hAcc2 hAcc3 hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hOk

private theorem cpiSignedBySeeds_congr_keyPtr (mem : UInt64 → UInt8) (progId : List UInt8)
    (k1 k2 seedsPtr seedsLen : UInt64) (hEq : memEq32 mem k1 k2 = true) :
    cpiSignedBySeeds mem progId k1 seedsPtr seedsLen =
      cpiSignedBySeeds mem progId k2 seedsPtr seedsLen := by
  have hBytes : memReadBytes mem k1 32 = memReadBytes mem k2 32 := by
    have hPub : readPubkey { SvmState.empty with mem := mem } k1 =
        readPubkey { SvmState.empty with mem := mem } k2 :=
      (memEq32_iff_readPubkey { SvmState.empty with mem := mem } k1 k2).mp hEq
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem]
    exact congrArg pubkeyToBytes hPub
  unfold cpiSignedBySeeds
  split
  · rfl
  · generalize seedsLen.toNat = n
    generalize seedsPtr = p
    induction n generalizing p with
    | zero => rfl
    | succ k ih =>
      unfold cpiSignedBySeedsLoop
      simp only [hBytes, ih]

private theorem tokenBytes_writable {s0 sPrep : SvmState} {inv : CpiInvocation} {proposedMem : UInt64 → UInt8}
    (ip : UInt64) (acc : AccountView) (idx : Nat) (active : tcInfo s0 ip acc ∈ cpiActiveInfos sPrep.mem inv)
    (writable : cpiCalleeIsWritable sPrep.mem inv idx (tcInfo s0 ip acc) = true)
    (own : memEq32 sPrep.mem (AccountView.ownerPtr acc) inv.progKeyPtr = true)
    (size : s0.readU64 (acc + ABI.accDataLenOffset) = 165) (fits : acc.toNat + 253 + 10240 < 2 ^ 64)
    (x : UInt64) (inside : TokenAccountBytes acc x) :
    cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true := by
  have allowed := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv idx _ writable
  have within (p : UInt64) (n : UInt64) (lo : p.toNat ≤ x.toNat) (hi : x.toNat < p.toNat + n.toNat) : x - p < n := by
    rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap lo]
    omega
  refine cpiAddrWritable_mono_mode _ _ _ _ _ ?_
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have at40 : (AccountView.ownerPtr acc).toNat = acc.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
  have at80 : (acc + ABI.accLamportsOffset + 8).toNat = acc.toNat + 80 := by
    rw [u64_add_assoc]
    exact ptr_add ABI.accDataLenOffset 80 (by omega)
  have at88 : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  obtain ⟨lo, hi⟩ := inside
  by_cases owner : x.toNat < acc.toNat + 72
  · exact cpiAddrWritable_of_owned_owner _ _ inv _ x active allowed own (within _ 32 (by dsimp only [tcInfo]; omega)
      (by dsimp only [tcInfo]; omega))
  have at72 : (acc + ABI.accLamportsOffset).toNat = acc.toNat + 72 := ptr_add ABI.accLamportsOffset 72 (by omega)
  by_cases lamports : x.toNat < acc.toNat + 80
  · exact cpiAddrWritable_of_owned_lamports _ _ inv _ x active allowed own (within _ 8 (by dsimp only [tcInfo]; omega)
      (by dsimp only [tcInfo]; omega))
  by_cases header : x.toNat < acc.toNat + 88
  · exact cpiAddrWritable_of_owned_len _ _ inv _ x active allowed own (within _ 8 (by dsimp only [tcInfo]; omega)
      (by dsimp only [tcInfo]; omega))
  · refine cpiAddrWritable_of_owned_data _ _ inv _ x active allowed own ?_ ?_ ?_
    all_goals dsimp only [tcInfo]
    · rw [size]; decide
    · rw [size]; decide
    · rw [size]
      exact within _ 165 (by omega) (by omega)

private theorem cpiClears_false_of_transfer {s0 sPrep : SvmState} {inv : CpiInvocation}
    {source mint dest authority : AccountView} {p1 p2 p3 p4 : UInt64}
    (same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x)
    (pid : inv.callerProgramId = s0.callerProgramId)
    (orig : sPrep.callerSlotOrigDataLens = s0.callerSlotOrigDataLens)
    (infos : inv.infos = [tcInfo s0 p1 source, tcInfo s0 p2 mint, tcInfo s0 p3 dest, tcInfo s0 p4 authority])
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 88 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    {x : UInt64} (clear : BehindData s0 [source, mint, dest, authority] x = false) :
    cpiClears sPrep inv x = false := by
  refine cpiClears_false_of_behindData same pid orig (fun info member => ?_) (fun acc listed => ?_) clear
  · rw [infos] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨source, by simp, rfl, rfl, rfl, rfl⟩
    · exact ⟨mint, by simp, rfl, rfl, rfl, rfl⟩
    · exact ⟨dest, by simp, rfl, rfl, rfl, rfl⟩
    · exact ⟨authority, by simp, rfl, rfl, rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

private theorem mirrorExecTransferChecked_ok_core
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest authority : AccountView} {accs4Ptr signersPtr : Ptr}
    {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 344 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc0 : s0.readU64 accs4Ptr = source) (hAcc1 : s0.readU64 (accs4Ptr + 8) = mint)
    (hAcc2 : s0.readU64 (accs4Ptr + 16) = dest) (hAcc3 : s0.readU64 (accs4Ptr + 24) = authority)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hDel0 : s0.readU32 (AccountView.dataPtr source + 72) = 0)
    (hNonNat : s0.readU32 (AccountView.dataPtr source + 109) = 0)
    (hExec : mirrorExecTransferChecked tokProg accs4Ptr amount decimals signersPtr s0 = .ok () sPost) :
    let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
    let buf := s0.stackSp - 344
    sPost.stackSp = buf ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    splOwner sPost source = accKey s0 authority ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 72) = 0 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = 0 ∧ sPost.readU32 (AccountView.dataPtr dest + 109) = 0 ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    ((∃ a ∈ [source, mint, dest, authority],
        accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true) ∨
      ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat buf 344 x → sPrep.mem x = s0.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr authority) signersPtr signersLen = true) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprint source dest x →
      TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) := by
  obtain ⟨sPrep, sI0, sI2, proposedMem, hAbvI0, hAbvI2, hPrepOut, hAboveEq, hPrepSp, hPrepHand, hPrepCaller,
    hPrepPriv, hPrepOrig, hSpPost, hHandPost, hCallerPost, _, hInvProg, hInvDP, hInvDL, hOp12, hAmt, hInvInfos,
    ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMR0, hMR1, hMR2, hMR3⟩,
    hProgSpl, hPrivValid, hDefOk, hMemPost⟩ :=
    mirrorExecTransferChecked_base hPol hHand hSpLo hSpHi hAcc0 hAcc1 hAcc2 hAcc3 hTokLo (by omega) hTokId
      hSrcLo (by omega) hDstLo (by omega) hExec
  have hRS1 := accHeader_eq_of_above hMintLo (by omega) hAbvI0
  have hRS3 := accHeader_eq_of_above hAuthLo (by omega) hAbvI2
  dsimp only [tcInfo] at hInvInfos
  rw [hRS1.1, hRS1.2.1, hRS1.2.2, hRS3.1, hRS3.2.1, hRS3.2.2] at hInvInfos
  let b := s0.stackSp - 344
  have hBufEq : s0.stackSp - 344 = b := rfl
  let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  have hSrcD := dataPtr_toNat_of_lt (a := source) (by omega); have hDstD := dataPtr_toNat_of_lt (a := dest) (by omega)
  have hS64 : (AccountView.dataPtr source + 64).toNat = source.toNat + 152 := by rw [ptr_add 64 64 (by omega), hSrcD]
  have hD64 : (AccountView.dataPtr dest + 64).toNat = dest.toNat + 152 := by rw [ptr_add 64 64 (by omega), hDstD]
  have hSlotDisjNat : source.toNat + 253 ≤ dest.toNat ∨ dest.toNat + 253 ≤ source.toNat := by
    unfold spansDisjoint at hSlotsDisj; have : (253 : UInt64).toNat = 253 := rfl; omega
  have hDisj : spansDisjoint (AccountView.dataPtr source + 64) 65 (AccountView.dataPtr dest + 64) 8 := by
    unfold spansDisjoint; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hS72 : (AccountView.dataPtr source + 72).toNat = source.toNat + 160 := by rw [ptr_add 72 72 (by omega), hSrcD]
  have hS109 : (AccountView.dataPtr source + 109).toNat = source.toNat + 197 := by rw [ptr_add 109 109 (by omega), hSrcD]
  have hDel0P : memReadU32 sPrep.mem (AccountView.dataPtr source + 72) = 0 := (u32_eq_abv _ (by omega) (by omega) hAboveEq).trans hDel0
  have hNonNatP : memReadU32 sPrep.mem (AccountView.dataPtr source + 109) = 0 := (u32_eq_abv _ (by omega) (by omega) hAboveEq).trans hNonNat
  have hNotSelf : memEq32 sPrep.mem (AccountView.keyPtr source) (AccountView.keyPtr dest) = false := by
    cases heq : memEq32 sPrep.mem (AccountView.keyPtr source) (AccountView.keyPtr dest)
    · rfl
    · exfalso
      apply hDistinct
      have hEqP : accKey sPrep source = accKey sPrep dest := (memEq32_iff_readPubkey sPrep _ _).mp heq
      rw [key_eq_abv source hSrcLo (by omega) hAboveEq, key_eq_abv dest hDstLo (by omega) hAboveEq] at hEqP
      exact hEqP
  obtain ⟨dst', auth', _, hDstEq, _, hAuthMem, hAuthKey, hInvRes⟩ :=
    resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem proposedMem inv _ _ _ _
      hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvInfos
      hInvMLen hMPtrNe0 (by rw [hInvMPtr]; exact hMR0) (by rw [hInvMPtr]; exact hMR1)
      (by rw [hInvMPtr]; exact hMR2) (by rw [hInvMPtr]; exact hMR3) hDefOk
  have hDstEq' : dst' = tcInfo s0 (b + 216) dest := hDstEq hNotSelf
  subst hDstEq'
  have hTC := defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem inv _ _ _ auth' []
    hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvRes hDefOk
  rcases hTC with ⟨hW0, hW2, hS3, hSrcOwn, _, hDstOwn, hSrcSz, hDstSz, hMintSz,
    _, _, hSrcSt, hDstSt, hSrcMint, hSrcDstMint, hBalLe, _, hTCMain⟩
  have hDF := defaultCpiHandler_splTransferChecked_delZero_frame sPrep.mem proposedMem inv _ _ _ auth' []
    hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvRes hDefOk hDel0P hNonNatP (by dsimp only; omega) (by dsimp only; omega)
  have hGF := defaultCpiHandler_splTransferChecked_general_frame sPrep.mem proposedMem inv _ _ _ auth' []
    hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvRes hDefOk (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; rw [ptr_add ABI.accLamportsOffset 72 (by omega)]; omega) (by dsimp only; rw [ptr_add ABI.accLamportsOffset 72 (by omega)]; omega)
  rcases hTCMain hNotSelf hNonNatP hDisj (by dsimp only; omega) (by dsimp only; omega) with ⟨hNoOvP, hSrcBalP, hDstBalP, _⟩
  rw [hInvDP, hAmt] at hBalLe hNoOvP hSrcBalP hDstBalP
  have hClears : ∀ x, BehindData s0 [source, mint, dest, authority] x = false → cpiClears sPrep inv x = false :=
    fun x clear => cpiClears_false_of_transfer hAboveEq hPrepCaller hPrepOrig hInvInfos hSrcLo (by omega) hDstLo
      (by omega) hMintLo (by omega) hAuthLo hAuthNW clear
  have hSame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprint source dest x →
      cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true ∨ cpiClears sPrep inv x = false →
      sPost.mem x = s0.mem x := fun x hx hNotF either => by
    rw [hMemPost x]
    change (if cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true then
      proposedMem x else if cpiClears sPrep inv x then 0 else sPrep.mem x) = _
    by_cases hcw : cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true
    · simp only [hcw, ↓reduceIte]
      rw [hDF.2 x (fun h => hNotF (Or.inl h)) (fun h => hNotF (Or.inr h))]
      exact hAboveEq x hx
    · simp only [hcw, Bool.false_eq_true, ↓reduceIte, either.resolve_left hcw]
      exact hAboveEq x hx
  have hWrtSpan : ∀ (info : CpiAccountInfo) (acc : AccountView) (idx : Nat), info ∈ cpiActiveInfos sPrep.mem inv →
      cpiCalleeIsWritable sPrep.mem inv idx info = true → memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true →
      info.dataPtr = AccountView.dataPtr acc → info.dataLen = 165 → acc.toNat + 253 + 10240 < 2 ^ 64 →
      ∀ x, inSpan (AccountView.dataPtr acc + 64) 8 x → sPost.mem x = proposedMem x := by
    intro info acc idx hMemI hWI hOwnI hDP hDL hNW x hx
    rw [hMemPost x]
    have hIn : x - info.dataPtr < info.dataLen := by
      rw [hDP, hDL]
      unfold inSpan at hx
      have hD := dataPtr_toNat_of_lt (a := acc) (by omega)
      have h64 : (AccountView.dataPtr acc + 64).toNat = acc.toNat + 152 := by rw [ptr_add 64 64 (by omega), hD]
      have : (8 : UInt64).toNat = 8 := rfl
      have : (165 : UInt64).toNat = 165 := rfl
      exact UInt64.lt_iff_toNat_lt.mpr (by
        rw [u64_sub_toNat_noWrap (by omega)]
        omega)
    have hDLDec : info.dataLen = 165 := hDL
    rw [cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_data sPrep.mem proposedMem inv info x hMemI
      (cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv idx info hWI) hOwnI
      (by
        rw [hDLDec]
        decide)
      (by
        rw [hDLDec]
        decide)
      hIn)]
    rfl
  have hSrcBalPre : memReadU64 sPrep.mem (AccountView.dataPtr source + 64) = splBalance s0 source := by
    unfold splBalance SPL_TOKEN_AMOUNT_OFF; exact u64_eq_abv _ (by omega) (by omega) hAboveEq
  have hDstBalPre : memReadU64 sPrep.mem (AccountView.dataPtr dest + 64) = splBalance s0 dest := by
    unfold splBalance SPL_TOKEN_AMOUNT_OFF; exact u64_eq_abv _ (by omega) (by omega) hAboveEq
  rw [hSrcBalPre] at hBalLe; rw [hDstBalPre] at hNoOvP
  have hSrcAct : tcInfo s0 (b + 104) source ∈ cpiActiveInfos sPrep.mem inv :=
    mem_cpiActiveInfos_of_writable_head sPrep.mem inv _ _ hInvInfos hPrivValid
      (cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 _ hW0)
  have hDstAct : tcInfo s0 (b + 216) dest ∈ cpiActiveInfos sPrep.mem inv :=
    resolveDefaultCpiInfos_splTransferChecked_dest_active sPrep.mem inv
      _ _ _ _ auth'
      hPrivValid hInvInfos hInvMLen hMPtrNe0
      (hInvMPtr ▸ hMR0) (hInvMPtr ▸ hMR1)
      (hInvMPtr ▸ hMR2) (hInvMPtr ▸ hMR3)
      hInvRes hNotSelf hMintSz hDstSz
      (cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 2 _ hW2)
  have hSizeSrc : s0.readU64 (source + ABI.accDataLenOffset) = 165 := hSrcSz
  have hSizeDst : s0.readU64 (dest + ABI.accDataLenOffset) = 165 := hDstSz
  have hPostFrame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprint source dest x →
      TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x := fun x hx hNotF keeps => by
    refine hSame x hx hNotF ?_
    rcases keeps with clear | held | held
    · exact .inr (hClears x clear)
    · exact .inl (tokenBytes_writable _ source 0 hSrcAct hW0 hSrcOwn hSizeSrc hSrcNW x held)
    · exact .inl (tokenBytes_writable _ dest 2 hDstAct hW2 hDstOwn hSizeDst hDstNW x held)
  have hEqRange : ∀ p len, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + len ≤ 2 ^ 64 →
      (p.toNat + len ≤ source.toNat + 152 ∨ source.toNat + 160 ≤ p.toNat) →
      (p.toNat + len ≤ dest.toNat + 152 ∨ dest.toNat + 160 ≤ p.toNat) →
      (source.toNat + 40 ≤ p.toNat ∧ p.toNat + len ≤ source.toNat + 72 ∨
        source.toNat + 80 ≤ p.toNat ∧ p.toNat + len ≤ source.toNat + 253 ∨
        dest.toNat + 40 ≤ p.toNat ∧ p.toNat + len ≤ dest.toNat + 72 ∨
        dest.toNat + 80 ≤ p.toNat ∧ p.toNat + len ≤ dest.toNat + 253) →
      ∀ x, inSpanNat p len x → sPost.mem x = s0.mem x := fun p len hLo hNW hd1 hd2 slot x hx => by
    refine hSame x (by unfold inSpanNat at hx; omega) (fun hf => by
      have : (8 : UInt64).toNat = 8 := rfl; unfold inSpanNat at hx; rcases hf with f | f <;> (unfold inSpan at f; omega))
      (.inl ?_)
    unfold inSpanNat at hx
    rcases slot with h | h | h | h
    · exact tokenBytes_writable _ source 0 hSrcAct hW0 hSrcOwn hSizeSrc hSrcNW x (by unfold TokenAccountBytes; omega)
    · exact tokenBytes_writable _ source 0 hSrcAct hW0 hSrcOwn hSizeSrc hSrcNW x (by unfold TokenAccountBytes; omega)
    · exact tokenBytes_writable _ dest 2 hDstAct hW2 hDstOwn hSizeDst hDstNW x (by unfold TokenAccountBytes; omega)
    · exact tokenBytes_writable _ dest 2 hDstAct hW2 hDstOwn hSizeDst hDstNW x (by unfold TokenAccountBytes; omega)
  have hEqPk : ∀ p, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      (p.toNat + 32 ≤ source.toNat + 152 ∨ source.toNat + 160 ≤ p.toNat) →
      (p.toNat + 32 ≤ dest.toNat + 152 ∨ dest.toNat + 160 ≤ p.toNat) →
      (source.toNat + 40 ≤ p.toNat ∧ p.toNat + 32 ≤ source.toNat + 72 ∨
        source.toNat + 80 ≤ p.toNat ∧ p.toNat + 32 ≤ source.toNat + 253 ∨
        dest.toNat + 40 ≤ p.toNat ∧ p.toNat + 32 ≤ dest.toNat + 72 ∨
        dest.toNat + 80 ≤ p.toNat ∧ p.toNat + 32 ≤ dest.toNat + 253) → readPubkey sPost p = readPubkey s0 p :=
    fun p hLo hNW hd1 hd2 slot => readPubkey_eq_of_memEqRange hNW fun x hx =>
      hEqRange p 32 hLo hNW hd1 hd2 slot x (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨hx.1, by omega⟩)
  have hEqU32 : ∀ p, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 →
      (p.toNat + 4 ≤ source.toNat + 152 ∨ source.toNat + 160 ≤ p.toNat) →
      (p.toNat + 4 ≤ dest.toNat + 152 ∨ dest.toNat + 160 ≤ p.toNat) →
      (source.toNat + 40 ≤ p.toNat ∧ p.toNat + 4 ≤ source.toNat + 72 ∨
        source.toNat + 80 ≤ p.toNat ∧ p.toNat + 4 ≤ source.toNat + 253 ∨
        dest.toNat + 40 ≤ p.toNat ∧ p.toNat + 4 ≤ dest.toNat + 72 ∨
        dest.toNat + 80 ≤ p.toNat ∧ p.toNat + 4 ≤ dest.toNat + 253) → sPost.readU32 p = s0.readU32 p :=
    fun p hLo hNW hd1 hd2 slot => readU32_eq_of_memEqRange hNW fun x hx =>
      hEqRange p 4 hLo hNW hd1 hd2 slot x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨hx.1, by omega⟩)
  have hEqU64 : ∀ p, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ source.toNat + 152 ∨ source.toNat + 160 ≤ p.toNat) →
      (p.toNat + 8 ≤ dest.toNat + 152 ∨ dest.toNat + 160 ≤ p.toNat) →
      (source.toNat + 40 ≤ p.toNat ∧ p.toNat + 8 ≤ source.toNat + 72 ∨
        source.toNat + 80 ≤ p.toNat ∧ p.toNat + 8 ≤ source.toNat + 253 ∨
        dest.toNat + 40 ≤ p.toNat ∧ p.toNat + 8 ≤ dest.toNat + 72 ∨
        dest.toNat + 80 ≤ p.toNat ∧ p.toNat + 8 ≤ dest.toNat + 253) → sPost.readU64 p = s0.readU64 p :=
    fun p hLo hNW hd1 hd2 slot => readU64_eq_of_memEqRange hNW fun x hx =>
      hEqRange p 8 hLo hNW hd1 hd2 slot x (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, by omega⟩)
  have hS32 : (AccountView.dataPtr source + 32).toNat = source.toNat + 120 := by rw [ptr_add 32 32 (by omega), hSrcD]
  have hD32 : (AccountView.dataPtr dest + 32).toNat = dest.toNat + 120 := by rw [ptr_add 32 32 (by omega), hDstD]
  have hS108 : (AccountView.dataPtr source + 108).toNat = source.toNat + 196 := by rw [ptr_add 108 108 (by omega), hSrcD]
  have hD108 : (AccountView.dataPtr dest + 108).toNat = dest.toNat + 196 := by rw [ptr_add 108 108 (by omega), hDstD]
  have hD109 : (AccountView.dataPtr dest + 109).toNat = dest.toNat + 197 := by rw [ptr_add 109 109 (by omega), hDstD]
  have hSrcOwnEq : accOwner s0 source = splTokenProgId := by
    have h1 : accOwner sPrep source = accKey sPrep tokProg := by unfold accOwner accKey; rw [← hInvProg]; exact (memEq32_iff_readPubkey sPrep _ _).mp hSrcOwn
    rw [owner_eq_abv source hSrcLo (by omega) hAboveEq, key_eq_abv tokProg hTokLo hTokNW hAboveEq] at h1; exact h1.trans hTokId
  have hDstOwnEq : accOwner s0 dest = splTokenProgId := by
    have h1 : accOwner sPrep dest = accKey sPrep tokProg := by unfold accOwner accKey; rw [← hInvProg]; exact (memEq32_iff_readPubkey sPrep _ _).mp hDstOwn
    rw [owner_eq_abv dest hDstLo (by omega) hAboveEq, key_eq_abv tokProg hTokLo hTokNW hAboveEq] at h1; exact h1.trans hTokId
  have hSrcMintEq : readPubkey s0 (AccountView.dataPtr source) = accKey s0 mint := by
    have h1 : readPubkey sPrep (AccountView.dataPtr source) = accKey sPrep mint := (memEq32_iff_readPubkey sPrep _ _).mp hSrcMint
    rw [pk_eq_abv (AccountView.dataPtr source) (by omega) (by omega) hAboveEq, key_eq_abv mint hMintLo (by omega) hAboveEq] at h1; exact h1
  have hDstMintEq : readPubkey s0 (AccountView.dataPtr dest) = accKey s0 mint := by
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hSrcDstMint
    rw [pk_eq_abv (AccountView.dataPtr source) (by omega) (by omega) hAboveEq, pk_eq_abv (AccountView.dataPtr dest) (by omega) (by omega) hAboveEq] at h1; exact h1.symm.trans hSrcMintEq
  have hSrcSplOwnEq : splOwner s0 source = accKey s0 authority := by
    have hEqA : memEq32 sPrep.mem (AccountView.dataPtr source + 32) (AccountView.keyPtr authority) = true := by
      rw [← memEq32_congr_right sPrep.mem (AccountView.dataPtr source + 32) auth'.keyPtr
        (AccountView.keyPtr authority) hAuthKey]
      exact hDF.1
    have h1 : splOwner sPrep source = accKey sPrep authority := (memEq32_iff_readPubkey sPrep _ _).mp hEqA
    unfold splOwner SPL_TOKEN_OWNER_OFF at h1 ⊢
    rw [pk_eq_abv (AccountView.dataPtr source + 32) (by omega) (by omega) hAboveEq, key_eq_abv authority hAuthLo hAuthNW hAboveEq] at h1; exact h1
  have hDstNonNat0 : s0.readU32 (AccountView.dataPtr dest + 109) = 0 := by
    have hNat := hGF.1; rw [hNonNatP] at hNat
    have hD0 : memReadU32 sPrep.mem (AccountView.dataPtr dest + 109) = 0 := by
      cases hv : (memReadU32 sPrep.mem (AccountView.dataPtr dest + 109) == 0)
      · simp [bne, hv] at hNat
      · exact beq_iff_eq.mp hv
    exact (u32_eq_abv (AccountView.dataPtr dest + 109) (by omega) (by omega) hAboveEq).symm.trans hD0
  refine ⟨hSpPost, hHandPost, hCallerPost,
    hBalLe, hNoOvP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hPostFrame⟩
  · unfold splBalance SPL_TOKEN_AMOUNT_OFF
    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := { SvmState.empty with mem := proposedMem }) (by omega)
      (hWrtSpan _ source 0 hSrcAct hW0 hSrcOwn rfl hSrcSz hSrcNW)]
    show memReadU64 proposedMem _ = _
    rw [hSrcBalP, hSrcBalPre]
    rfl
  · unfold splBalance SPL_TOKEN_AMOUNT_OFF
    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := { SvmState.empty with mem := proposedMem }) (by omega)
      (hWrtSpan _ dest 2 hDstAct hW2 hDstOwn rfl hDstSz hDstNW)]
    show memReadU64 proposedMem _ = _
    rw [hDstBalP, hDstBalPre]
    rfl
  · unfold accOwner; have := ownerPtr_toNat_of_lt (a := source) (by omega); rw [hEqPk _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hSrcOwnEq
  · unfold accOwner; have := ownerPtr_toNat_of_lt (a := dest) (by omega); rw [hEqPk _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hDstOwnEq
  · have := ptr_add (b := source) ABI.accDataLenOffset 80 (by omega); rw [hEqU64 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hSrcSz
  · have := ptr_add (b := dest) ABI.accDataLenOffset 80 (by omega); rw [hEqU64 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hDstSz
  · unfold splMint SPL_TOKEN_MINT_OFF; rw [u64_add_0, hEqPk _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hSrcMintEq
  · unfold splMint SPL_TOKEN_MINT_OFF; rw [u64_add_0, hEqPk _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hDstMintEq
  · unfold splOwner SPL_TOKEN_OWNER_OFF; rw [hEqPk _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hSrcSplOwnEq
  · unfold splOwner SPL_TOKEN_OWNER_OFF; rw [hEqPk _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8; rw [hEqRange _ 1 (by omega) (by omega) (by omega) (by omega) (by omega) _ ⟨Nat.le_refl _, by omega⟩, ← hAboveEq _ (by omega)]; exact hSrcSt
  · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8; rw [hEqRange _ 1 (by omega) (by omega) (by omega) (by omega) (by omega) _ ⟨Nat.le_refl _, by omega⟩, ← hAboveEq _ (by omega)]; exact hDstSt
  · rw [hEqU32 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hDel0
  · rw [hEqU32 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hNonNat
  · rw [hEqU32 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hDstNonNat0
  · have hW0' : (cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem
        (tcInfo s0 (b + 104) source)).2 = true := by
      have hw := writable_nz_of_cpi hW0
      change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).2 = true at hw
      rwa [hPrepPriv] at hw
    exact accCallerWritable_of_cpi rfl rfl hSrcLo (by omega) hAboveEq hW0'
  · have hW2' : (cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem
        (tcInfo s0 (b + 216) dest)).2 = true := by
      have hw := writable_nz_of_cpi hW2
      change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).2 = true at hw
      rwa [hPrepPriv] at hw
    exact accCallerWritable_of_cpi rfl rfl hDstLo (by omega) hAboveEq hW2'
  · have hCheckAuth : ∀ (acc : AccountView) (p : Ptr),
        acc ∈ [source, mint, dest, authority] →
        ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
        auth' = tcInfo s0 p acc →
        (∃ a ∈ [source, mint, dest, authority],
          accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true) ∨
        ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat b 344 x → sPrep.mem x = s0.mem x) ∧
          cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr authority)
            signersPtr (if signersPtr == 0 then 0 else 1) = true := by
      intro acc p hAccMem hAccLo hAccNW hEqInfo
      subst hEqInfo
      by_cases hSig : accCallerSigner s0 acc = true
      · left
        have hK : accKey sPrep acc = accKey sPrep authority :=
          (memEq32_iff_readPubkey sPrep _ _).mp hAuthKey
        rw [key_eq_abv acc hAccLo hAccNW hAboveEq, key_eq_abv authority hAuthLo hAuthNW hAboveEq] at hK
        exact ⟨acc, hAccMem, hK, hSig⟩
      · right
        refine ⟨sPrep, hPrepOut, ?_⟩
        have hSigF : accCallerSigner s0 acc = false := Bool.eq_false_iff.mpr hSig
        have hF := accCallerSigner_false_of_cpi (s0 := s0) (sPrep := sPrep)
          (info := tcInfo s0 p acc) rfl rfl hAccLo (by omega) hAboveEq hSigF
        have hF' : (cpiCallerPrivileges inv.callerSlotPrivileges sPrep.mem
            (tcInfo s0 p acc)).1 = false := by
          change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).1 = false
          rw [hPrepPriv]
          exact hF
        have hSd := signedBySeeds_of_cpi_nonSigner hF' hS3
        rw [show inv.callerProgramId = s0.callerProgramId from hPrepCaller] at hSd
        rwa [cpiSignedBySeeds_congr_keyPtr sPrep.mem s0.callerProgramId
          (AccountView.keyPtr acc) (AccountView.keyPtr authority) _ _ hAuthKey] at hSd
    rcases hAuthMem with hEq | hEq | hEq | hEq
    · exact hCheckAuth source (b + 104) (by simp) hSrcLo (by omega) hEq
    · exact hCheckAuth mint (b + 160) (by simp) hMintLo (by omega) hEq
    · exact hCheckAuth dest (b + 216) (by simp) hDstLo (by omega) hEq
    · exact hCheckAuth authority (b + 272) (by simp) hAuthLo (by omega) hEq

private theorem transferChecked_from_prelude
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest authority : AccountView} {a signersPtr : Ptr}
    {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges) (hASp : sA.stackSp = a)
    (hAOrig : sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens)
    (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = source) (hA1 : sA.readU64 (a + 8) = mint)
    (hA2 : sA.readU64 (a + 16) = dest) (hA3 : sA.readU64 (a + 24) = authority)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hDel0 : s0.readU32 (AccountView.dataPtr source + 72) = 0)
    (hNonNat : s0.readU32 (AccountView.dataPtr source + 109) = 0)
    (hExec : mirrorExecTransferChecked tokProg a amount decimals signersPtr sA = .ok () sPost) :
    let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
    sPost.stackSp = a - 344 ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    splOwner sPost source = accKey s0 authority ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 72) = 0 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = 0 ∧ sPost.readU32 (AccountView.dataPtr dest + 109) = 0 ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    ((∃ a ∈ [source, mint, dest, authority],
        accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true) ∨
      ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat (a - 344) 344 x → sPrep.mem x = sA.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr authority) signersPtr signersLen = true) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprint source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) := by
  have hBalA : ∀ acc, ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 253 < 2 ^ 64 → splBalance sA acc = splBalance s0 acc := fun acc hLo hNW => by
    have hD := dataPtr_toNat_of_lt (a := acc) (by omega); have h64 : (AccountView.dataPtr acc + 64).toNat = acc.toNat + 152 := by rw [ptr_add 64 64 (by omega), hD]
    unfold splBalance SPL_TOKEN_AMOUNT_OFF; exact u64_eq_abv (AccountView.dataPtr acc + 64) (by omega) (by omega) hAbvA
  have hSrcD := dataPtr_toNat_of_lt (a := source) (by omega); have hDstD := dataPtr_toNat_of_lt (a := dest) (by omega)
  have hCore := mirrorExecTransferChecked_ok_core hPol (s0 := sA) (hAH.trans hHand) (by rw [hASp]; omega) (by rw [hASp]; omega)
    hA0 hA1 hA2 hA3 hTokLo hTokNW ((key_eq_abv tokProg hTokLo hTokNW hAbvA).trans hTokId)
    hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    (by rw [key_eq_abv source hSrcLo (by omega) hAbvA, key_eq_abv dest hDstLo (by omega) hAbvA]; exact hDistinct)
    hSlotsDisj
    (by have : (AccountView.dataPtr source + 72).toNat = source.toNat + 160 := by rw [ptr_add 72 72 (by omega), hSrcD]
        exact (u32_eq_abv _ (by omega) (by omega) hAbvA).trans hDel0)
    (by have : (AccountView.dataPtr source + 109).toNat = source.toNat + 197 := by rw [ptr_add 109 109 (by omega), hSrcD]
        exact (u32_eq_abv _ (by omega) (by omega) hAbvA).trans hNonNat)
    hExec
  rcases hCore with ⟨hSp, hH, hC, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL, hSM, hDM, hSOw, hDOw, hSS, hDS, hD0, hSN, hDN, hSW, hDW, hAuth, hFr⟩
  rw [hASp] at hSp hAuth; rw [hAC] at hAuth
  rw [hBalA source hSrcLo (by omega)] at hBL hSB; rw [hBalA dest hDstLo (by omega)] at hNO hDB
  rw [accCallerWritable_eq_of_above hAPriv hSrcLo (by omega) hAbvA] at hSW
  rw [accCallerWritable_eq_of_above hAPriv hDstLo (by omega) hAbvA] at hDW
  have hAuth' : (∃ acc ∈ [source, mint, dest, authority],
        accKey s0 acc = accKey s0 authority ∧ accCallerSigner s0 acc = true) ∨
      ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat (a - 344) 344 x → sPrep.mem x = sA.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr authority)
          signersPtr (if signersPtr == 0 then 0 else 1) = true := by
    rcases hAuth with ⟨acc, hMem, hKey, hs⟩ | hs
    · left
      have hLift : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat + 88 < 2 ^ 64 →
          accKey sA x = accKey sA authority → accCallerSigner sA x = true →
          accKey s0 x = accKey s0 authority ∧ accCallerSigner s0 x = true := by
        intro x hxLo hxNW hK hS
        rw [key_eq_abv x hxLo hxNW hAbvA, key_eq_abv authority hAuthLo hAuthNW hAbvA] at hK
        rw [accCallerSigner_eq_of_above hAPriv hxLo (by omega) hAbvA] at hS
        exact ⟨hK, hS⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with hEq | hEq | hEq | hEq
      · rw [hEq] at hKey hs
        exact ⟨source, by simp, hLift source hSrcLo (by omega) hKey hs⟩
      · rw [hEq] at hKey hs
        exact ⟨mint, by simp, hLift mint hMintLo (by omega) hKey hs⟩
      · rw [hEq] at hKey hs
        exact ⟨dest, by simp, hLift dest hDstLo (by omega) hKey hs⟩
      · rw [hEq] at hKey hs
        exact ⟨authority, by simp, hLift authority hAuthLo (by omega) hKey hs⟩
    · exact Or.inr hs
  have hD32 : (AccountView.dataPtr dest + 32).toNat = dest.toNat + 120 := by rw [ptr_add 32 32 (by omega), hDstD]
  refine ⟨hSp, hH.trans hAH, hC.trans hAC, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL,
    hSM.trans (key_eq_abv mint hMintLo (by omega) hAbvA), hDM.trans (key_eq_abv mint hMintLo (by omega) hAbvA),
    hSOw.trans (key_eq_abv authority hAuthLo hAuthNW hAbvA),
    hDOw.trans (pk_eq_abv (AccountView.dataPtr dest + 32) (by omega) (by omega) hAbvA),
    hSS, hDS, hD0, hSN, hDN, hSW, hDW, hAuth', fun x hx hnf keeps => by
      refine (hFr x hx hnf ?_).trans (hAbvA x hx)
      refine keeps.imp_left fun clear => (behindData_congr hAbvA hAC hAOrig (fun acc listed => ?_) x).trans clear
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩⟩

/-- **Compiled `CPI.tokenTransferChecked` (User-Signed) State-Level Spec**. -/
theorem tokenTransferChecked_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hDel0 : s0.readU32 (AccountView.dataPtr source + 72) = 0) (hNonNat : s0.readU32 (AccountView.dataPtr source + 109) = 0)
    (hOk : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 376 ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    splOwner sPost source = accKey s0 authority ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 72) = 0 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = 0 ∧ sPost.readU32 (AccountView.dataPtr dest + 109) = 0 ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    (∃ a ∈ [source, mint, dest, authority],
      accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprint source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) := by
  have hDef : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 =
      (do let accs4 ← stackAlloc 32; storeU64 accs4 0 source; storeU64 accs4 8 mint; storeU64 accs4 16 dest
          storeU64 accs4 24 authority; mirrorExecTransferChecked tokProg accs4 amount decimals 0) s0 := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h32 : (32 : UInt64).toNat = 32 := rfl; have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨hA4, hA4Hi, hs1⟩ := stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩; have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩; have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, hW2, hOk⟩; have hs4 := storeU64_ok_elim hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA, hW3, hExec⟩; have hsA := storeU64_ok_elim hW3
  have hsAEq : sA = writePubkey s1 a ⟨source, mint, dest, authority⟩ := by rw [hsA, hs4, hs3, hs2, u64_add_0]; rfl
  have hS4 := store4_u64_spec (a := a) (v0 := source) (v1 := mint) (v2 := dest) (v3 := authority) (s := s1) (by omega)
  have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a ∧
      sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens := by
    rw [hsAEq, hs1]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hCore := transferChecked_from_prelude hPol hHand hAEqState.1 hAEqState.2.1 hAEqState.2.2.1 hAEqState.2.2.2.1 hAEqState.2.2.2.2
    (by omega) (by omega) (fun x hx => by rw [hsAEq, stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1])
    (by rw [hsAEq]; exact hS4.1) (by rw [hsAEq]; exact hS4.2.1) (by rw [hsAEq]; exact hS4.2.2.1) (by rw [hsAEq]; exact hS4.2.2.2.1)
    hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hDistinct hSlotsDisj hDel0 hNonNat hExec
  rcases hCore with ⟨hSp, hH, hC, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL, hSM, hDM, hSOw, hDOw, hSS, hDS, hD0, hSN, hDN, hSW, hDW, hAuth, hFr⟩
  have hSpEq : a - 344 = s0.stackSp - 376 := by
    apply UInt64.toNat_inj.mp; have : (344 : UInt64).toNat = 344 := rfl; have : (376 : UInt64).toNat = 376 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega
  have hSig : ∃ a ∈ [source, mint, dest, authority],
      accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true := by
    rcases hAuth with hs | ⟨_, _, hSeed⟩
    · exact hs
    · simp only [beq_self_eq_true, ↓reduceIte, cpiSignedBySeeds_eq_false_of_zero] at hSeed
      cases hSeed
  exact ⟨hSp.trans hSpEq, hH, hC, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL, hSM, hDM, hSOw, hDOw, hSS, hDS, hD0, hSN, hDN, hSW, hDW, hSig, hFr⟩

/-- **Compiled `CPI.tokenTransferCheckedSigned` (PDA-Signed + Off-Curve) Full State-Level Spec**. -/
theorem tokenTransferCheckedSigned_ok_spec
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuthority.toNat) (hAuthNW : pdaAuthority.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hDel0 : s0.readU32 (AccountView.dataPtr source + 72) = 0) (hNonNat : s0.readU32 (AccountView.dataPtr source + 109) = 0)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 448 ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    splOwner sPost source = accKey s0 pdaAuthority ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 72) = 0 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = 0 ∧ sPost.readU32 (AccountView.dataPtr dest + 109) = 0 ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    ((∀ a ∈ [source, mint, dest, pdaAuthority],
        accKey s0 a = accKey s0 pdaAuthority → accCallerSigner s0 a = false) →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAuthority) ∧
      ConcreteIsOffCurvePda (accKey s0 pdaAuthority)) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprint source dest x → TransferKeeps s0 source mint dest pdaAuthority x → sPost.mem x = s0.mem x) := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump =
      (do let sbuf ← stackAlloc 104; storeU64 sbuf 0 source; storeU64 sbuf 8 mint; storeU64 sbuf 16 dest; storeU64 sbuf 24 pdaAuthority
          storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump
          storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4; storeU64 (sbuf + 40) 16 keySeedPtr
          storeU64 (sbuf + 40) 24 32; storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3
          mirrorExecTransferChecked tokProg sbuf amount decimals (sbuf + 88)) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h104 : (104 : UInt64).toNat = 104 := rfl; have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨hSb, hSbHi, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩; have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩; have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, hW2, hOk⟩; have hs4 := storeU64_ok_elim hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW3, hOk⟩; have hsA0 := storeU64_ok_elim hW3
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 by rw [u64_add_assoc]; rfl,
      show a + 88 = a + 32 + 56 by rw [u64_add_assoc]; rfl] at hOk
  obtain ⟨sA, hASp, hAH, hAC, _, _, hAPriv, hAOrig, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) hOk
  have hsA0Eq : sA0 = writePubkey s1 a ⟨source, mint, dest, pdaAuthority⟩ := by rw [hsA0, hs4, hs3, hs2, u64_add_0]; rfl
  have hS4 := store4_u64_spec (a := a) (v0 := source) (v1 := mint) (v2 := dest) (v3 := pdaAuthority) (s := s1) (by omega)
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hsA0Eq, hS4.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩), hs1]
  have hAbvA := stack_preserves_above_accLo (by omega) hAOut
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx => hPdaOut x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a ∧
      sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens := by
    rw [hAH, hAC, hAPriv, hAOrig, hASp, hsA0Eq, hs1]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hCore := transferChecked_from_prelude hPol hHand hAEqState.1 hAEqState.2.1 hAEqState.2.2.1 hAEqState.2.2.2.1 hAEqState.2.2.2.2
    (by omega) (by omega) hAbvA (by rw [hEq0 a (by omega), hsA0Eq]; exact hS4.1)
    (by rw [hEq0 _ (by rw [ptr_add 8 8 (by omega)]; omega), hsA0Eq]; exact hS4.2.1)
    (by rw [hEq0 _ (by rw [ptr_add 16 16 (by omega)]; omega), hsA0Eq]; exact hS4.2.2.1)
    (by rw [hEq0 _ (by rw [ptr_add 24 24 (by omega)]; omega), hsA0Eq]; exact hS4.2.2.2.1)
    hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hDistinct hSlotsDisj hDel0 hNonNat hExec
  rcases hCore with ⟨hSp, hH, hC, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL, hSM, hDM, hSOw, hDOw, hSS, hDS, hD0, hSN, hDN, hSW, hDW, hAuth, hFr⟩
  have hSpEq : a - 344 = s0.stackSp - 448 := by
    apply UInt64.toNat_inj.mp; have : (344 : UInt64).toNat = 344 := rfl; have : (448 : UInt64).toNat = 448 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega
  refine ⟨hSp.trans hSpEq, hH, hC, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL, hSM, hDM, hSOw, hDOw, hSS, hDS, hD0, hSN, hDN, hSW, hDW, ?_, hFr⟩
  intro hNotSig
  rcases hAuth with ⟨acc, hMem, hKey, hs⟩ | ⟨sPrep, hPrepOut, hSeeds⟩
  · have hF := hNotSig acc hMem hKey
    rw [hF] at hs
    cases hs
  · have hBufHi : (a - 344).toNat + 344 = a.toNat := by have : (344 : UInt64).toNat = 344 := rfl; rw [u64_sub_toNat_noWrap (by omega)]; omega
    have h88 : (a + 32 + 56).toNat = a.toNat + 88 := by rw [ptr_add 56 56 (by omega), ha32]
    have h56Ne : a + 32 + 56 ≠ 0 := fun h => by have := congrArg UInt64.toNat h; change (a + 32 + 56).toNat = 0 at this; omega
    simp only [beq_false_of_ne h56Ne, Bool.false_eq_true, ↓reduceIte] at hSeeds
    have hGeA : ∀ x, a.toNat ≤ x.toNat → sPrep.mem x = sA.mem x := fun x hx => hPrepOut x (fun hin => by unfold inSpanNat at hin; omega)
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    exact pda3_derive_from_buf (s := sPrep) (s0 := s0) (by omega) (by omega) hSeedLo hSeedNW
      (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
      (fun x hx => (hGeA x (by omega)).trans (hAbvA x hx))
      (pda3Buf_transfer (by omega) (fun x hx => hGeA x (by unfold inSpanNat at hx; omega)) hPdaBuf) hSeeds

/-- **Compiled `CPI.tokenTransferCheckedSigned` (PDA-Signed) State-Level Spec**. -/
theorem tokenTransferCheckedSigned_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuthority.toNat) (hAuthNW : pdaAuthority.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hDel0 : s0.readU32 (AccountView.dataPtr source + 72) = 0) (hNonNat : s0.readU32 (AccountView.dataPtr source + 109) = 0)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 448 ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    splOwner sPost source = accKey s0 pdaAuthority ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 72) = 0 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = 0 ∧ sPost.readU32 (AccountView.dataPtr dest + 109) = 0 ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    ((∀ a ∈ [source, mint, dest, pdaAuthority],
        accKey s0 a = accKey s0 pdaAuthority → accCallerSigner s0 a = false) →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAuthority)) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprint source dest x → TransferKeeps s0 source mint dest pdaAuthority x → sPost.mem x = s0.mem x) := by
  rcases tokenTransferCheckedSigned_ok_spec hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW
    hMintLo hMintNW hAuthLo hAuthNW hSeedLo hSeedNW hDistinct hSlotsDisj hDel0 hNonNat hOk with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, hPda, hFr⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    fun hNS => (hPda hNS).1, hFr⟩

/-- **One-Line `CPI.tokenTransferCheckedSigned` PDA + Off-Curve Extractor (`cpi_tokenTransferCheckedSigned_implies_pda_and_offCurve`)**:
    When `pdaAuthority` is NOT a transaction signer, a succeeding `CPI.tokenTransferCheckedSigned`
    provably derives `accKey s0 pdaAuthority` from `(tagU32, keySeedPtr, bump)` AND certifies it
    OFF the Ed25519 curve (`ConcreteIsOffCurvePda`). -/
theorem cpi_tokenTransferCheckedSigned_implies_pda_and_offCurve
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuthority.toNat) (hAuthNW : pdaAuthority.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hDel0 : s0.readU32 (AccountView.dataPtr source + 72) = 0) (hNonNat : s0.readU32 (AccountView.dataPtr source + 109) = 0)
    (hNotSig : ∀ a ∈ [source, mint, dest, pdaAuthority],
      accKey s0 a = accKey s0 pdaAuthority → accCallerSigner s0 a = false)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost) :
    pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAuthority) ∧
    ConcreteIsOffCurvePda (accKey s0 pdaAuthority) :=
  (tokenTransferCheckedSigned_ok_spec hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW
    hMintLo hMintNW hAuthLo hAuthNW hSeedLo hSeedNW hDistinct hSlotsDisj hDel0 hNonNat hOk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNotSig

/-- **PDA Signer-Seed Uniqueness Helper (`tokenTransferCheckedSigned_pda_seed_unique`)**. -/
theorem tokenTransferCheckedSigned_pda_seed_unique
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 tagExp : UInt32} {keySeedPtr : Ptr} {keyExp : Pubkey} {bump bumpExp : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuthority.toNat) (hAuthNW : pdaAuthority.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hDel0 : s0.readU32 (AccountView.dataPtr source + 72) = 0) (hNonNat : s0.readU32 (AccountView.dataPtr source + 109) = 0)
    (hNotSig : ∀ a ∈ [source, mint, dest, pdaAuthority],
      accKey s0 a = accKey s0 pdaAuthority → accCallerSigner s0 a = false)
    (hUniq : PdaTargetSeedUnique (accKey s0 pdaAuthority) (pda3SeedsBytes tagExp keyExp bumpExp) s0.callerProgramId)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost) :
    tagU32 = tagExp ∧ readPubkey s0 keySeedPtr = keyExp ∧ bump = bumpExp :=
  pda3_target_seed_unique hUniq
    ((tokenTransferCheckedSigned_ok hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW
      hMintLo hMintNW hAuthLo hAuthNW hSeedLo hSeedNW hDistinct hSlotsDisj hDel0 hNonNat hOk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNotSig)

/-- **General Frame for Compiled `CPI.tokenTransferCheckedSigned` (`tokenTransferCheckedSigned_general_frame`)**:
    Lightweight preservation/frame helper matching downstream handler needs without requiring
    `delOpt = 0`, non-native `wSOL`, `mint`/`authority`/`keySeedPtr` bounds, or `source`/`dest`
    disjointness; valid for both native wSOL and delegated transfers when `448 ≤ s.stackSp.toNat`. -/
theorem tokenTransferCheckedSigned_general_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src mint dst pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hTokId : accKey s tokProg = splTokenProgId)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pda.toNat) (hAuthNW : pda.toNat + 88 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    s'.stackSp = s.stackSp - 448 ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    accOwner s src = splTokenProgId ∧
    (accKey s src ≠ accKey s dst → accOwner s dst = splTokenProgId ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165) ∧
    (accKey s src = accKey s dst → ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      BehindData s [src, mint, dst, pda] x = false → s'.mem x = s.mem x) ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x → ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      BehindData s [src, mint, dst, pda] x = false →
      s'.mem x = s.mem x) := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
      (do let sbuf ← stackAlloc 104; storeU64 sbuf 0 src; storeU64 sbuf 8 mint; storeU64 sbuf 16 dst; storeU64 sbuf 24 pda
          storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump
          storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4; storeU64 (sbuf + 40) 16 keySeedPtr
          storeU64 (sbuf + 40) 24 32; storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3
          mirrorExecTransferChecked tokProg sbuf amt dec (sbuf + 88)) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h104 : (104 : UInt64).toNat = 104 := rfl; have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨hSb, hSbHi, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩; have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩; have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, hW2, hOk⟩; have hs4 := storeU64_ok_elim hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW3, hOk⟩; have hsA0 := storeU64_ok_elim hW3
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 by rw [u64_add_assoc]; rfl, show a + 88 = a + 32 + 56 by rw [u64_add_assoc]; rfl] at hOk
  obtain ⟨sA, hASp, hAH, hAC, _, hASl, _, hAOrig, _, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) hOk
  have hsA0Eq : sA0 = writePubkey s1 a ⟨src, mint, dst, pda⟩ := by rw [hsA0, hs4, hs3, hs2, u64_add_0]; rfl
  have hS4 := store4_u64_spec (a := a) (v0 := src) (v1 := mint) (v2 := dst) (v3 := pda) (s := s1) (by omega)
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hsA0Eq, hS4.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩), hs1]
  have hAbvA := stack_preserves_above_accLo (by omega) hAOut
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hASpEq : sA.stackSp = a := by rw [hASp, hsA0Eq, hs1]; rfl
  have hACah : sA.cpiHandler = hCpi := by rw [hAH, hsA0Eq, hs1]; exact hHand
  have hTokA : accKey sA tokProg = splTokenProgId := by
    have := keyPtr_toNat_of_lt (a := tokProg) (by omega); unfold accKey; exact (pk_eq_abv _ (by omega) (by omega) hAbvA).trans hTokId
  have hA1 : sA.readU64 (a + 8) = mint := by
    have hp := ptr_add (b := a) 8 8 (by omega); rw [hEq0 (a + 8) (by rw [hp]; omega), hsA0Eq]; exact hS4.2.1
  have hA2 : sA.readU64 (a + 16) = dst := by
    have hp := ptr_add (b := a) 16 16 (by omega); rw [hEq0 (a + 16) (by rw [hp]; omega), hsA0Eq]; exact hS4.2.2.1
  have hA3 : sA.readU64 (a + 24) = pda := by
    have hp := ptr_add (b := a) 24 24 (by omega); rw [hEq0 (a + 24) (by rw [hp]; omega), hsA0Eq]; exact hS4.2.2.2.1
  obtain ⟨sPrep, sI0, sI2, proposedMem, hAbvI0, hAbvI2, hPrepOut, hAboveEq, _, _, hPrepCaller, _, hPrepOrig, hSpPost, hHandPost, hCallerPost, hSlotPost,
    hInvProg, hInvDP, hInvDL, hOp12, _, hInvInfos,
    ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMR0, hMR1, hMR2, hMR3⟩, hProgSpl, _, hDefOk, hMemPost⟩ :=
    mirrorExecTransferChecked_base hPol hACah (by rw [hASpEq]; omega) (by rw [hASpEq]; omega)
      (by rw [hEq0 a (by omega), hsA0Eq]; exact hS4.1) hA1 hA2 hA3
      hTokLo hTokNW hTokA hSrcOk.1 (by have := hSrcOk.2; omega) hDstOk.1 (by have := hDstOk.2; omega) hExec
  have hSgB : (a + 32 + 56 == 0) = false := beq_false_of_ne fun h => by
    have := congrArg UInt64.toNat h
    rw [ptr_add 56 56 (by omega), ha32] at this
    change a.toNat + 88 = 0 at this
    omega
  simp only [hSgB, Bool.false_eq_true, ↓reduceIte] at hInvProg hInvMPtr hInvMLen hMPtrNe0 hInvDP hInvDL hInvInfos hProgSpl hDefOk hMemPost
  have hSrcLenEq : sA.readU64 (src + ABI.accDataLenOffset) = s.readU64 (src + ABI.accDataLenOffset) := by
    have h80 := ptr_add (b := src) ABI.accDataLenOffset 80 (by omega)
    exact u64_eq_abv _ (by omega) (by omega) hAbvA
  have hDstLenEq : sA.readU64 (dst + ABI.accDataLenOffset) = s.readU64 (dst + ABI.accDataLenOffset) := by
    have h80 := ptr_add (b := dst) ABI.accDataLenOffset 80 (by omega)
    exact u64_eq_abv _ (by omega) (by omega) hAbvA
  let inv := decodeCpiInvocation sPrep.mem (sA.stackSp - 344) (sA.stackSp - 344 + 104) 4 (a + 32 + 56) 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  obtain ⟨dst', auth', hDstOr, hDstNe, hDstSelf, _, _, hInvRes⟩ :=
    resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem proposedMem inv _ _ _ _
      hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvInfos
      hInvMLen hMPtrNe0 (by rw [hInvMPtr]; exact hMR0) (by rw [hInvMPtr]; exact hMR1)
      (by rw [hInvMPtr]; exact hMR2) (by rw [hInvMPtr]; exact hMR3) hDefOk
  rcases defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem inv _ _ dst' auth' []
      hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvRes hDefOk with
    ⟨_, _, _, hSrcOwn, _, hDstOwn, hSrcSz, hDstSz, _, _, _, _, _, _, _, _, hSelfEq, _⟩
  dsimp only at hSrcOwn hSrcSz
  rw [hSrcLenEq] at hSrcSz
  rw [hInvProg] at hSrcOwn
  have hSrcD := dataPtr_toNat_of_lt (a := src) (by omega)
  have hDstD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hSrcNW165 : src.toNat + 88 + 165 < 2 ^ 64 := by
    have := hSrcOk.2
    rwa [hSrcSz, h165] at this
  have hOwnEq : ∀ acc, ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      memEq32 sPrep.mem (AccountView.ownerPtr acc) (AccountView.keyPtr tokProg) → accOwner s acc = splTokenProgId :=
    fun acc _ _ hM => by
      have h1 : accOwner sPrep acc = accKey sPrep tokProg := (memEq32_iff_readPubkey sPrep _ _).mp hM
      have := ownerPtr_toNat_of_lt (a := acc) (by omega)
      have := keyPtr_toNat_of_lt (a := tokProg) (by omega)
      unfold accOwner at h1 ⊢
      unfold accKey at h1
      rw [pk_eq_abv _ (by omega) (by omega) hAboveEq, pk_eq_abv _ (by omega) (by omega) hAboveEq,
          pk_eq_abv _ (by omega) (by omega) hAbvA, pk_eq_abv _ (by omega) (by omega) hAbvA] at h1
      exact h1.trans hTokId
  have hSpEq : sA.stackSp - 344 = s.stackSp - 448 := by
    rw [hASpEq]
    apply UInt64.toNat_inj.mp
    have : (344 : UInt64).toNat = 344 := rfl
    have : (448 : UInt64).toNat = 448 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]
    omega
  have hDstFacts : accKey s src ≠ accKey s dst →
      accOwner s dst = splTokenProgId ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 := by
    intro hNe
    have hNotSelf : memEq32 sPrep.mem (AccountView.keyPtr src) (AccountView.keyPtr dst) = false := by
      cases heq : memEq32 sPrep.mem (AccountView.keyPtr src) (AccountView.keyPtr dst)
      · rfl
      · exfalso
        apply hNe
        have hEqP : accKey sPrep src = accKey sPrep dst := (memEq32_iff_readPubkey sPrep _ _).mp heq
        rw [key_eq_abv src hSrcOk.1 (by omega) hAboveEq, key_eq_abv dst hDstOk.1 (by omega) hAboveEq,
            key_eq_abv src hSrcOk.1 (by omega) hAbvA, key_eq_abv dst hDstOk.1 (by omega) hAbvA] at hEqP
        exact hEqP
    have hEqDst := hDstNe hNotSelf
    rw [hEqDst] at hDstOwn hDstSz
    dsimp only at hDstOwn hDstSz
    rw [hDstLenEq] at hDstSz
    rw [hInvProg] at hDstOwn
    exact ⟨hOwnEq dst hDstOk.1 (by omega) hDstOwn, hDstSz⟩
  have hPrepS : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx => by
    have hB : (sA.stackSp - 344).toNat + 344 ≤ STACK_MEM_HI.toNat := by
      have : (448 : UInt64).toNat = 448 := rfl
      rw [hSpEq, u64_sub_toNat_noWrap (by omega)]
      omega
    exact (hPrepOut x (fun hin => by unfold inSpanNat at hin; omega)).trans
      (hAOut x (fun hin => by unfold inSpanNat at hin; omega))
  have hClears : ∀ x, BehindData s [src, mint, dst, pda] x = false → cpiClears sPrep inv x = false := by
    intro x clear
    have same : ∀ y : UInt64, ACC_MEM_LO.toNat ≤ y.toNat → sPrep.mem y = s.mem y := fun y hy =>
      (hAboveEq y hy).trans (hAbvA y hy)
    have sized : ∀ (u : SvmState) (acc : AccountView), (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → u.mem y = sA.mem y) →
        ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
        u.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) := fun u acc agree lo hi => by
      have h80 := ptr_add (b := acc) ABI.accDataLenOffset 80 (by omega)
      exact u64_eq_abv _ (by omega) (by omega) fun y hy => (agree y hy).trans (hAbvA y hy)
    refine cpiClears_false_of_behindData same (hPrepCaller.trans (by rw [hAC, hsA0Eq, hs1]; rfl))
      (hPrepOrig.trans (by rw [hAOrig, hsA0Eq, hs1]; rfl)) (fun info member => ?_) (fun acc listed => ?_) clear
    · change info ∈ inv.infos at member
      rw [hInvInfos] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact ⟨src, by simp, rfl, rfl, rfl, sized sA src (fun _ _ => rfl) hSrcOk.1 (by omega)⟩
      · exact ⟨mint, by simp, rfl, rfl, rfl, sized sI0 mint hAbvI0 hMintLo hMintNW⟩
      · exact ⟨dst, by simp, rfl, rfl, rfl, sized sA dst (fun _ _ => rfl) hDstOk.1 (by omega)⟩
      · exact ⟨pda, by simp, rfl, rfl, rfl, sized sI2 pda hAbvI2 hAuthLo hAuthNW⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl
      · exact ⟨hSrcOk.1, by omega⟩
      · exact ⟨hMintLo, Nat.le_of_lt hMintNW⟩
      · exact ⟨hDstOk.1, by omega⟩
      · exact ⟨hAuthLo, Nat.le_of_lt hAuthNW⟩
  have hSelfFrame : accKey s src = accKey s dst → ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      BehindData s [src, mint, dst, pda] x = false → s'.mem x = s.mem x := by
    intro hEq x hx clear
    have hKeyP : memEq32 sPrep.mem (AccountView.keyPtr src) (AccountView.keyPtr dst) = true := by
      rw [memEq32_iff_readPubkey]
      exact (key_eq_abv src hSrcOk.1 (by omega) hAboveEq).trans
        ((key_eq_abv src hSrcOk.1 (by omega) hAbvA).trans
          (hEq.trans ((key_eq_abv dst hDstOk.1 (by omega) hAbvA).symm.trans
            (key_eq_abv dst hDstOk.1 (by omega) hAboveEq).symm)))
    have hDstS : dst' = tcInfo sA (sA.stackSp - 344 + 104) src := hDstSelf hKeyP
    rw [hDstS] at hSelfEq
    have hPropEq := hSelfEq (memEq32_self sPrep.mem (AccountView.keyPtr src))
    rw [hMemPost x]
    split
    · rw [hPropEq]
      exact hPrepS x hx
    · rw [ite_eq_right (by rw [hClears x clear]; decide)]
      exact hPrepS x hx
  refine ⟨hSpPost.trans hSpEq, hHandPost.trans (hACah.trans hHand.symm),
    hCallerPost.trans (by rw [hAC, hsA0Eq, hs1]; rfl),
    hSlotPost.trans (by rw [hASl, hsA0Eq, hs1]; rfl),
    hOwnEq src hSrcOk.1 (by omega) hSrcOwn, hDstFacts, hSelfFrame, hSrcSz, fun x hx h1 h2 h3 h4 clear => ?_⟩
  rw [hMemPost x]
  split
  · rcases hDstOr with rfl | rfl
    · rw [hSelfEq (memEq32_self sPrep.mem (AccountView.keyPtr src))]
      exact hPrepS x hx
    · dsimp only at hDstSz
      rw [hDstLenEq] at hDstSz
      have hDstNW165 : dst.toNat + 88 + 165 < 2 ^ 64 := by
        have := hDstOk.2
        rwa [hDstSz, h165] at this
      have hGF := defaultCpiHandler_splTransferChecked_general_frame sPrep.mem proposedMem inv _ _ _ auth' []
        hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvRes hDefOk
        (by dsimp only; rw [ptr_add 64 64 (by omega), hSrcD]; omega)
        (by dsimp only; rw [ptr_add 64 64 (by omega), hDstD]; omega)
        (by dsimp only; rw [ptr_add ABI.accLamportsOffset 72 (by omega)]; omega)
        (by dsimp only; rw [ptr_add ABI.accLamportsOffset 72 (by omega)]; omega)
      exact (hGF.2.2 x h1 h2 h3 h4).trans (hPrepS x hx)
  · rw [ite_eq_right (by rw [hClears x clear]; decide)]
    exact hPrepS x hx

/-! ### 4. Direct `commitTx` Chain-Level Lifts for `TransferChecked` -/

private theorem list_find?_unique {α : Type} (l : List α) (f : α → Bool) (a : α)
    (ha : a ∈ l) (hfa : f a = true) (huniq : ∀ x ∈ l, f x = true → x = a) :
    l.find? f = some a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.find?]
    cases hx : f x with
    | true =>
      have heq := huniq x List.mem_cons_self hx
      rw [heq]
    | false =>
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · rw [hfa] at hx
          cases hx
        · exact hmem
      exact ih ha' fun y hy hfy => huniq y (List.mem_cons_of_mem x hy) hfy

private theorem serializeTx_callerSlotPrivileges_at
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(Nat.lt_of_lt_of_eq hj
      (txAccSpecs_length c metas signers).symm)).isDup = false) :
    (serializeTx c metas signers ix progId).callerSlotPrivileges
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) =
      some (decide ((metas[j]'hj).key ∈ signers), metaIsWritable metas (metas[j]'hj).key) := by
  have hj' : j < (txAccSpecs c metas signers).length := by
    rw [txAccSpecs_length]
    exact hj
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hStridePos : ∀ (k : Nat) (hk : k < (txAccSpecs c metas signers).length),
      0 < ((txAccSpecs c metas signers)[k]'hk).stride.toNat := by
    intro k hk
    cases hd : ((txAccSpecs c metas signers)[k]'hk).isDup
    · have hS := hv.slotsValid k hk
      unfold ValidAccSlot at hS
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hS
      have hBnd := accStride_bounds ((txAccSpecs c metas signers)[k]'hk).dataLen hS.2.2.2.2.2.2.2.2
      have hStr : ((txAccSpecs c metas signers)[k]'hk).stride =
          (((txAccSpecs c metas signers)[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        simp [SerializedAccSpec.stride, hd]
      rw [hStr]
      omega
    · have hStr : ((txAccSpecs c metas signers)[k]'hk).stride = 8 := by simp [SerializedAccSpec.stride, hd]
      rw [hStr]
      decide
  have hFind : (List.range (txAccSpecs c metas signers).length).find?
      (fun i => (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) ==
        accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accLamportsOffset) = some j := by
    refine list_find?_unique _ _ j (List.mem_range.mpr hj') (beq_self_eq_true _) ?_
    intro x hx hfx
    have hx' : x < (txAccSpecs c metas signers).length := List.mem_range.mp hx
    have hEq := beq_iff_eq.mp hfx
    by_cases hne : x = j
    · exact hne
    · exfalso
      have hSub := congrArg (fun a => a - ABI.accLamportsOffset) hEq
      rw [UInt64.add_sub_cancel, UInt64.add_sub_cancel] at hSub
      have hDisj := hv.slots_disjoint hj' hx' (fun h => hne h.symm)
      rw [← hSub] at hDisj
      unfold spansDisjoint at hDisj
      have hPosJ := hStridePos j hj'
      have hPosX := hStridePos x hx'
      omega
  have hFlds := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hSpec : (txAccSpecs c metas signers)[j]? = some ((txAccSpecs c metas signers)[j]'hj') :=
    List.getElem?_eq_getElem hj'
  have hSigB : (((txAccSpecs c metas signers)[j]'hj').isSigner != 0) = decide ((metas[j]'hj).key ∈ signers) := by
    rw [hFlds.2.2.2.1]
    cases hc0 : signers.contains (metas[j]'hj).key
    · have hm : (metas[j]'hj).key ∉ signers := fun h => by
        have ht := List.contains_iff_mem.mpr h
        rw [hc0] at ht
        cases ht
      simp [hm]
    · have hm : (metas[j]'hj).key ∈ signers := List.contains_iff_mem.mp hc0
      simp [hm]
  have hWrtB : (((txAccSpecs c metas signers)[j]'hj').isWritable != 0) = metaIsWritable metas (metas[j]'hj).key := by
    rw [hFlds.2.2.2.2.1]
    cases metaIsWritable metas (metas[j]'hj).key
    · decide
    · decide
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hLo := hI.1
  have hNW := hI.2.1
  have hLam : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 72 := by
    rw [u64_add_toNat_noWrap (by
      change _ + 72 < 2 ^ 64
      omega)]
    rfl
  have hNZ : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset == 0) = false := by
    apply beq_false_of_ne
    intro eq
    have z := congrArg UInt64.toNat eq
    rw [hLam] at z
    change _ + 72 = 0 at z
    omega
  dsimp only [serializeTx, pinCpiCallerSlots]
  simp only [hNZ, Bool.false_eq_true, ↓reduceIte]
  rw [hFind]
  simp only [Option.bind_some, hSpec, hnd, Bool.false_eq_true, ↓reduceIte, hSigB, hWrtB]

theorem accCallerSigner_iff_mem_signers
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {sMid : SvmState}
    (hPriv : sMid.callerSlotPrivileges = (serializeTx c metas signers ix progId).callerSlotPrivileges)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(Nat.lt_of_lt_of_eq hj
      (txAccSpecs_length c metas signers).symm)).isDup = false) :
    accCallerSigner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = true ↔
      (metas[j]'hj).key ∈ signers := by
  unfold accCallerSigner
  rw [hPriv, serializeTx_callerSlotPrivileges_at c metas signers ix progId hB hj hnd]
  simp

theorem accCallerWritable_iff_metaIsWritable
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {sMid : SvmState}
    (hPriv : sMid.callerSlotPrivileges = (serializeTx c metas signers ix progId).callerSlotPrivileges)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(Nat.lt_of_lt_of_eq hj
      (txAccSpecs_length c metas signers).symm)).isDup = false) :
    accCallerWritable sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = true ↔
      metaIsWritable metas (metas[j]'hj).key = true := by
  unfold accCallerWritable
  rw [hPriv, serializeTx_callerSlotPrivileges_at c metas signers ix progId hB hj hnd]

/-- Valid 5-slot SPL `TransferChecked` context at an intermediate state `sMid` agreeing with `serializeTx`. -/
structure SplTransferSlots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sMid : SvmState) where
  iTok : Nat
  iSrc : Nat
  iMint : Nat
  iDst : Nat
  iAuth : Nat
  hiTok : iTok < metas.length
  hiSrc : iSrc < metas.length
  hiMint : iMint < metas.length
  hiDst : iDst < metas.length
  hiAuth : iAuth < metas.length
  hNeSD : iSrc ≠ iDst
  hNdTok : ((txAccSpecs c metas signers)[iTok]'(by rw [txAccSpecs_length]; exact hiTok)).isDup = false
  hNdSrc : ((txAccSpecs c metas signers)[iSrc]'(by rw [txAccSpecs_length]; exact hiSrc)).isDup = false
  hNdMint : ((txAccSpecs c metas signers)[iMint]'(by rw [txAccSpecs_length]; exact hiMint)).isDup = false
  hNdDst : ((txAccSpecs c metas signers)[iDst]'(by rw [txAccSpecs_length]; exact hiDst)).isDup = false
  hNdAuth : ((txAccSpecs c metas signers)[iAuth]'(by rw [txAccSpecs_length]; exact hiAuth)).isDup = false
  hTokKey : (metas[iTok]'hiTok).key = splTokenProgId
  srcAcct : ChainAcct
  dstAcct : ChainAcct
  hSrcGet : c.accts (metas[iSrc]'hiSrc).key = some srcAcct
  hDstGet : c.accts (metas[iDst]'hiDst).key = some dstAcct
  hSrcInit : srcAcct.isInitSplTokenV1
  hDstInit : dstAcct.isInitSplTokenV1
  hSrcDel0 : srcAcct.splDelegateOpt = 0
  hSrcNonNat : srcAcct.splIsNative = 0
  hAgreeTok : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iTok) 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x
  hAgreeSrc : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) 253 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x
  hAgreeMint : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) 170 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x
  hAgreeDst : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) 253 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x
  hAgreeAuth : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iAuth) 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x
  hPriv : sMid.callerSlotPrivileges = (serializeTx c metas signers ix progId).callerSlotPrivileges
  hOrig : sMid.callerSlotOrigDataLens = (serializeTx c metas signers ix progId).callerSlotOrigDataLens

private theorem slot_key_eq_of_agree {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sMid : SvmState} (hB : AgaveTxBounds c metas signers ix)
    {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {n : Nat} (hn : 88 ≤ n)
    (hAg : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) n x → sMid.mem x = (serializeTx c metas signers ix progId).mem x) :
    accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) = (metas[i]'hi).key := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  unfold accKey
  rw [readPubkey_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by have := hI.2.1; omega)
    (fun x hx => hAg x (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))]; exact hI.2.2.2.1

private theorem transfer5_slot_preconds {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sMid : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (S : SplTransferSlots c metas signers ix progId sMid) :
    let specs := txAccSpecs c metas signers
    let tokP := accPtr ACC_MEM_LO specs S.iTok; let srcP := accPtr ACC_MEM_LO specs S.iSrc
    let mintP := accPtr ACC_MEM_LO specs S.iMint; let dstP := accPtr ACC_MEM_LO specs S.iDst
    let authP := accPtr ACC_MEM_LO specs S.iAuth
    ACC_MEM_LO.toNat ≤ tokP.toNat ∧ tokP.toNat + 88 < 2 ^ 64 ∧ accKey sMid tokP = splTokenProgId ∧
    ACC_MEM_LO.toNat ≤ srcP.toNat ∧ srcP.toNat + 253 + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ dstP.toNat ∧ dstP.toNat + 253 + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ mintP.toNat ∧ mintP.toNat + 170 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ authP.toNat ∧ authP.toNat + 88 < 2 ^ 64 ∧
    accKey sMid srcP ≠ accKey sMid dstP ∧ spansDisjoint srcP 253 dstP 253 ∧
    sMid.readU32 (AccountView.dataPtr srcP + 72) = 0 ∧ sMid.readU32 (AccountView.dataPtr srcP + 109) = 0 := by
  have hIT := serializeTx_slot_info c metas signers ix progId hB S.hiTok S.hNdTok
  have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
  have hIM := serializeTx_slot_info c metas signers ix progId hB S.hiMint S.hNdMint
  have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
  have hIA := serializeTx_slot_info c metas signers ix progId hB S.hiAuth S.hNdAuth
  have hOrS : c.acctOrEmpty (metas[S.iSrc]'S.hiSrc).key = S.srcAcct := by unfold Chain.acctOrEmpty; rw [S.hSrcGet]
  have hOrD : c.acctOrEmpty (metas[S.iDst]'S.hiDst).key = S.dstAcct := by unfold Chain.acctOrEmpty; rw [S.hDstGet]
  have hPS := hIS.2.1; rw [hOrS, S.hSrcInit.2.1] at hPS; have hPD := hID.2.1; rw [hOrD, S.hDstInit.2.1] at hPD
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
  rw [hOrS, hOrD, S.hSrcInit.2.1, S.hDstInit.2.1] at hDS
  have hSD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (by omega)
  refine ⟨hIT.1, by have := hIT.2.1; omega, (slot_key_eq_of_agree hB S.hiTok S.hNdTok (by decide) S.hAgreeTok).trans S.hTokKey,
    hIS.1, by omega, hID.1, by omega, hIM.1, by have := hIM.2.1; omega, hIA.1, by have := hIA.2.1; omega,
    by rw [slot_key_eq_of_agree hB S.hiSrc S.hNdSrc (by decide) S.hAgreeSrc, slot_key_eq_of_agree hB S.hiDst S.hNdDst (by decide) S.hAgreeDst]
       exact txAccSpecs_nonDup_key_ne c metas signers S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst,
    by unfold spansDisjoint; have : (253 : UInt64).toNat = 253 := rfl; omega, ?_, ?_⟩
  · have h72 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 160 := by
      rw [ptr_add 72 72 (by omega), hSD]
    rw [readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
      (fun x hx => S.hAgreeSrc x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩))]
    have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiSrc S.hNdSrc 72 (by rw [hOrS, S.hSrcInit.2.1]; decide)
    rw [hOrS] at hR; exact hR.trans S.hSrcDel0
  · have h109 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 197 := by
      rw [ptr_add 109 109 (by omega), hSD]
    rw [readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
      (fun x hx => S.hAgreeSrc x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩))]
    have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiSrc S.hNdSrc 109 (by rw [hOrS, S.hSrcInit.2.1]; decide)
    rw [hOrS] at hR; exact hR.trans S.hSrcNonNat

/-- In a serialized transaction the header and data of one account are behind the data of no passed account: a cut
    stays inside the slot of its own account, and the slots are apart. -/
private theorem behindData_false_of_slot {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sMid : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (orig : sMid.callerSlotOrigDataLens = (serializeTx c metas signers ix progId).callerSlotOrigDataLens)
    {accs : List AccountView}
    (passed : ∀ acc ∈ accs, ∃ (i : Nat) (hi : i < metas.length),
      ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false ∧
      acc = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i ∧
      ∀ x, inSpanNat acc 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {x : UInt64}
    (lo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat)
    (hi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    BehindData sMid accs x = false := by
  unfold BehindData
  rw [List.any_eq_false]
  intro acc listed holds
  obtain ⟨i, hi', hndi, rfl, agree⟩ := passed acc listed
  have valid := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hil : i < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hi'
  have info := serializeTx_slot_info c metas signers ix progId hB hi' hndi
  dsimp only at info
  have size := info.2.2.2.2.2.2
  have fits := info.2.1
  have slot := valid.slotsValid i hil
  simp only [ValidAccSlot, hndi, Bool.false_eq_true, ↓reduceIte] at slot
  have len := slot.2.2.2.2.2.2.2.1
  have len' := info.2.2.2.2.2.2.1
  have room : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 80 :=
    u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have now : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset) =
      ((txAccSpecs c metas signers)[i]'hil).dataLen :=
    (readU64_eq_of_memEqRange (s2 := serializeTx c metas signers ix progId) (by have := info.2.1; omega) fun y inside =>
      agree y (by unfold inSpan at inside; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)).trans len
  have width : ((txAccSpecs c metas signers)[i]'hil).dataLen.toNat = (c.acctOrEmpty (metas[i]'hi').key).data.size := by
    rw [← len, len', UInt64.toNat_ofNat_of_lt' (show (c.acctOrEmpty (metas[i]'hi').key).data.size < 2 ^ 64 by
      have := (serializeTx_slot_info c metas signers ix progId hB hi' hndi).2.1; omega)]
  have at88 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  rw [Bool.and_eq_true] at holds
  have inside := holds.2
  rw [orig, now] at inside
  change (CpiCut.mk _ _ (((origDataLensOfSpecs ACC_MEM_LO (txAccSpecs c metas signers)
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)).getD _) + _)).contains x = true at inside
  rw [valid.origDataLensOfSpecs_accPtr hil hndi, Option.getD_some] at inside
  unfold CpiCut.contains at inside
  simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
  obtain ⟨⟨⟨_, after⟩, past⟩, within⟩ := inside
  rw [UInt64.le_iff_toNat_le] at after past
  rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap after] at within
  rw [u64_sub_toNat_noWrap after] at past
  rw [UInt64.toNat_add, inc, width] at within
  have within' := Nat.lt_of_lt_of_le within (Nat.mod_le _ _)
  rw [width] at past
  by_cases same : i = j
  · subst same
    omega
  · have apart := serializeTx_nonDup_disj_slots c metas signers ix progId hB hi' hj same hndi hndj
    dsimp only at apart
    omega

private theorem commitTx_splTransfer_lift {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sMid sPost : SvmState} {amount : UInt64}
    (hB : AgaveTxBounds c metas signers ix) (S : SplTransferSlots c metas signers ix progId sMid)
    (hSrcLam : S.srcAcct.lamports ≠ 0) (hDstLam : S.dstAcct.lamports ≠ 0)
    (hDN0 : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + 109) = 0)
    (hSrcWrt : accCallerWritable sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) = true)
    (hDstWrt : accCallerWritable sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) = true)
    (hBalLe : amount.toNat ≤ (splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)).toNat)
    (hNoOv : (splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst)).toNat + amount.toNat < 2 ^ 64)
    (hSrcBal : splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) = splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) - amount)
    (hDstBal : splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) = splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + amount)
    (hFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      TransferKeeps sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth) x →
      ¬ SplTransferFootprint (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) x →
      sPost.mem x = sMid.mem x) :
    (∃ src', (commitTx c metas signers sPost).accts (metas[S.iSrc]'S.hiSrc).key = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.data.size = 165 ∧
      src'.splMint = S.srcAcct.splMint ∧ src'.splOwner = S.srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splDelegateOpt = 0 ∧ src'.splIsNative = 0 ∧
      amount.toNat ≤ S.srcAcct.splAmount.toNat ∧ src'.splAmount = S.srcAcct.splAmount - amount) ∧
    (∃ dst', (commitTx c metas signers sPost).accts (metas[S.iDst]'S.hiDst).key = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.data.size = 165 ∧
      dst'.splMint = S.dstAcct.splMint ∧ dst'.splOwner = S.dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = S.dstAcct.splDelegateOpt ∧ dst'.splIsNative = 0 ∧
      S.dstAcct.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ dst'.splAmount = S.dstAcct.splAmount + amount) ∧
    (∀ (k : Pubkey) (a : ChainAcct), k ≠ (metas[S.iSrc]'S.hiSrc).key → k ≠ (metas[S.iDst]'S.hiDst).key → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + a.data.size) x →
          sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
      (commitTx c metas signers sPost).accts k = some a) := by
  have hPassed : ∀ acc ∈ [accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc,
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint, accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst,
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth], ∃ (i : Nat) (hi : i < metas.length),
      ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false ∧
      acc = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i ∧
      ∀ x, inSpanNat acc 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x := by
    intro acc listed
    have narrow : ∀ (p : Ptr) (n : Nat), 88 ≤ n →
        (∀ x, inSpanNat p n x → sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
        ∀ x, inSpanNat p 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x :=
      fun p n le agree x inside => agree x ⟨inside.1, by have := inside.2; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact ⟨S.iSrc, S.hiSrc, S.hNdSrc, rfl, narrow _ 253 (by omega) S.hAgreeSrc⟩
    · exact ⟨S.iMint, S.hiMint, S.hNdMint, rfl, narrow _ 170 (by omega) S.hAgreeMint⟩
    · exact ⟨S.iDst, S.hiDst, S.hNdDst, rfl, narrow _ 253 (by omega) S.hAgreeDst⟩
    · exact ⟨S.iAuth, S.hiAuth, S.hNdAuth, rfl, narrow _ 88 (by omega) S.hAgreeAuth⟩
  have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
  have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
  have hOrS : c.acctOrEmpty (metas[S.iSrc]'S.hiSrc).key = S.srcAcct := by unfold Chain.acctOrEmpty; rw [S.hSrcGet]
  have hOrD : c.acctOrEmpty (metas[S.iDst]'S.hiDst).key = S.dstAcct := by unfold Chain.acctOrEmpty; rw [S.hDstGet]
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
  rw [hOrS, hOrD, S.hSrcInit.2.1, S.hDstInit.2.1] at hDS
  have hPS := hIS.2.1; rw [hOrS, S.hSrcInit.2.1] at hPS; have hPD := hID.2.1; rw [hOrD, S.hDstInit.2.1] at hPD
  have hSD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (by omega)
  have hDD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (by omega)
  have hS64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 152 := by rw [ptr_add 64 64 (by omega), hSD]
  have hD64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst).toNat + 152 := by rw [ptr_add 64 64 (by omega), hDD]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDstNonNat : S.dstAcct.splIsNative = 0 := by
    have h109 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + 109).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst).toNat + 197 := by rw [ptr_add 109 109 (by omega), hDD]
    have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiDst S.hNdDst 109 (by rw [hOrD, S.hDstInit.2.1]; decide)
    rw [hOrD, show UInt64.ofNat 109 = 109 from rfl] at hR; unfold ChainAcct.splIsNative; rw [← hR]
    rw [← readU32_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas signers ix progId) (by omega) (fun x hx => by
      unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl
      rw [hFrame x (by omega) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) (fun hf => by rcases hf with f | f <;> (unfold inSpan at f; omega)), S.hAgreeDst x ⟨by omega, by omega⟩])]; exact hDN0
  have hWrtS : metaIsWritable metas (metas[S.iSrc]'S.hiSrc).key = true :=
    (accCallerWritable_iff_metaIsWritable c metas signers ix progId hB S.hPriv S.hiSrc S.hNdSrc).mp hSrcWrt
  have hWrtD : metaIsWritable metas (metas[S.iDst]'S.hiDst).key = true :=
    (accCallerWritable_iff_metaIsWritable c metas signers ix progId hB S.hPriv S.hiDst S.hNdDst).mp hDstWrt
  have hBalPreS : splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) = S.srcAcct.splAmount := by
    unfold splBalance SPL_TOKEN_AMOUNT_OFF ChainAcct.splAmount
    rw [readU64_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega) (fun x hx => S.hAgreeSrc x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩)]
    have hR := serializeTx_slot_readU64 c metas signers ix progId hB S.hiSrc S.hNdSrc 64 (by rw [hOrS, S.hSrcInit.2.1]; decide); rw [hOrS] at hR; exact hR
  have hBalPreD : splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) = S.dstAcct.splAmount := by
    unfold splBalance SPL_TOKEN_AMOUNT_OFF ChainAcct.splAmount
    rw [readU64_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega) (fun x hx => S.hAgreeDst x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩)]
    have hR := serializeTx_slot_readU64 c metas signers ix progId hB S.hiDst S.hNdDst 64 (by rw [hOrD, S.hDstInit.2.1]; decide); rw [hOrD] at hR; exact hR
  have hMetaS : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) x → sPost.mem x = (serializeTx c metas signers ix progId).mem x := fun x hx => by
    have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) 40 40 (by omega)
    have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) 80 80 (by omega)
    rcases hx with h | h <;> (unfold inSpanNat at h; rw [hFrame x (by omega) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) (fun hf => by rcases hf with f | f <;> (unfold inSpan at f; omega)), S.hAgreeSrc x ⟨by omega, by omega⟩])
  have hMetaD : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) x → sPost.mem x = (serializeTx c metas signers ix progId).mem x := fun x hx => by
    have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) 40 40 (by omega)
    have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) 80 80 (by omega)
    rcases hx with h | h <;> (unfold inSpanNat at h; rw [hFrame x (by omega) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) (fun hf => by rcases hf with f | f <;> (unfold inSpan at f; omega)), S.hAgreeDst x ⟨by omega, by omega⟩])
  have hNonAmtS : ∀ i < 165, SplNonAmountOff i → sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + UInt64.ofNat i) =
      (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + UInt64.ofNat i) := fun i hi hna => by
    have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)) (k := i) (by omega)
    rw [hFrame _ (by omega) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) (fun hf => by rcases hf with f | f <;> (unfold inSpan at f; rcases hna with h1 | h2 <;> omega)), S.hAgreeSrc _ ⟨by omega, by omega⟩]
  have hNonAmtD : ∀ i < 165, SplNonAmountOff i → sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + UInt64.ofNat i) =
      (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + UInt64.ofNat i) := fun i hi hna => by
    have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst)) (k := i) (by omega)
    rw [hFrame _ (by omega) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) (fun hf => by rcases hf with f | f <;> (unfold inSpan at f; rcases hna with h1 | h2 <;> omega)), S.hAgreeDst _ ⟨by omega, by omega⟩]
  have hLamNzS : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc + ABI.accLamportsOffset) ≠ 0 := by
    have h72 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) ABI.accLamportsOffset 72 (by omega)
    have hEqS := readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas signers ix progId)
      (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc + ABI.accLamportsOffset)
      (by omega) fun x hx => by
        unfold inSpan at hx
        rw [hFrame x (by omega) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) fun hf => by
          rcases hf with f | f
          · unfold inSpan at f
            omega
          · unfold inSpan at f
            omega, S.hAgreeSrc x ⟨by omega, by omega⟩]
    rw [hEqS, hIS.2.2.2.2.2.1, hOrS]
    exact hSrcLam
  have hLamNzD : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst + ABI.accLamportsOffset) ≠ 0 := by
    have h72 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) ABI.accLamportsOffset 72 (by omega)
    have hEqD := readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas signers ix progId)
      (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst + ABI.accLamportsOffset)
      (by omega) fun x hx => by
        unfold inSpan at hx
        rw [hFrame x (by omega) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) fun hf => by
          rcases hf with f | f
          · unfold inSpan at f
            omega
          · unfold inSpan at f
            omega, S.hAgreeDst x ⟨by omega, by omega⟩]
    rw [hEqD, hID.2.2.2.2.2.1, hOrD]
    exact hDstLam
  obtain ⟨src', hCS, hIS', hMS', hOS', hDOS', _, hNS', hAS'⟩ :=
    commitTx_spl_nonNative_slot_read c metas signers ix progId sPost _ S.srcAcct hB S.hSrcGet S.hSrcInit
      S.hSrcNonNat S.iSrc S.hiSrc rfl S.hNdSrc hWrtS hLamNzS hMetaS hNonAmtS
  obtain ⟨dst', hCD, hID', hMD', hOD', hDOD', _, hND', hAD'⟩ :=
    commitTx_spl_nonNative_slot_read c metas signers ix progId sPost _ S.dstAcct hB S.hDstGet S.hDstInit
      hDstNonNat S.iDst S.hiDst rfl S.hNdDst hWrtD hLamNzD hMetaD hNonAmtD
  refine ⟨⟨src', hCS, hIS', hIS'.1, hIS'.2.1, hMS', hOS', hIS'.2.2, hDOS'.trans S.hSrcDel0, hNS', by rwa [hBalPreS] at hBalLe, by rw [hAS', hSrcBal, hBalPreS]⟩,
    ⟨dst', hCD, hID', hID'.1, hID'.2.1, hMD', hOD', hID'.2.2, hDOD', hND', by rwa [hBalPreD] at hNoOv, by rw [hAD', hDstBal, hBalPreD]⟩, ?_⟩
  intro k a hkS hkD hGet hLive hAgreeK
  refine commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k a hB hGet hLive
    fun j hj hkj hndj x hx => ?_
  have hjS : j ≠ S.iSrc := fun h => hkS (by subst h; exact hkj.symm); have hjD : j ≠ S.iDst := fun h => hkD (by subst h; exact hkj.symm)
  have hIJ := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have hOrJ : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hGet]
  have hDJ1 := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj S.hiSrc hjS hndj S.hNdSrc
  have hDJ2 := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj S.hiDst hjD hndj S.hNdDst
  rw [hOrJ, hOrS, S.hSrcInit.2.1] at hDJ1; rw [hOrJ, hOrD, S.hDstInit.2.1] at hDJ2
  have hPJ40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hIJ.2.1; rw [hOrJ] at this; omega)
  unfold inSpanNat at hx
  rw [hFrame x (by have := hIJ.1; omega) (Or.inl (behindData_false_of_slot hB S.hOrig hPassed hj hndj (by have := hx.1; have := hx.2; have := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hIJ.2.1; omega); omega)
      (by rw [hOrJ]; have := hx.1; have := hx.2; have := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hIJ.2.1; omega); omega))) (fun hf => by rcases hf with f | f <;> (unfold inSpan at f; omega)), hAgreeK j hj hkj hndj x hx]

/-- **Chain-Level `commitTx` Spec for User-Signed `CPI.tokenTransferChecked`**. -/
theorem commitTx_tokenTransferChecked_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid sPost : SvmState} (S : SplTransferSlots c metas signers ix progId sMid)
    (hSrcLam : S.srcAcct.lamports ≠ 0) (hDstLam : S.dstAcct.lamports ≠ 0)
    (hHand : sMid.cpiHandler = hCpi) (hSpLo : 376 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {decimals : UInt8}
    (hOk : CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount decimals sMid = .ok () sPost) :
    (metas[S.iAuth]'S.hiAuth).key ∈ signers ∧
    (∃ src', (commitTx c metas signers sPost).accts (metas[S.iSrc]'S.hiSrc).key = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.data.size = 165 ∧
      src'.splMint = S.srcAcct.splMint ∧ src'.splOwner = S.srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splDelegateOpt = 0 ∧ src'.splIsNative = 0 ∧
      amount.toNat ≤ S.srcAcct.splAmount.toNat ∧ src'.splAmount = S.srcAcct.splAmount - amount) ∧
    (∃ dst', (commitTx c metas signers sPost).accts (metas[S.iDst]'S.hiDst).key = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.data.size = 165 ∧
      dst'.splMint = S.dstAcct.splMint ∧ dst'.splOwner = S.dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = S.dstAcct.splDelegateOpt ∧ dst'.splIsNative = 0 ∧
      S.dstAcct.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ dst'.splAmount = S.dstAcct.splAmount + amount) ∧
    (∀ (k : Pubkey) (a : ChainAcct), k ≠ (metas[S.iSrc]'S.hiSrc).key → k ≠ (metas[S.iDst]'S.hiDst).key → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + a.data.size) x →
          sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
      (commitTx c metas signers sPost).accts k = some a) := by
  rcases transfer5_slot_preconds hB S with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  rcases tokenTransferChecked_ok hPol hHand hSpLo hSpHi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hOk with
    ⟨_, _, _, hBalLe, hNoOv, hSB, hDB, _, _, _, _, _, _, _, _, _, _, _, _, hDN0, hSW, hDW, hSig, hFr⟩
  have hSigIn : (metas[S.iAuth]'S.hiAuth).key ∈ signers := by
    rcases hSig with ⟨a, hMem, hKeyEq, hSigA⟩
    have hAuthK := slot_key_eq_of_agree hB S.hiAuth S.hNdAuth (by decide) S.hAgreeAuth
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · have hK := slot_key_eq_of_agree hB S.hiSrc S.hNdSrc (by decide) S.hAgreeSrc
      rw [hK, hAuthK] at hKeyEq
      rw [← hKeyEq]
      exact (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiSrc S.hNdSrc).mp hSigA
    · have hK := slot_key_eq_of_agree hB S.hiMint S.hNdMint (by decide) S.hAgreeMint
      rw [hK, hAuthK] at hKeyEq
      rw [← hKeyEq]
      exact (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiMint S.hNdMint).mp hSigA
    · have hK := slot_key_eq_of_agree hB S.hiDst S.hNdDst (by decide) S.hAgreeDst
      rw [hK, hAuthK] at hKeyEq
      rw [← hKeyEq]
      exact (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiDst S.hNdDst).mp hSigA
    · exact (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiAuth S.hNdAuth).mp hSigA
  exact ⟨hSigIn, commitTx_splTransfer_lift hB S hSrcLam hDstLam hDN0 hSW hDW hBalLe hNoOv hSB hDB
      (fun x hx keeps hn => hFr x hx hn keeps)⟩

private theorem tokenTransferCheckedSigned_pda_auth
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid sPost : SvmState} (S : SplTransferSlots c metas signers ix progId sMid)
    (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes progId)
    (hSpLo : 449 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {decimals : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount decimals tagU32 keySeedPtr bump sMid = .ok () sPost)
    (hNotMem : (metas[S.iAuth]'S.hiAuth).key ∉ signers) :
    pdaDerive (pda3SeedsBytes tagU32 (readPubkey sMid keySeedPtr) bump) (pubkeyToBytes progId) =
      pubkeyToBytes (metas[S.iAuth]'S.hiAuth).key := by
  rcases transfer5_slot_preconds hB S with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  rcases tokenTransferCheckedSigned_ok hPol hHand hSpLo hSpHi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hSeedLo hSeedNW
    h12 h13 h14 h15 hOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPda, _⟩
  have hSig0 : ∀ a ∈ [accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc,
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint,
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst,
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth],
      accKey sMid a = accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth) →
      accCallerSigner sMid a = false := by
    intro a hMem hKeyEq
    have hAuthK := slot_key_eq_of_agree hB S.hiAuth S.hNdAuth (by decide) S.hAgreeAuth
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · have hK := slot_key_eq_of_agree hB S.hiSrc S.hNdSrc (by decide) S.hAgreeSrc
      rw [hK, hAuthK] at hKeyEq
      exact Bool.eq_false_iff.mpr fun hT =>
        hNotMem (hKeyEq ▸ (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiSrc S.hNdSrc).mp hT)
    · have hK := slot_key_eq_of_agree hB S.hiMint S.hNdMint (by decide) S.hAgreeMint
      rw [hK, hAuthK] at hKeyEq
      exact Bool.eq_false_iff.mpr fun hT =>
        hNotMem (hKeyEq ▸ (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiMint S.hNdMint).mp hT)
    · have hK := slot_key_eq_of_agree hB S.hiDst S.hNdDst (by decide) S.hAgreeDst
      rw [hK, hAuthK] at hKeyEq
      exact Bool.eq_false_iff.mpr fun hT =>
        hNotMem (hKeyEq ▸ (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiDst S.hNdDst).mp hT)
    · exact Bool.eq_false_iff.mpr fun hT =>
        hNotMem ((accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiAuth S.hNdAuth).mp hT)
  have hD := hPda hSig0
  rw [hCaller, slot_key_eq_of_agree hB S.hiAuth S.hNdAuth (by decide) S.hAgreeAuth] at hD
  exact hD

/-- **Chain-Level `commitTx` Spec for PDA-Signed `CPI.tokenTransferCheckedSigned`**. -/
theorem commitTx_tokenTransferCheckedSigned_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid sPost : SvmState} (S : SplTransferSlots c metas signers ix progId sMid)
    (hSrcLam : S.srcAcct.lamports ≠ 0) (hDstLam : S.dstAcct.lamports ≠ 0)
    (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes progId)
    (hSpLo : 449 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {decimals : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount decimals tagU32 keySeedPtr bump sMid = .ok () sPost) :
    ((metas[S.iAuth]'S.hiAuth).key ∉ signers →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey sMid keySeedPtr) bump) (pubkeyToBytes progId) =
        pubkeyToBytes (metas[S.iAuth]'S.hiAuth).key) ∧
    (∃ src', (commitTx c metas signers sPost).accts (metas[S.iSrc]'S.hiSrc).key = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.data.size = 165 ∧
      src'.splMint = S.srcAcct.splMint ∧ src'.splOwner = S.srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splDelegateOpt = 0 ∧ src'.splIsNative = 0 ∧
      amount.toNat ≤ S.srcAcct.splAmount.toNat ∧ src'.splAmount = S.srcAcct.splAmount - amount) ∧
    (∃ dst', (commitTx c metas signers sPost).accts (metas[S.iDst]'S.hiDst).key = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.data.size = 165 ∧
      dst'.splMint = S.dstAcct.splMint ∧ dst'.splOwner = S.dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = S.dstAcct.splDelegateOpt ∧ dst'.splIsNative = 0 ∧
      S.dstAcct.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ dst'.splAmount = S.dstAcct.splAmount + amount) ∧
    (∀ (k : Pubkey) (a : ChainAcct), k ≠ (metas[S.iSrc]'S.hiSrc).key →
      k ≠ (metas[S.iDst]'S.hiDst).key → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(by
          rw [txAccSpecs_length]
          exact hj)).isDup = false →
        ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + a.data.size) x →
          sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
      (commitTx c metas signers sPost).accts k = some a) := by
  rcases transfer5_slot_preconds hB S with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  rcases tokenTransferCheckedSigned_ok hPol hHand hSpLo hSpHi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      hSeedLo hSeedNW h12 h13 h14 h15 hOk with
    ⟨_, _, _, hBalLe, hNoOv, hSB, hDB, _, _, _, _, _, _, _, _, _, _, _, _, hDN0, hSW, hDW, _, hFr⟩
  exact ⟨tokenTransferCheckedSigned_pda_auth hB hPol S hHand hCaller hSpLo hSpHi hSeedLo hSeedNW hOk,
    commitTx_splTransfer_lift hB S hSrcLam hDstLam hDN0 hSW hDW hBalLe hNoOv hSB hDB
      (fun x hx keeps hn => hFr x hx hn keeps)⟩

/-- **Chain-Level Off-Curve Vault PDA Seed-Uniqueness Wrapper (`commitTx_tokenTransferCheckedSigned_pda_unique`)**. -/
theorem commitTx_tokenTransferCheckedSigned_pda_unique
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (isOffCurve : IsOffCurvePda) (hOnCurve : UserSignersOnCurve isOffCurve signers)
    {sMid sPost : SvmState} (S : SplTransferSlots c metas signers ix progId sMid)
    (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes progId)
    (hSpLo : 449 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {decimals : UInt8} {tagU32 tagExp : UInt32} {keySeedPtr : Ptr} {keyExp : Pubkey} {bump bumpExp : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOff : isOffCurve (metas[S.iAuth]'S.hiAuth).key)
    (hUniq : PdaTargetSeedUnique (metas[S.iAuth]'S.hiAuth).key (pda3SeedsBytes tagExp keyExp bumpExp) (pubkeyToBytes progId))
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount decimals tagU32 keySeedPtr bump sMid = .ok () sPost) :
    tagU32 = tagExp ∧ readPubkey sMid keySeedPtr = keyExp ∧ bump = bumpExp :=
  pda3_target_seed_unique hUniq
    (tokenTransferCheckedSigned_pda_auth hB hPol S hHand hCaller hSpLo hSpHi hSeedLo hSeedNW hOk
      fun hIn => hOnCurve _ hIn hOff)

/-! ### 5. SPL Vault Creation (`Allocate` + `Assign` + `InitializeAccount3`) -/

private def sys1SignedTail (sysProg pdaAcc : AccountView) (b dataLen pdaOff : UInt64)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  CPI.writeMeta (b + 40) pdaAcc 1 1; CPI.writeAccountInfo (b + 56) pdaAcc
  CPI.writeInstruction b (AccountView.keyPtr sysProg) (b + 40) 1 (b + 112) dataLen
  let signersArr ← mirrorWritePdaSigner3 (b + pdaOff) tagU32 keySeedPtr bump
  let rc ← sysInvokeSignedC b (b + 56) 1 signersArr 1; SolanaM.require (rc == 0) rc

private theorem pubkeyCopy_rent {dst src : Ptr} {s s' : SvmState}
    (h : pubkeyCopy dst src s = .ok () s') : s'.rent = s.rent := by
  unfold pubkeyCopy at h
  simp only [Bind.bind, SolanaM.bind, rawLoadU64, rawStoreU64] at h
  cases h
  rfl

private theorem sys1SignedTail_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {b dataLen pdaOff : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 sD s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hDH : sD.cpiHandler = s0.cpiHandler) (hDC : sD.callerProgramId = s0.callerProgramId)
    (hDPriv : sD.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hDOrig : sD.callerSlotOrigDataLens = s0.callerSlotOrigDataLens)
    (hDSp : sD.stackSp = b) (hBPos : 0 < b.toNat) (hDataLe : 112 + dataLen.toNat ≤ pdaOff.toNat)
    (hBufHi : b.toNat + pdaOff.toNat + 72 ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64) (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sD.mem x = s0.mem x)
    (hOk : sys1SignedTail sysProg pdaAcc b dataLen pdaOff tagU32 keySeedPtr bump sD = .ok () s1) :
    s1.stackSp = b ∧ s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧ s1.rent = sD.rent ∧
    ∃ (sPrep : SvmState) (proposedMem : UInt64 → UInt8),
      let info0 : CpiAccountInfo :=
        { infoPtr := b + 56, keyPtr := AccountView.keyPtr pdaAcc, lamportsPtr := pdaAcc + ABI.accLamportsOffset,
          dataLen := s0.readU64 (pdaAcc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr pdaAcc,
          ownerPtr := AccountView.ownerPtr pdaAcc, isSigner := s0.mem (pdaAcc + ABI.accIsSignerOffset) != 0,
          isWritable := s0.mem (pdaAcc + ABI.accIsWritableOffset) != 0 }
      let inv := decodeCpiInvocation sPrep.mem b (b + 56) 1 (b + pdaOff + 56) 1
        sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
        sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
        sPrep.rent sPrep.callerSlotOrigDataLens
      (∀ x, inSpanNat (b + 112) dataLen.toNat x → sPrep.mem x = sD.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
      sPrep.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sPrep.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧
      sPrep.callerProgramId = s0.callerProgramId ∧
      isSystemProgInv sPrep.mem inv ∧ cpiPrivilegesValid sPrep.mem inv = true ∧
      inv.progKeyPtr = AccountView.keyPtr sysProg ∧
      inv.dataPtr = b + 112 ∧ inv.dataLen = dataLen ∧ inv.infos = [info0] ∧
      resolveDefaultCpiInfos sPrep.mem inv = some [info0] ∧
      defaultCpiHandler sPrep.mem inv = (0, proposedMem) ∧
      (∀ a, s1.mem a =
        if cpiAddrWritable sPrep.mem proposedMem inv a (cpiModeOf sPrep inv) then
          proposedMem a
        else if cpiClears sPrep inv a then 0 else sPrep.mem a) ∧
      (accCallerSigner s0 pdaAcc = false → cpiCalleeIsSigner sPrep.mem inv 0 info0 = true →
        pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAcc) ∧
        ConcreteIsOffCurvePda (accKey s0 pdaAcc)) := by
  unfold sys1SignedTail at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM, hM, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI, hI, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sIx, hIx, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨signersArr, sPrep, hPdaW, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, s1', hSys, hReq⟩
  rcases require_ok_elim hReq with ⟨hRc0, hEq1⟩; subst hEq1; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h40 := ptr_add (b := b) 40 40 (by omega); have h56 := ptr_add (b := b) 56 56 (by omega)
  have h112 := ptr_add (b := b) 112 112 (by omega); have hPda := u64_add_toNat_noWrap (a := b) (b := pdaOff) (by omega)
  have hS_M := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM; have hS_I := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  obtain ⟨hSignArr, hPSp, hPH, hPC, _, _, hPdaBuf, hPdaOut⟩ := mirrorWritePdaSigner3_ok_spec (b + pdaOff) tagU32 keySeedPtr bump sIx sPrep signersArr (by omega) hPdaW
  subst hSignArr
  have hAbvM : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = s0.mem x := fun x hx => by
    rw [hS_M.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]; exact hDAbv x hx
  have hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => by unfold inSpanNat at hin; omega), hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]; exact hAbvM x hx
  have hRS := accHeader_eq_of_above hAccLo (by omega) hAbvM
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI) (s0 := s0) (ptr := b + 56) (acc := pdaAcc) (by omega)
    (fun x hx => by rw [hPdaOut x (fun hin => by unfold inSpanNat at hx hin; omega), hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)])
    hS_I.2.2.2.2.1 hS_I.2.2.2.2.2.1 (hS_I.2.2.2.2.2.2.1.trans hRS.1) hS_I.2.2.2.2.2.2.2.1 hS_I.2.2.2.2.2.2.2.2.1
    (hS_I.2.2.2.2.2.2.2.2.2.1.trans hRS.2.1) (hS_I.2.2.2.2.2.2.2.2.2.2.1.trans hRS.2.2)
  have hIxEq : ∀ c : UInt64, c.toNat + 8 ≤ 40 → memReadU64 sPrep.mem (b + c) = sIx.readU64 (b + c) := fun c hc => by
    have hbc := u64_add_toNat_noWrap (a := b) (b := c) (by omega); rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hPdaOut x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hDataEq : ∀ x, inSpanNat (b + 112) dataLen.toNat x → sPrep.mem x = sD.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => by unfold inSpanNat at hx hin; omega), hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
        hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega), hS_M.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)]
  obtain ⟨_, _, hPrivValid, proposedMem, hHandCall, hSp1, hHand1, hCaller1, _, hMem1, _, _⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 56) 1 (b + pdaOff + 56) 1 sPrep s1 hSys
  have hPrepSp : sPrep.stackSp = b := by rw [hPSp, hS_Ix.1, hS_I.1, hS_M.1, hDSp]
  have hPrepHand : sPrep.cpiHandler = hCpi := by rw [hPH, hS_Ix.2.1, hS_I.2.1, hS_M.2.1, hDH, hHand]
  have hPrepCaller : sPrep.callerProgramId = s0.callerProgramId := by rw [hPC, hS_Ix.2.2.1, hS_I.2.2.1, hS_M.2.2.1, hDC]
  have hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := by
    rw [mirrorWritePdaSigner3_callerSlotPrivileges hPdaW,
      writeInstruction_callerSlotPrivileges hIx,
      writeAccountInfo_callerSlotPrivileges hI,
      writeMeta_callerSlotPrivileges hM, hDPriv]
  have hPrepOrig : sPrep.callerSlotOrigDataLens = s0.callerSlotOrigDataLens := by
    rw [mirrorWritePdaSigner3_callerSlotOrigDataLens hPdaW,
      writeInstruction_callerSlotOrigDataLens hIx,
      writeAccountInfo_callerSlotOrigDataLens hI,
      writeMeta_callerSlotOrigDataLens hM, hDOrig]
  let inv := decodeCpiInvocation sPrep.mem b (b + 56) 1 (b + pdaOff + 56) 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    show memReadU64 sPrep.mem b = _; rw [show b = b + 0 from (u64_add_0 b).symm, hIxEq 0 (by decide), u64_add_0]; exact hS_Ix.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 112 := (hIxEq 24 (by decide)).trans hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = dataLen := (hIxEq 32 (by decide)).trans hS_Ix.2.2.2.2.2.2.2.2.1
  let info0 : CpiAccountInfo :=
    { infoPtr := b + 56, keyPtr := AccountView.keyPtr pdaAcc, lamportsPtr := pdaAcc + ABI.accLamportsOffset,
      dataLen := s0.readU64 (pdaAcc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr pdaAcc, ownerPtr := AccountView.ownerPtr pdaAcc,
      isSigner := s0.mem (pdaAcc + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (pdaAcc + ABI.accIsWritableOffset) != 0 }
  have hInvInfos : inv.infos = [info0] := by
    show decodeCpiInfos sPrep.mem (b + 56) 1 = _
    unfold decodeCpiInfos
    rw [hInfo0]
    rfl
  have hInvMPtr : inv.metasPtr = b + 40 := (hIxEq 8 (by decide)).trans hS_Ix.2.2.2.2.2.1
  have hInvMLen : inv.metasLen = 1 := (hIxEq 16 (by decide)).trans hS_Ix.2.2.2.2.2.2.1
  have hMPtrNe0 : inv.metasPtr ≠ 0 := by
    rw [hInvMPtr]
    intro h0
    have := congrArg UInt64.toNat h0
    have h0n : (0 : UInt64).toNat = 0 := rfl
    omega
  have hMeta0 : memReadU64 sPrep.mem inv.metasPtr = AccountView.keyPtr pdaAcc := by
    rw [hInvMPtr, memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM) (by omega) fun x hx => ?_).trans hS_M.2.2.2.2.1
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hPdaOut x (fun hin => by unfold inSpanNat at hin; omega),
        hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
  have hInvRes : resolveDefaultCpiInfos sPrep.mem inv = some [info0] :=
    resolveDefaultCpiInfos_metas1 sPrep.mem inv info0 [] hInvInfos hInvMLen hMPtrNe0
      (by rw [hMeta0]; exact memEq32_self sPrep.mem (AccountView.keyPtr pdaAcc))
  have hProgSys : isSystemProgInv sPrep.mem inv := by
    rw [isSystemProgInv_iff_readPubkey sPrep inv, hInvProg]; exact (key_eq_abv sysProg hSysLo hSysNW hAbv).trans hSysId
  have hDefOk : defaultCpiHandler sPrep.mem inv = (0, proposedMem) := by
    rw [hPrepHand] at hHandCall
    exact (hPol.1 sPrep.mem inv (Or.inr hProgSys)).symm.trans hHandCall
  have hRent1 : s1.rent = sD.rent :=
    (sysInvokeSignedC_rent _ _ _ _ _ _ _ hSys).trans
      ((mirrorWritePdaSigner3_rent hPdaW).trans ((writeInstruction_rent hIx).trans
        ((writeAccountInfo_rent hI).trans (writeMeta_rent hM))))
  refine ⟨hSp1.trans hPrepSp, hHand1.trans (hPrepHand.trans hHand.symm), hCaller1.trans hPrepCaller, hRent1,
    sPrep, proposedMem,
    hDataEq, hAbv, hPrepPriv, hPrepOrig, hPrepCaller, hProgSys, hPrivValid, hInvProg, hInvDP, hInvDL, hInvInfos, hInvRes, hDefOk, hMem1,
    fun hNotSig hS0 => ?_⟩
  have hF := accCallerSigner_false_of_cpi (s0 := s0) (sPrep := sPrep)
    (info := info0) rfl rfl hAccLo (by omega) hAbv hNotSig
  have hF' : (cpiCallerPrivileges inv.callerSlotPrivileges sPrep.mem info0).1 = false := by
    change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem info0).1 = false
    rw [hPrepPriv]
    exact hF
  have hSd := signedBySeeds_of_cpi_nonSigner hF' hS0
  rw [show inv.callerProgramId = s0.callerProgramId from hPrepCaller] at hSd
  exact pda3_derive_from_buf (s := sPrep) (s0 := s0) (by omega) (by omega) hSeedLo hSeedNW
    (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) hAbv hPdaBuf hSd

/-- The step leaves the original data lengths, which `BehindData` reads. -/
def KeepsLens {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r t, m s = .ok r t → t.callerSlotOrigDataLens = s.callerSlotOrigDataLens

private theorem keepsLens_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (first : KeepsLens m)
    (rest : ∀ a, KeepsLens (f a)) : KeepsLens (m >>= f) := fun s r t run => by
  obtain ⟨a, u, one, two⟩ := (bind_ok_iff _ _ _ _ _).mp run
  exact (rest a u r t two).trans (first s a u one)

private theorem stackAlloc_lens (n : UInt64) : KeepsLens (stackAlloc n) := fun s r t run => by
  unfold stackAlloc at run
  repeat' split at run
  all_goals cases run
  all_goals rfl

private theorem sysInvoke_lens (ip ap al sp sl : UInt64) : KeepsLens (sysInvokeSignedC ip ap al sp sl) :=
    fun s r t run => by
  change sysInvokeSignedC ip ap al sp sl s = .ok r t at run
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    iterate 6
      split at run
      · cases run
    cases run
    rfl

private theorem require_lens (b : Bool) (code : UInt64) : KeepsLens (SolanaM.require b code) := fun _ _ _ run =>
  (require_ok_elim run).2 ▸ rfl

private theorem pubkeyCopy_lens (d a : Ptr) : KeepsLens (pubkeyCopy d a) := fun s r t run => by
  unfold pubkeyCopy at run
  simp only [Bind.bind, SolanaM.bind, rawLoadU64, rawStoreU64] at run
  cases run
  rfl

private theorem storeU8_lens (p o : UInt64) (v : UInt8) : KeepsLens (storeU8 p o v) := fun s r t run => by
  unfold storeU8 rawStoreU8 at run
  cases run
  rfl

private theorem storeU32_lens (p o : UInt64) (v : UInt32) : KeepsLens (storeU32 p o v) := fun s r t run => by
  unfold storeU32 rawStoreU32 at run
  cases run
  rfl

private theorem storeU64_lens (p o v : UInt64) : KeepsLens (storeU64 p o v) := fun s r t run => by
  unfold storeU64 rawStoreU64 at run
  cases run
  rfl

private theorem writeMeta_lens (m : Ptr) (a : AccountView) (w sg : UInt8) : KeepsLens (CPI.writeMeta m a w sg) :=
  fun _ _ _ run => writeMeta_callerSlotOrigDataLens run

private theorem writeAccountInfo_lens (p : Ptr) (a : AccountView) : KeepsLens (CPI.writeAccountInfo p a) :=
  fun _ _ _ run => writeAccountInfo_callerSlotOrigDataLens run

private theorem writeInstruction_lens (ix pk mp nm dp dl : UInt64) :
    KeepsLens (CPI.writeInstruction ix pk mp nm dp dl) := fun _ _ _ run => writeInstruction_callerSlotOrigDataLens run

private theorem mirrorWritePdaSigner3_lens (sbuf : Ptr) (tag : UInt32) (seed : Ptr) (bump : UInt8) :
    KeepsLens (mirrorWritePdaSigner3 sbuf tag seed bump) := fun _ _ _ run =>
  mirrorWritePdaSigner3_callerSlotOrigDataLens run

/-- Each step of the compiled calls below is a stack allocation, a store, a call or a `require`. -/
local macro "keeps_lens" : tactic => `(tactic|
  repeat' with_reducible first
    | exact stackAlloc_lens _
    | exact storeU8_lens _ _ _
    | exact storeU32_lens _ _ _
    | exact storeU64_lens _ _ _
    | exact pubkeyCopy_lens _ _
    | exact sysInvoke_lens _ _ _ _ _
    | exact require_lens _ _
    | exact writeMeta_lens _ _ _ _
    | exact writeAccountInfo_lens _ _
    | exact writeInstruction_lens _ _ _ _ _ _
    | exact mirrorWritePdaSigner3_lens _ _ _ _
    | refine keepsLens_bind ?_ (fun _ => ?_))

private theorem sys1SignedTail_lens {sysProg pdaAcc : AccountView} {b dataLen pdaOff : UInt64} {tagU32 : UInt32}
    {keySeedPtr : Ptr} {bump : UInt8} :
    KeepsLens (sys1SignedTail sysProg pdaAcc b dataLen pdaOff tagU32 keySeedPtr bump) := by
  unfold sys1SignedTail
  keeps_lens

theorem systemAllocateSigned_lens {sysProg pdaAcc : AccountView} {space : UInt64} {tagU32 : UInt32}
    {keySeedPtr : Ptr} {bump : UInt8} :
    KeepsLens (CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump) := by
  have hDef : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump =
      (do let buf ← stackAlloc 200; storeU32 (buf + 112) 0 8; storeU64 (buf + 112) 4 space
          sys1SignedTail sysProg pdaAcc buf 12 128 tagU32 keySeedPtr bump) := rfl
  rw [hDef]
  iterate 3
    refine keepsLens_bind (by keeps_lens) (fun _ => ?_)
  exact sys1SignedTail_lens

theorem systemAssignSigned_lens {sysProg pdaAcc : AccountView} {newOwnerKeyPtr : Ptr} {tagU32 : UInt32}
    {keySeedPtr : Ptr} {bump : UInt8} :
    KeepsLens (CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump) := by
  have hDef : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump =
      (do let buf ← stackAlloc 224; storeU32 (buf + 112) 0 1; pubkeyCopy (buf + 112 + 4) newOwnerKeyPtr
          sys1SignedTail sysProg pdaAcc buf 36 152 tagU32 keySeedPtr bump) := rfl
  rw [hDef]
  iterate 3
    refine keepsLens_bind (by keeps_lens) (fun _ => ?_)
  exact sys1SignedTail_lens

/-- **Compiled `CPI.systemAllocateSigned` Full State-Level Spec (with Agave Off-Curve Certification)**:
    Returns stack/handler/caller preservation, pre-allocation `dataLen = 0` & System ownership,
    post-allocation `dataLen = space` & zeroed data, frame outside `dataLen`/`data`, AND when
    `pdaAcc` is NOT a transaction signer, BOTH exact `pdaDerive` equality AND `ConcreteIsOffCurvePda`! -/
theorem systemAllocateSigned_ok_spec
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {space : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 201 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64) (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 + space.toNat < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump s0 = .ok () s1) :
    s1.stackSp = s0.stackSp - 200 ∧ s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧
    s0.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 ∧ accOwner s0 pdaAcc = systemProgId ∧
    accCallerWritable s0 pdaAcc = true ∧
    s1.readU64 (pdaAcc + ABI.accDataLenOffset) = space ∧
    (∀ x : UInt64, inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x → s1.mem x = 0) ∧
    (accCallerSigner s0 pdaAcc = false →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAcc) ∧
      ConcreteIsOffCurvePda (accKey s0 pdaAcc)) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (pdaAcc + ABI.accDataLenOffset) 8 x →
      ¬ inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x →
      BehindData s0 [pdaAcc] x = false → s1.mem x = s0.mem x) ∧
    s1.rent = s0.rent := by
  have hDef : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump =
      (do let buf ← stackAlloc 200; storeU32 (buf + 112) 0 8; storeU64 (buf + 112) 4 space
          sys1SignedTail sysProg pdaAcc buf 12 128 tagU32 keySeedPtr bump) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, sA, hAlloc, hOk⟩
  have h200 : (200 : UInt64).toNat = 200 := rfl; have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨hBufEq, hBufHi, hsA⟩ := stackAlloc_ok (n := 200) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩; have hsD0 := storeU32_ok_elim hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hTail⟩; have hsD1 := storeU64_ok_elim hD1
  have h112 := ptr_add (b := b) 112 112 (by omega); have h116 : (b + 112 + 4).toNat = b.toNat + 116 := by rw [ptr_add 4 4 (by omega), h112]
  have h56 := ptr_add (b := b) 56 56 (by omega); have h72 : (b + 56 + 16).toNat = b.toNat + 72 := by rw [ptr_add 16 16 (by omega), h56]
  have hWD : ∀ x, ¬ inSpanNat (b + 112) 12 x → sD1.mem x = s0.mem x := fun x hx => by
    rw [hsD1, hsD0, hsA, u64_add_0,
        mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩),
        mem_writeU32_outside _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)]
  have h12 : (12 : UInt64).toNat = 12 := rfl; have h128 : (128 : UInt64).toNat = 128 := rfl
  have hDEqState : sD1.cpiHandler = s0.cpiHandler ∧ sD1.callerProgramId = s0.callerProgramId ∧
      sD1.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sD1.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧ sD1.stackSp = b ∧ sD1.rent = s0.rent := by
    rw [hsD1, hsD0, hsA]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hSp1, hH1, hC1, hRentTail, sPrep, proposedMem, hDataEq, hAbv, hPrepPriv, hPrepOrig, hPrepCaller, hProgSys, hPrivValid,
      hInvProg, hInvDP, hInvDL, hInvInfos, hInvRes, hDefOk, hMem1, hPdaFn⟩ :=
    sys1SignedTail_ok hPol hHand hDEqState.1 hDEqState.2.1 hDEqState.2.2.1 hDEqState.2.2.2.1 hDEqState.2.2.2.2.1
      (by omega) (by omega) (by omega) hSysLo hSysNW hSysId hAccLo (by omega) hSeedLo hSeedNW
      (stack_preserves_above_accLo (by omega) hWD) hTail
  have hOp8 : memReadU32 sPrep.mem (b + 112) = 8 := by
    show sPrep.readU32 _ = 8
    rw [readU32_eq_of_memEqRange (s1 := sPrep) (s2 := sD0) (by omega) (fun x hx => by
      unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl
      rw [hDataEq x ⟨by omega, by omega⟩, hsD1, mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega)]),
      hsD0, u64_add_0, readU32_writeU32_same]
  have hSpace : memReadU64 sPrep.mem (b + 112 + 4) = space := by
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx =>
      hDataEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩), hsD1, SvmState.readU64_writeU64_same]
  have hLam8 : pdaAcc + ABI.accLamportsOffset + 8 = pdaAcc + ABI.accDataLenOffset := by rw [u64_add_assoc]; rfl
  have hAccD := dataPtr_toNat_of_lt (a := pdaAcc) (by omega); have h80 := ptr_add (b := pdaAcc) ABI.accDataLenOffset 80 (by omega)
  let inv := decodeCpiInvocation sPrep.mem b (b + 56) 1 (b + 128 + 56) 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  change inv.dataPtr = _ at hInvDP; change inv.dataLen = _ at hInvDL; change inv.infos = _ at hInvInfos
  have hClears : ∀ x, BehindData s0 [pdaAcc] x = false → cpiClears sPrep inv x = false := fun x clear => by
    refine cpiClears_false_of_behindData hAbv hPrepCaller hPrepOrig (fun info member => ?_) (fun acc listed => ?_) clear
    · change info ∈ inv.infos at member
      rw [hInvInfos, List.mem_singleton] at member
      subst member
      exact ⟨pdaAcc, List.mem_singleton.mpr rfl, rfl, rfl, rfl, rfl⟩
    · rw [List.mem_singleton] at listed
      subst listed
      exact ⟨hAccLo, by omega⟩
  change resolveDefaultCpiInfos sPrep.mem inv = _ at hInvRes
  change defaultCpiHandler sPrep.mem inv = (0, proposedMem) at hDefOk
  rcases defaultCpiHandler_systemAllocate_frame_ok sPrep.mem proposedMem inv _ [] hProgSys (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp8) hInvRes
    (by dsimp only; omega) (by dsimp only; rw [hLam8]; omega) (by dsimp only; rw [hInvDP, hSpace]; omega) hDefOk with ⟨hS0, hW0, hLen0, hOwn0, hSpLe, _, hZero, hFr⟩
  rw [hInvDP, hSpace] at hSpLe hZero hFr
  have hPropEq : proposedMem = memZeroBytes (memWriteU64 (memWriteU64 sPrep.mem (b + 56 + 16) space) (pdaAcc + ABI.accDataLenOffset) space) (AccountView.dataPtr pdaAcc) space.toNat := by
    have hSysB : ((memReadU64 sPrep.mem inv.progKeyPtr ||| memReadU64 sPrep.mem (inv.progKeyPtr + 8) |||
        memReadU64 sPrep.mem (inv.progKeyPtr + 16) ||| memReadU64 sPrep.mem (inv.progKeyPtr + 24)) == 0) = true := hProgSys
    unfold defaultCpiHandler at hDefOk
    simp only [hSysB, hInvDL, hInvDP, hOp8, hInvRes, hSpace, hLam8, Bool.false_eq_true, ↓reduceIte,
      show ¬ ((12 : UInt64) < 4) by decide, show ¬ ((12 : UInt64) < 12) by decide,
      show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide] at hDefOk
    split at hDefOk
    · cases hDefOk
    · cases hDefOk; rfl
  have hInfo16Prop : memReadU64 proposedMem (b + 56 + 16) = space := by
    rw [hPropEq]
    exact (memReadU64_eq_of_span (by omega) fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      exact (memZeroBytes_outside _ _ x _ (by omega) (fun hin => by unfold inSpanNat at hin; omega)).trans
        (memWriteU64_outside _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega))).trans
      (memReadU64_writeU64_same sPrep.mem (b + 56 + 16) space)
  have hDLProp : memReadU64 proposedMem (pdaAcc + ABI.accDataLenOffset) = space := by
    rw [hPropEq]
    exact (memReadU64_eq_of_span (by omega) fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      exact memZeroBytes_outside _ _ x _ (by omega) (fun hin => by unfold inSpanNat at hin; omega)).trans
      (memReadU64_writeU64_same _ (pdaAcc + ABI.accDataLenOffset) space)
  have hOwnSys : memEq32 sPrep.mem (AccountView.ownerPtr pdaAcc) inv.progKeyPtr = true := by
    rw [memEq32_iff_readPubkey sPrep, hInvProg]; exact ((memIsZero32_iff_readPubkey sPrep _).mp hOwn0).trans ((key_eq_abv sysProg hSysLo hSysNW hAbv).trans hSysId).symm
  have hWrtMeta := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 _ hW0
  have hW0' : (cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem
      { infoPtr := b + 56, keyPtr := AccountView.keyPtr pdaAcc,
        lamportsPtr := pdaAcc + ABI.accLamportsOffset,
        dataLen := s0.readU64 (pdaAcc + ABI.accDataLenOffset),
        dataPtr := AccountView.dataPtr pdaAcc, ownerPtr := AccountView.ownerPtr pdaAcc,
        isSigner := s0.mem (pdaAcc + ABI.accIsSignerOffset) != 0,
        isWritable := s0.mem (pdaAcc + ABI.accIsWritableOffset) != 0 }).2 = true := by
    have hw := writable_nz_of_cpi hW0
    change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).2 = true at hw
    rwa [hPrepPriv] at hw
  refine ⟨hSp1.trans hBufEq, hH1, hC1, hLen0,
    (owner_eq_abv pdaAcc hAccLo (by omega) hAbv).symm.trans ((memIsZero32_iff_readPubkey sPrep _).mp hOwn0),
    accCallerWritable_of_cpi rfl rfl hAccLo (by omega) hAbv hW0', ?_, ?_, fun hNotSig => hPdaFn hNotSig hS0, ?_,
    hRentTail.trans hDEqState.2.2.2.2.2⟩
  · rw [readU64_eq_of_memEqRange (s1 := s1) (s2 := { SvmState.empty with mem := proposedMem }) (by omega) fun x hx => by
      rw [hMem1 x]
      unfold inSpan at hx
      have : (8 : UInt64).toNat = 8 := rfl
      have hIn : x - (pdaAcc + ABI.accLamportsOffset + 8) < 8 := by
        rw [hLam8]
        exact UInt64.lt_iff_toNat_lt.mpr (by
          rw [u64_sub_toNat_noWrap (by omega)]
          omega)
      rw [cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_dataLen sPrep.mem proposedMem inv _ x
        (mem_cpiActiveInfos_of_writable_head sPrep.mem inv _ [] hInvInfos hPrivValid hWrtMeta)
        hWrtMeta hOwnSys hIn)]
      rfl]
    exact hDLProp
  · intro x hx
    rw [hMem1 x]
    have hIn : x - AccountView.dataPtr pdaAcc < space := by
      unfold inSpanNat at hx
      exact UInt64.lt_iff_toNat_lt.mpr (by
        rw [u64_sub_toNat_noWrap (by omega)]
        omega)
    rw [cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_alloc_data
      sPrep.mem proposedMem inv _ space x
      (mem_cpiActiveInfos_of_writable_head sPrep.mem inv _ [] hInvInfos hPrivValid hWrtMeta)
      hWrtMeta hOwnSys hLen0 hInfo16Prop hSpLe hIn)]
    exact hZero x hx
  · intro x hx hNotDL hNotData clear; rw [hMem1 x]; split
    · rw [hFr x (fun hor => hor.elim (fun h1 => by unfold inSpan at h1; dsimp only at h1; have : (8 : UInt64).toNat = 8 := rfl; omega)
        (fun h23 => h23.elim (fun h2 => by rw [hLam8] at h2; exact hNotDL h2) hNotData))]; exact hAbv x hx
    · rw [ite_eq_right (by rw [hClears x clear]; decide)]; exact hAbv x hx

/-- **Compiled `CPI.systemAllocateSigned` State-Level Spec** (backwards-compatible projection of
    `systemAllocateSigned_ok_spec`). -/
theorem systemAllocateSigned_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {space : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 201 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64) (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 + space.toNat < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump s0 = .ok () s1) :
    s1.stackSp = s0.stackSp - 200 ∧ s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧
    s0.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 ∧ accOwner s0 pdaAcc = systemProgId ∧
    accCallerWritable s0 pdaAcc = true ∧
    s1.readU64 (pdaAcc + ABI.accDataLenOffset) = space ∧
    (∀ x : UInt64, inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x → s1.mem x = 0) ∧
    (accCallerSigner s0 pdaAcc = false →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAcc)) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (pdaAcc + ABI.accDataLenOffset) 8 x →
      ¬ inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x → BehindData s0 [pdaAcc] x = false → s1.mem x = s0.mem x) ∧
    s1.rent = s0.rent := by
  rcases systemAllocateSigned_ok_spec hPol hHand hSpLo hSpHi hSysLo hSysNW hSysId hAccLo hAccNW hSeedLo hSeedNW hOk with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, hPda, hFr, hRent⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun hNS => (hPda hNS).1, hFr, hRent⟩

/-- **One-Line `CPI.systemAllocateSigned` PDA + Off-Curve Extractor (`cpi_systemAllocateSigned_implies_pda_and_offCurve`)**:
    When `pdaAcc` is NOT a transaction signer, a succeeding `CPI.systemAllocateSigned` provably
    derives `accKey s0 pdaAcc` from `(tagU32, keySeedPtr, bump)` AND certifies it OFF the Ed25519
    curve (`ConcreteIsOffCurvePda`). -/
theorem cpi_systemAllocateSigned_implies_pda_and_offCurve
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {space : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 201 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64) (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 + space.toNat < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hNotSig : accCallerSigner s0 pdaAcc = false)
    (hOk : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump s0 = .ok () s1) :
    pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAcc) ∧
    ConcreteIsOffCurvePda (accKey s0 pdaAcc) :=
  (systemAllocateSigned_ok_spec hPol hHand hSpLo hSpHi hSysLo hSysNW hSysId hAccLo hAccNW hSeedLo hSeedNW hOk).2.2.2.2.2.2.2.2.1 hNotSig

/-- **Compiled `CPI.systemAssignSigned` Full State-Level Spec (with Agave Off-Curve Certification)**:
    Returns stack/handler/caller preservation, post-owner equality, frame outside `ownerPtr`, AND
    when `accOwner s0 pdaAcc ≠ readPubkey s0 newOwnerKeyPtr` and `pdaAcc` is NOT a transaction signer,
    BOTH exact `pdaDerive` equality AND `ConcreteIsOffCurvePda`! -/
theorem systemAssignSigned_ok_spec
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {newOwnerKeyPtr : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 225 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64) (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 < 2 ^ 64)
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat) (hNewNW : newOwnerKeyPtr.toNat + 32 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump s0 = .ok () s1) :
    s1.stackSp = s0.stackSp - 224 ∧ s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧
    accOwner s1 pdaAcc = readPubkey s0 newOwnerKeyPtr ∧
    (accOwner s0 pdaAcc ≠ readPubkey s0 newOwnerKeyPtr →
      accOwner s0 pdaAcc = systemProgId ∧ accCallerWritable s0 pdaAcc = true ∧
      (accCallerSigner s0 pdaAcc = false →
        pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAcc) ∧
        ConcreteIsOffCurvePda (accKey s0 pdaAcc))) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.ownerPtr pdaAcc) 32 x → BehindData s0 [pdaAcc] x = false → s1.mem x = s0.mem x) ∧
    s1.rent = s0.rent := by
  have hDef : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump =
      (do let buf ← stackAlloc 224; storeU32 (buf + 112) 0 1; pubkeyCopy (buf + 112 + 4) newOwnerKeyPtr
          sys1SignedTail sysProg pdaAcc buf 36 152 tagU32 keySeedPtr bump) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, sA, hAlloc, hOk⟩
  have h224 : (224 : UInt64).toNat = 224 := rfl; have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨hBufEq, hBufHi, hsA⟩ := stackAlloc_ok (n := 224) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩; have hsD0 := storeU32_ok_elim hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hTail⟩
  have h112 := ptr_add (b := b) 112 112 (by omega); have h116 : (b + 112 + 4).toNat = b.toNat + 116 := by rw [ptr_add 4 4 (by omega), h112]
  have hsD1 := (pubkeyCopy_ok_iff (b + 112 + 4) newOwnerKeyPtr sD0 sD1 (by unfold spansDisjoint; have : (32 : UInt64).toNat = 32 := rfl; left; omega) (by omega) (by omega)).mp hD1
  have hWD : ∀ x, ¬ inSpanNat (b + 112) 36 x → sD1.mem x = s0.mem x := fun x hx => by
    rw [hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (32 : UInt64).toNat = 32 := rfl; omega⟩),
        hsD0, hsA, u64_add_0, mem_writeU32_outside _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)]
  have h36 : (36 : UInt64).toNat = 36 := rfl; have h152 : (152 : UInt64).toNat = 152 := rfl
  have hDEqState : sD1.cpiHandler = s0.cpiHandler ∧ sD1.callerProgramId = s0.callerProgramId ∧
      sD1.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sD1.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧ sD1.stackSp = b := by
    rw [hsD1, hsD0, hsA]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hRentD1 : sD1.rent = s0.rent := by
    rw [pubkeyCopy_rent hD1, hsD0, hsA]
    rfl
  obtain ⟨hSp1, hH1, hC1, hRentTail, sPrep, proposedMem, hDataEq, hAbv, hPrepPriv, hPrepOrig, hPrepCaller, hProgSys, hPrivValid,
      hInvProg, hInvDP, hInvDL, hInvInfos, hInvRes, hDefOk, hMem1, hPdaFn⟩ :=
    sys1SignedTail_ok hPol hHand hDEqState.1 hDEqState.2.1 hDEqState.2.2.1 hDEqState.2.2.2.1 hDEqState.2.2.2.2
      (by omega) (by omega) (by omega) hSysLo hSysNW hSysId hAccLo hAccNW hSeedLo hSeedNW
      (stack_preserves_above_accLo (by omega) hWD) hTail
  have hOp1 : memReadU32 sPrep.mem (b + 112) = 1 := by
    show sPrep.readU32 _ = 1
    rw [readU32_eq_of_memEqRange (s1 := sPrep) (s2 := sD0) (by omega) (fun x hx => by
      unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl
      rw [hDataEq x ⟨by omega, by omega⟩, hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega)]),
      hsD0, u64_add_0, readU32_writeU32_same]
  have hDataOwner : readPubkey sPrep (b + 112 + 4) = readPubkey s0 newOwnerKeyPtr := by
    rw [readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx =>
      hDataEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega⟩),
      hsD1, readPubkey_writePubkey_same _ _ _ (by omega),
      readPubkey_eq_of_memEqRange (s1 := sD0) (s2 := s0) (by omega) (fun x hx => by
        rw [hsD0, hsA, u64_add_0, mem_writeU32_outside _ _ x _ (by omega) (fun hin => by unfold inSpan at hx hin; have : (4 : UInt64).toNat = 4 := rfl; omega)])]
  have hOwnN := ownerPtr_toNat_of_lt (a := pdaAcc) (by omega)
  have hOwnPrep : readPubkey sPrep (AccountView.ownerPtr pdaAcc) = accOwner s0 pdaAcc := owner_eq_abv pdaAcc hAccLo hAccNW hAbv
  let inv := decodeCpiInvocation sPrep.mem b (b + 56) 1 (b + 152 + 56) 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  change inv.dataPtr = _ at hInvDP; change inv.dataLen = _ at hInvDL; change inv.infos = _ at hInvInfos
  have hClears : ∀ x, BehindData s0 [pdaAcc] x = false → cpiClears sPrep inv x = false := fun x clear => by
    refine cpiClears_false_of_behindData hAbv hPrepCaller hPrepOrig (fun info member => ?_) (fun acc listed => ?_) clear
    · change info ∈ inv.infos at member
      rw [hInvInfos, List.mem_singleton] at member
      subst member
      exact ⟨pdaAcc, List.mem_singleton.mpr rfl, rfl, rfl, rfl, rfl⟩
    · rw [List.mem_singleton] at listed
      subst listed
      exact ⟨hAccLo, by omega⟩
  change resolveDefaultCpiInfos sPrep.mem inv = _ at hInvRes
  change defaultCpiHandler sPrep.mem inv = (0, proposedMem) at hDefOk
  by_cases hSame : memEq32 sPrep.mem (AccountView.ownerPtr pdaAcc) (b + 112 + 4) = true
  · have hEqOwn : accOwner s0 pdaAcc = readPubkey s0 newOwnerKeyPtr := by
      have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hSame; rw [hOwnPrep, hDataOwner] at h1; exact h1
    have hPropSame : proposedMem = sPrep.mem := by
      have hSysB : ((memReadU64 sPrep.mem inv.progKeyPtr ||| memReadU64 sPrep.mem (inv.progKeyPtr + 8) |||
          memReadU64 sPrep.mem (inv.progKeyPtr + 16) ||| memReadU64 sPrep.mem (inv.progKeyPtr + 24)) == 0) = true := hProgSys
      unfold defaultCpiHandler at hDefOk
      simp only [hSysB, hInvDL, hInvDP, hOp1, hInvRes, hSame, Bool.false_eq_true, ↓reduceIte,
        show ¬ ((36 : UInt64) < 4) by decide, show ¬ ((36 : UInt64) < 36) by decide,
        show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide, show ((1 : UInt32) == 1) = true by decide] at hDefOk
      cases hDefOk; rfl
    have hMemEq : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → BehindData s0 [pdaAcc] x = false → s1.mem x = s0.mem x :=
        fun x hx clear => by
      rw [hMem1 x]; split
      · rw [hPropSame]; exact hAbv x hx
      · rw [ite_eq_right (by rw [hClears x clear]; decide)]; exact hAbv x hx
    have hOwner : accOwner s1 pdaAcc = accOwner s0 pdaAcc := by
      have h40 : (AccountView.ownerPtr pdaAcc).toNat = pdaAcc.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
      refine readPubkey_eq_of_memEqRange (by omega) fun x inside => ?_
      unfold inSpan at inside
      have : (32 : UInt64).toNat = 32 := rfl
      exact hMemEq x (by omega) (behindData_below_data s0 pdaAcc (by omega) (by omega))
    exact ⟨hSp1.trans hBufEq, hH1, hC1, hOwner.trans hEqOwn,
      fun hne => absurd hEqOwn hne, fun x hx _ clear => hMemEq x hx clear, hRentTail.trans hRentD1⟩
  · have hNotSame : memEq32 sPrep.mem (AccountView.ownerPtr pdaAcc) (b + 112 + 4) = false := Bool.eq_false_iff.mpr hSame
    rcases defaultCpiHandler_systemAssign_exact_ok sPrep.mem proposedMem inv _ [] hProgSys (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp1) hInvRes hDefOk with
      ⟨hSame', _⟩ | ⟨hS0, hW0, hOwn0, _, hFr⟩
    · rw [hInvDP] at hSame'; exact absurd hSame' hSame
    have hOwnSys : memEq32 sPrep.mem (AccountView.ownerPtr pdaAcc) inv.progKeyPtr = true := by
      rw [memEq32_iff_readPubkey sPrep, hInvProg]; exact ((memIsZero32_iff_readPubkey sPrep _).mp hOwn0).trans ((key_eq_abv sysProg hSysLo hSysNW hAbv).trans hSysId).symm
    have hPropCopy : proposedMem = memCopyBytes sPrep.mem (AccountView.ownerPtr pdaAcc) (b + 112 + 4) 32 := by
      have hSysB : ((memReadU64 sPrep.mem inv.progKeyPtr ||| memReadU64 sPrep.mem (inv.progKeyPtr + 8) |||
          memReadU64 sPrep.mem (inv.progKeyPtr + 16) ||| memReadU64 sPrep.mem (inv.progKeyPtr + 24)) == 0) = true := hProgSys
      unfold defaultCpiHandler at hDefOk
      simp only [hSysB, hInvDL, hInvDP, hOp1, hInvRes, hNotSame, Bool.false_eq_true, ↓reduceIte,
        show ¬ ((36 : UInt64) < 4) by decide, show ¬ ((36 : UInt64) < 36) by decide,
        show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide, show ((1 : UInt32) == 1) = true by decide] at hDefOk
      split at hDefOk
      · cases hDefOk
      · cases hDefOk; rfl
    have hWrtMeta := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 _ hW0
    have hW0' : (cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem
        { infoPtr := b + 56, keyPtr := AccountView.keyPtr pdaAcc,
          lamportsPtr := pdaAcc + ABI.accLamportsOffset,
          dataLen := s0.readU64 (pdaAcc + ABI.accDataLenOffset),
          dataPtr := AccountView.dataPtr pdaAcc, ownerPtr := AccountView.ownerPtr pdaAcc,
          isSigner := s0.mem (pdaAcc + ABI.accIsSignerOffset) != 0,
          isWritable := s0.mem (pdaAcc + ABI.accIsWritableOffset) != 0 }).2 = true := by
      have hw := writable_nz_of_cpi hW0
      change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).2 = true at hw
      rwa [hPrepPriv] at hw
    refine ⟨hSp1.trans hBufEq, hH1, hC1, ?_,
      fun _ => ⟨hOwnPrep.symm.trans ((memIsZero32_iff_readPubkey sPrep _).mp hOwn0),
        accCallerWritable_of_cpi rfl rfl hAccLo (by omega) hAbv hW0', fun hNotSig => hPdaFn hNotSig hS0⟩,
      fun x hx hNotOwn clear => ?_, hRentTail.trans hRentD1⟩
    · refine (readPubkey_eq_of_32bytes (s1 := s1) (s2 := sPrep) (by omega) (by omega) fun i hi => ?_).trans hDataOwner
      have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.ownerPtr pdaAcc) (k := i) (by omega)
      have hDiff : AccountView.ownerPtr pdaAcc + UInt64.ofNat i - AccountView.ownerPtr pdaAcc = UInt64.ofNat i := by
        apply UInt64.toNat_inj.mp; rw [u64_sub_toNat_noWrap (by omega), hAi, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
      have hIn32 : AccountView.ownerPtr pdaAcc + UInt64.ofNat i - AccountView.ownerPtr pdaAcc < 32 := by
        rw [hDiff]; exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
      rw [hMem1 _]
      rw [cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_owner sPrep.mem proposedMem inv _ _
        (mem_cpiActiveInfos_of_writable_head sPrep.mem inv _ [] hInvInfos hPrivValid hWrtMeta)
        hWrtMeta hOwnSys hIn32)]
      have hMod : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [hPropCopy]; unfold memCopyBytes; rw [hDiff]; simp only [hMod, hi, ↓reduceIte]
    · rw [hMem1 x]; split
      · rw [hFr (by dsimp only; omega) x hNotOwn]; exact hAbv x hx
      · rw [ite_eq_right (by rw [hClears x clear]; decide)]; exact hAbv x hx

/-- **Compiled `CPI.systemAssignSigned` State-Level Spec** (backwards-compatible projection of
    `systemAssignSigned_ok_spec`). -/
theorem systemAssignSigned_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {newOwnerKeyPtr : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 225 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64) (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 < 2 ^ 64)
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat) (hNewNW : newOwnerKeyPtr.toNat + 32 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump s0 = .ok () s1) :
    s1.stackSp = s0.stackSp - 224 ∧ s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧
    accOwner s1 pdaAcc = readPubkey s0 newOwnerKeyPtr ∧
    (accOwner s0 pdaAcc ≠ readPubkey s0 newOwnerKeyPtr →
      accOwner s0 pdaAcc = systemProgId ∧ accCallerWritable s0 pdaAcc = true ∧
      (accCallerSigner s0 pdaAcc = false →
        pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAcc))) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.ownerPtr pdaAcc) 32 x → BehindData s0 [pdaAcc] x = false → s1.mem x = s0.mem x) ∧
    s1.rent = s0.rent := by
  rcases systemAssignSigned_ok_spec hPol hHand hSpLo hSpHi hSysLo hSysNW hSysId hAccLo hAccNW hNewLo hNewNW hSeedLo hSeedNW hOk with
    ⟨h1, h2, h3, h4, hNe, hFr, hRent⟩
  exact ⟨h1, h2, h3, h4,
    (fun hne => by
      rcases hNe hne with ⟨ho, hw, hp⟩
      exact ⟨ho, hw, fun hNS => (hp hNS).1⟩),
    hFr, hRent⟩

/-- **One-Line `CPI.systemAssignSigned` PDA + Off-Curve Extractor (`cpi_systemAssignSigned_implies_pda_and_offCurve`)**:
    When `accOwner s0 pdaAcc ≠ readPubkey s0 newOwnerKeyPtr` and `pdaAcc` is NOT a transaction signer,
    a succeeding `CPI.systemAssignSigned` provably derives `accKey s0 pdaAcc` from `(tagU32, keySeedPtr, bump)`
    AND certifies it OFF the Ed25519 curve (`ConcreteIsOffCurvePda`). -/
theorem cpi_systemAssignSigned_implies_pda_and_offCurve
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg pdaAcc : AccountView} {newOwnerKeyPtr : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 225 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64) (hSysId : accKey s0 sysProg = systemProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 < 2 ^ 64)
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat) (hNewNW : newOwnerKeyPtr.toNat + 32 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOwnerNe : accOwner s0 pdaAcc ≠ readPubkey s0 newOwnerKeyPtr)
    (hNotSig : accCallerSigner s0 pdaAcc = false)
    (hOk : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump s0 = .ok () s1) :
    pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAcc) ∧
    ConcreteIsOffCurvePda (accKey s0 pdaAcc) :=
  ((systemAssignSigned_ok_spec hPol hHand hSpLo hSpHi hSysLo hSysNW hSysId hAccLo hAccNW hNewLo hNewNW hSeedLo hSeedNW hOk).2.2.2.2.1 hOwnerNe).2.2 hNotSig

/-- **Compiled `CPI.tokenInitializeAccount3` State-Level Spec**, for any handler that answers this call as
`defaultCpiHandler`, as one of `CpiPolicyAgave` or `CpiPolicyNested` does. The last conjunct gives the bytes after the
amount. -/
theorem tokenInitializeAccount3_ok
    {hCpi : VerifyCpiHandler} (hDef : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 18 →
      hCpi mem inv = defaultCpiHandler mem inv)
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    s1.stackSp = s0.stackSp - 224 ∧ s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧
    accOwner s1 acc = splTokenProgId ∧ s1.readU64 (acc + ABI.accDataLenOffset) = 165 ∧
    accCallerWritable s0 acc = true ∧
    splMint s1 acc = accKey s0 mint ∧ splOwner s1 acc = readPubkey s0 ownerKeyPtr ∧
    splBalance s1 acc =
      (if isNativeMintKey s0.mem (AccountView.keyPtr mint) then
        s0.readU64 (acc + ABI.accLamportsOffset) - UInt64.ofNat (rentExemptMinBalance s0.rent 165)
      else 0) ∧
    splState s1 acc = 1 ∧
    s1.readU32 (AccountView.dataPtr acc + 72) = 0 ∧
    ((isNativeMintKey s0.mem (AccountView.keyPtr mint) = false →
        s1.readU32 (AccountView.dataPtr acc + 109) = 0) ∧
     (isNativeMintKey s0.mem (AccountView.keyPtr mint) = true →
        rentExemptMinBalance s0.rent 165 ≤ (s0.readU64 (acc + ABI.accLamportsOffset)).toNat ∧
        s1.readU32 (AccountView.dataPtr acc + 109) = 1 ∧
        s1.readU64 (AccountView.dataPtr acc + 113) = UInt64.ofNat (rentExemptMinBalance s0.rent 165))) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr acc) 165 x →
      BehindData s0 [acc, mint] x = false → s1.mem x = s0.mem x) ∧
    (isNativeMintKey s0.mem (AccountView.keyPtr mint) = false →
      ∀ x, inSpanNat (AccountView.dataPtr acc + 72) 93 x → x ≠ AccountView.dataPtr acc + 108 → s1.mem x = 0) := by
  unfold CPI.tokenInitializeAccount3 at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, sA, hAlloc, hOk⟩
  have h224 : (224 : UInt64).toNat = 224 := rfl; have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨hBufEq, hBufHi, hsA⟩ := stackAlloc_ok (n := 224) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩; have hsD0 := storeU8_ok_elim hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM0, hM0, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM1, hM1, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI0, hI0, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI1, hI1, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, s1', hSys, hReq⟩
  rcases require_ok_elim hReq with ⟨hRc0, hEq1⟩; subst hEq1; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  have h40 := ptr_add (b := b) 40 40 (by omega); have h56 : (b + 40 + 16).toNat = b.toNat + 56 := by rw [ptr_add 16 16 (by omega), h40]
  have h72 := ptr_add (b := b) 72 72 (by omega); have h128 : (b + 72 + 56).toNat = b.toNat + 128 := by rw [ptr_add 56 56 (by omega), h72]
  have h184 := ptr_add (b := b) 184 184 (by omega); have h185 : (b + 184 + 1).toNat = b.toNat + 185 := by rw [ptr_add 1 1 (by omega), h184]
  have hsD1 := (pubkeyCopy_ok_iff (b + 184 + 1) ownerKeyPtr sD0 sD1 (by unfold spansDisjoint; have : (32 : UInt64).toNat = 32 := rfl; left; omega) (by omega) (by omega)).mp hD1
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM0; have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM1
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI0; have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI1
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hWD : ∀ x, ¬ inSpanNat (b + 184) 33 x → sD1.mem x = s0.mem x := fun x hx => by
    rw [hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (32 : UInt64).toNat = 32 := rfl; omega⟩),
        hsD0, hsA, u64_add_0, mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h]; omega, by rw [h]; omega⟩)]
  have hAbvM1 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM1.mem x = s0.mem x := fun x hx => by
    rw [hS_M1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega), hS_M0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hWD x (fun hin => by unfold inSpanNat at hin; omega)]
  have hAbvI0 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sI0.mem x = s0.mem x := fun x hx => by
    rw [hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega), hAbvM1 x hx]
  have hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega), hAbvI0 x hx]
  have hRS0 := accHeader_eq_of_above hAccLo (by omega) hAbvM1; have hRS1 := accHeader_eq_of_above hMintLo (by omega) hAbvI0
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := s0) (ptr := b + 72) (acc := acc) (by omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega), hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
    (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
  have hInfo1 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI1) (s0 := s0) (ptr := b + 72 + 56) (acc := mint) (by omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega))
    hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.1.trans hRS1.1) hS_I1.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.1
    (hS_I1.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.1) (hS_I1.2.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.2)
  have hDataEq : ∀ x, inSpanNat (b + 184) 33 x → sPrep.mem x = sD1.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega), hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega), hS_M1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
        hS_M0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)]
  have hOp18 : sPrep.mem (b + 184) = 18 := by
    rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hsD1, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by unfold inSpan at hin; omega), hsD0, u64_add_0, mem_writeU8_same]
  have hDataOwner : readPubkey sPrep (b + 184 + 1) = readPubkey s0 ownerKeyPtr := by
    rw [readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx =>
      hDataEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega⟩),
      hsD1, readPubkey_writePubkey_same _ _ _ (by omega),
      readPubkey_eq_of_memEqRange (s1 := sD0) (s2 := s0) (by omega) (fun x hx => by
        rw [hsD0, hsA, u64_add_0, mem_writeU8_ne _ _ x _ (fun h => by subst h; unfold inSpan at hx; omega)])]
  obtain ⟨_, _, hPrivValid, proposedMem, hHandCall, hSp1, hHand1, hCaller1, _, hMem1, _, _⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 72) 2 0 0 sPrep s1 hSys
  have hPrepSp : sPrep.stackSp = b := by rw [hS_Ix.1, hS_I1.1, hS_I0.1, hS_M1.1, hS_M0.1, hsD1, hsD0, hsA]; rfl
  have hPrepHand : sPrep.cpiHandler = hCpi := by rw [hS_Ix.2.1, hS_I1.2.1, hS_I0.2.1, hS_M1.2.1, hS_M0.2.1, hsD1, hsD0, hsA]; exact hHand
  have hPrepCaller : sPrep.callerProgramId = s0.callerProgramId := by rw [hS_Ix.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1, hsD1, hsD0, hsA]; rfl
  have hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := by
    rw [writeInstruction_callerSlotPrivileges hIx, writeAccountInfo_callerSlotPrivileges hI1,
      writeAccountInfo_callerSlotPrivileges hI0, writeMeta_callerSlotPrivileges hM1,
      writeMeta_callerSlotPrivileges hM0, hsD1, hsD0, hsA]
    rfl
  have hPrepOrig : sPrep.callerSlotOrigDataLens = s0.callerSlotOrigDataLens := by
    rw [writeInstruction_callerSlotOrigDataLens hIx, writeAccountInfo_callerSlotOrigDataLens hI1,
      writeAccountInfo_callerSlotOrigDataLens hI0, writeMeta_callerSlotOrigDataLens hM1,
      writeMeta_callerSlotOrigDataLens hM0, hsD1, hsD0, hsA]
    rfl
  let inv := decodeCpiInvocation sPrep.mem b (b + 72) 2 0 0
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
    sPrep.slot sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch
    sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := hS_Ix.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 184 := hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 33 := hS_Ix.2.2.2.2.2.2.2.2.1
  have hInvInfos : inv.infos = [
      ({ infoPtr := b + 72, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
         dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc, ownerPtr := AccountView.ownerPtr acc,
         isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } : CpiAccountInfo),
      { infoPtr := b + 72 + 56, keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
        dataLen := s0.readU64 (mint + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr mint, ownerPtr := AccountView.ownerPtr mint,
        isSigner := s0.mem (mint + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (mint + ABI.accIsWritableOffset) != 0 }] := by
    show decodeCpiInfos sPrep.mem (b + 72) 2 = _
    unfold decodeCpiInfos; rw [hInfo0]; unfold decodeCpiInfos; rw [hInfo1]; rfl
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, hInvProg]; exact (key_eq_abv tokProg hTokLo hTokNW hAbv).trans hTokId
  have hDefOk : defaultCpiHandler sPrep.mem inv = (0, proposedMem) := by
    rw [hPrepHand] at hHandCall
    exact (hDef sPrep.mem inv hProgSpl (by
          rw [hInvDP]
          exact hOp18)).symm.trans hHandCall
  have hInvMPtr : inv.metasPtr = b + 40 := hS_Ix.2.2.2.2.2.1
  have hInvMLen : inv.metasLen = 2 := hS_Ix.2.2.2.2.2.2.1
  have hMPtrNe0 : inv.metasPtr ≠ 0 := by
    rw [hInvMPtr]
    intro h0
    have := congrArg UInt64.toNat h0
    have h0n : (0 : UInt64).toNat = 0 := rfl
    omega
  have hMeta0 : memReadU64 sPrep.mem inv.metasPtr = AccountView.keyPtr acc := by
    rw [hInvMPtr, memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM0) (by omega) fun x hx => ?_).trans hS_M0.2.2.2.2.1
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_M1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
  have hMeta1 : memReadU64 sPrep.mem (inv.metasPtr + 16) = AccountView.keyPtr mint := by
    rw [hInvMPtr, memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM1) (by omega) fun x hx => ?_).trans hS_M1.2.2.2.2.1
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
  obtain ⟨mint', hMintOr, hMintKey32, hInvRes⟩ :=
    resolveDefaultCpiInfos_metas2_any sPrep.mem inv _ _ [] hInvInfos hInvMLen hMPtrNe0
      (by rw [hMeta0]; exact memEq32_self sPrep.mem (AccountView.keyPtr acc))
      (by rw [hMeta1]; exact memEq32_self sPrep.mem (AccountView.keyPtr mint))
  rcases defaultCpiHandler_splInitializeAccount3_ok sPrep.mem proposedMem inv _ mint' [] hProgSpl
      (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp18) hInvRes hDefOk with
    ⟨hW0, hAccOwn, hAccSz, _, _, hSt1, _, hRest⟩
  have hMintKP : readPubkey sPrep mint'.keyPtr = readPubkey sPrep (AccountView.keyPtr mint) :=
    (memEq32_iff_readPubkey sPrep mint'.keyPtr (AccountView.keyPtr mint)).mp hMintKey32
  have hMintNW' : mint'.keyPtr.toNat + 32 < 2 ^ 64 := by
    rcases hMintOr with hEq | hEq
    · rw [hEq]
      dsimp only
      rw [keyPtr_toNat_of_lt (by omega)]
      omega
    · rw [hEq]
      dsimp only
      rw [keyPtr_toNat_of_lt (by omega)]
      omega
  have hMintNatEq :
      isNativeMintKey sPrep.mem mint'.keyPtr = isNativeMintKey sPrep.mem (AccountView.keyPtr mint) := by
    apply Bool.eq_iff_iff.mpr
    rw [isNativeMintKey_iff_readPubkey sPrep _, isNativeMintKey_iff_readPubkey sPrep _, hMintKP]
  have hAccD := dataPtr_toNat_of_lt (a := acc) (by omega)
  have hAccD165 : (AccountView.dataPtr acc).toNat + 165 ≤ 2 ^ 64 := by omega
  rcases hRest hAccD165 with
    ⟨hAmt0, hDel0, hNonNat, hNat, hMintCopy, hOwnCopy, hFr⟩
  have hPrepRent : inv.rent = s0.rent := by
    show sPrep.rent = s0.rent
    rw [writeInstruction_rent hIx, writeAccountInfo_rent hI1, writeAccountInfo_rent hI0,
      writeMeta_rent hM1, writeMeta_rent hM0, pubkeyCopy_rent hD1]
    have hD0r : sD0.rent = sA.rent := by
      unfold storeU8 rawStoreU8 at hD0
      cases hD0
      rfl
    have hAr : sA.rent = s0.rent := by
      unfold stackAlloc at hAlloc
      cases hAlloc
      rfl
    exact hD0r.trans hAr
  have hMintKeyEq :
      isNativeMintKey sPrep.mem (AccountView.keyPtr mint) =
        isNativeMintKey s0.mem (AccountView.keyPtr mint) := by
    have hMk := keyPtr_toNat_of_lt (a := mint) (by omega)
    unfold isNativeMintKey
    have hR : ∀ off : UInt64, off.toNat + 8 ≤ 32 →
        memReadU64 sPrep.mem (AccountView.keyPtr mint + off) =
          memReadU64 s0.mem (AccountView.keyPtr mint + off) := by
      intro off ho
      have hOffNW : (AccountView.keyPtr mint + off).toNat + 8 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega)]
        omega
      rw [memReadU64_eq_readU64, memReadU64_eq_readU64]
      refine readU64_eq_of_memEqRange hOffNW fun x hx => ?_
      apply hAbv x
      unfold inSpan at hx
      rw [u64_add_toNat_noWrap (by omega)] at hx
      omega
    have h0 := hR 0 (by decide)
    rw [u64_add_0] at h0
    rw [h0, hR 8 (by decide), hR 16 (by decide), hR 24 (by decide)]
  have hAccLamEq :
      memReadU64 sPrep.mem (acc + ABI.accLamportsOffset) =
        s0.readU64 (acc + ABI.accLamportsOffset) := by
    rw [memReadU64_eq_readU64]
    have h72 : (acc + ABI.accLamportsOffset).toNat = acc.toNat + 72 := ptr_add 72 72 (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => hAbv x ?_
    unfold inSpan at hx
    omega
  have hWrtMeta := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 _ hW0
  have hInAcc : ∀ x, inSpanNat (AccountView.dataPtr acc) 165 x → s1.mem x = proposedMem x := fun x hx => by
    rw [hMem1 x]
    have hIn : x - AccountView.dataPtr acc < 165 := by
      unfold inSpanNat at hx
      exact UInt64.lt_iff_toNat_lt.mpr (by
        rw [u64_sub_toNat_noWrap (by omega)]
        have : (165 : UInt64).toNat = 165 := rfl
        omega)
    rw [cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_data
      sPrep.mem proposedMem inv _ x
      (mem_cpiActiveInfos_of_writable_head sPrep.mem inv _ _ hInvInfos hPrivValid hWrtMeta)
      hWrtMeta hAccOwn
      (by
        rw [hAccSz]
        decide)
      (by
        rw [hAccSz]
        decide)
      (by
        rw [hAccSz]
        exact hIn))]
    rfl
  have hClears : ∀ x, BehindData s0 [acc, mint] x = false → cpiClears sPrep inv x = false := fun x clear => by
    refine cpiClears_false_of_behindData hAbv hPrepCaller hPrepOrig (fun info member => ?_) (fun a listed => ?_) clear
    · change info ∈ inv.infos at member
      rw [hInvInfos] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact ⟨acc, by simp, rfl, rfl, rfl, rfl⟩
      · exact ⟨mint, by simp, rfl, rfl, rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl <;> exact ⟨by omega, by omega⟩
  have hSame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr acc) 165 x →
      cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true ∨ cpiClears sPrep inv x = false →
      s1.mem x = s0.mem x := fun x hx hOut either => by
    rw [hMem1 x]
    by_cases hcw : cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true
    · rw [ite_eq_left hcw, hFr x hOut]; exact hAbv x hx
    · rw [ite_eq_right hcw, ite_eq_right (by rw [either.resolve_left hcw]; decide)]; exact hAbv x hx
  have hPostFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr acc) 165 x →
      BehindData s0 [acc, mint] x = false → s1.mem x = s0.mem x := fun x hx hOut clear =>
    hSame x hx hOut (.inr (hClears x clear))
  have hHeader : ∀ x : UInt64, (acc.toNat + 40 ≤ x.toNat ∧ x.toNat < acc.toNat + 72) ∨
      (acc.toNat + 80 ≤ x.toNat ∧ x.toNat < acc.toNat + 88) → s1.mem x = s0.mem x := fun x inside => by
    refine hSame x (by omega) (fun hin => by unfold inSpanNat at hin; omega) (.inl ?_)
    refine cpiAddrWritable_mono_mode _ _ _ _ _ ?_
    have active := mem_cpiActiveInfos_of_writable_head sPrep.mem inv _ _ hInvInfos hPrivValid hWrtMeta
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have at40 : (AccountView.ownerPtr acc).toNat = acc.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
    have at80 : (acc + ABI.accLamportsOffset + 8).toNat = acc.toNat + 80 := by
      rw [u64_add_assoc]
      exact ptr_add ABI.accDataLenOffset 80 (by omega)
    have within (p : UInt64) (n : UInt64) (lo : p.toNat ≤ x.toNat) (hi : x.toNat < p.toNat + n.toNat) : x - p < n := by
      rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap lo]
      omega
    rcases inside with ⟨lo, hi⟩ | ⟨lo, hi⟩
    · exact cpiAddrWritable_of_owned_owner _ _ inv _ x active hWrtMeta hAccOwn
        (within _ 32 (by dsimp only; omega) (by dsimp only; omega))
    · exact cpiAddrWritable_of_owned_len _ _ inv _ x active hWrtMeta hAccOwn
        (within _ 8 (by dsimp only; omega) (by dsimp only; omega))
  have hW0' : (cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem
      { infoPtr := b + 72, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
        dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
        ownerPtr := AccountView.ownerPtr acc, isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0,
        isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 }).2 = true := by
    have hw := writable_nz_of_cpi hW0
    change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).2 = true at hw
    rwa [hPrepPriv] at hw
  refine ⟨hSp1.trans (hPrepSp.trans hBufEq), hHand1.trans (hPrepHand.trans hHand.symm), hCaller1.trans hPrepCaller,
    ?_, ?_, accCallerWritable_of_cpi rfl rfl hAccLo (by omega) hAbv hW0', ?_, ?_, ?_, ?_, ?_, ?_, hPostFr,
    fun plain x hx ne => ?_⟩
  · unfold accOwner; have hOwN := ownerPtr_toNat_of_lt (a := acc) (by omega)
    rw [readPubkey_eq_of_memEqRange (s1 := s1) (s2 := sPrep) (by omega) (fun x hx =>
      (hHeader x (.inl (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega))).trans (hAbv x (by unfold inSpan at hx; omega)).symm)]
    have h1 : accOwner sPrep acc = accKey sPrep tokProg := by unfold accOwner accKey; rw [← hInvProg]; exact (memEq32_iff_readPubkey sPrep _ _).mp hAccOwn
    exact h1.trans ((key_eq_abv tokProg hTokLo hTokNW hAbv).trans hTokId)
  · have := ptr_add (b := acc) ABI.accDataLenOffset 80 (by omega)
    rw [readU64_eq_of_memEqRange (s1 := s1) (s2 := s0) (by omega) (fun x hx =>
      hHeader x (.inr (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)))]; exact hAccSz
  · unfold splMint SPL_TOKEN_MINT_OFF; rw [u64_add_0]
    exact (readPubkey_eq_of_32bytes (s1 := s1) (s2 := sPrep) (by omega) hMintNW' fun i hi => by
      rw [hInAcc _ ⟨by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega, by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega⟩, hMintCopy i hi]).trans
      (hMintKP.trans (key_eq_abv mint hMintLo (by omega) hAbv))
  · unfold splOwner SPL_TOKEN_OWNER_OFF; have h32 : (AccountView.dataPtr acc + 32).toNat = acc.toNat + 120 := by rw [ptr_add 32 32 (by omega), hAccD]
    have hOC := hOwnCopy (by dsimp only; rw [hInvDP]; unfold spansDisjoint; have : (32 : UInt64).toNat = 32 := rfl; right; omega) (by rw [hInvDP]; omega)
    rw [hInvDP] at hOC
    exact (readPubkey_eq_of_32bytes (s1 := s1) (s2 := sPrep) (by omega) (by omega) fun i hi => by
      rw [hInAcc _ ⟨by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega, by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega⟩, hOC i hi]).trans hDataOwner
  · unfold splBalance SPL_TOKEN_AMOUNT_OFF
    have h64 : (AccountView.dataPtr acc + 64).toNat = acc.toNat + 152 := by
      rw [ptr_add 64 64 (by omega), hAccD]
    rw [readU64_eq_of_memEqRange (s1 := s1) (s2 := { SvmState.empty with mem := proposedMem })
      (by omega) fun x hx => hInAcc x ?_]
    · dsimp only at hAmt0
      rw [hPrepRent, hMintNatEq, hMintKeyEq, hAccLamEq] at hAmt0
      exact hAmt0
    · unfold inSpan at hx
      have : (8 : UInt64).toNat = 8 := rfl
      exact ⟨by omega, by omega⟩
  · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8; have h108 : (AccountView.dataPtr acc + 108).toNat = acc.toNat + 196 := by rw [ptr_add 108 108 (by omega), hAccD]
    rw [hInAcc _ ⟨by omega, by omega⟩]; exact hSt1
  · have h72 : (AccountView.dataPtr acc + 72).toNat = acc.toNat + 160 := by rw [ptr_add 72 72 (by omega), hAccD]
    rw [readU32_eq_of_memEqRange (s1 := s1) (s2 := { SvmState.empty with mem := proposedMem }) (by omega)
      (fun x hx => hInAcc x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)]; exact hDel0
  · have h109 : (AccountView.dataPtr acc + 109).toNat = acc.toNat + 197 := by
      rw [ptr_add 109 109 (by omega), hAccD]
    have h113 : (AccountView.dataPtr acc + 113).toNat = acc.toNat + 201 := by
      rw [ptr_add 113 113 (by omega), hAccD]
    dsimp only at hNonNat hNat
    rw [hMintNatEq, hMintKeyEq] at hNonNat hNat
    rw [hPrepRent, hAccLamEq] at hNat
    refine ⟨fun hF => ?_, fun hT => ?_⟩
    · rw [readU32_eq_of_memEqRange (s1 := s1) (s2 := { SvmState.empty with mem := proposedMem })
        (by omega) fun x hx => hInAcc x ?_]
      · exact (hNonNat hF).1
      · unfold inSpan at hx
        have : (4 : UInt64).toNat = 4 := rfl
        exact ⟨by omega, by omega⟩
    · rcases hNat hT with ⟨hR, hTag, hRes, _⟩
      refine ⟨hR, ?_, ?_⟩
      · rw [readU32_eq_of_memEqRange (s1 := s1) (s2 := { SvmState.empty with mem := proposedMem })
          (by omega) fun x hx => hInAcc x ?_]
        · exact hTag
        · unfold inSpan at hx
          have : (4 : UInt64).toNat = 4 := rfl
          exact ⟨by omega, by omega⟩
      · rw [readU64_eq_of_memEqRange (s1 := s1) (s2 := { SvmState.empty with mem := proposedMem })
          (by omega) fun x hx => hInAcc x ?_]
        · exact hRes
        · unfold inSpan at hx
          have : (8 : UInt64).toNat = 8 := rfl
          exact ⟨by omega, by omega⟩
  · have h72 : (AccountView.dataPtr acc + 72).toNat = (AccountView.dataPtr acc).toNat + 72 := ptr_add 72 72 (by omega)
    rw [hInAcc x (by
          unfold inSpanNat at hx ⊢
          omega)]
    exact (hNonNat (by
          rw [hMintNatEq, hMintKeyEq]
          exact plain)).2 x hx ne

/-- One account is behind the data of nothing outside `[data + len, data + orig + 10240)`. -/
theorem behindData_single {s : SvmState} {acc : AccountView} {orig len : UInt64}
    (original : s.callerSlotOrigDataLens acc = some orig) (now : s.readU64 (acc + ABI.accDataLenOffset) = len)
    (fits : acc.toNat + 88 + orig.toNat + 10240 < 2 ^ 64) {x : UInt64}
    (out : x.toNat < acc.toNat + 88 + len.toNat ∨ acc.toNat + 88 + orig.toNat + 10240 ≤ x.toNat) :
    BehindData s [acc] x = false := by
  have at88 : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  unfold BehindData
  rw [List.any_cons, List.any_nil, Bool.or_false, original, now, Option.getD_some]
  refine Bool.and_eq_false_imp.mpr fun _ => Bool.eq_false_iff.mpr fun contains => ?_
  unfold CpiCut.contains at contains
  simp only [Bool.and_eq_true, decide_eq_true_eq] at contains
  obtain ⟨⟨⟨_, after⟩, past⟩, within⟩ := contains
  rw [UInt64.le_iff_toNat_le] at after past
  rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap after] at within
  rw [u64_sub_toNat_noWrap after] at past
  rw [UInt64.toNat_add, inc] at within
  have within' := Nat.lt_of_lt_of_le within (Nat.mod_le _ _)
  omega

/-- **Chain-Level `commitTx` Spec for Vault Token Account Creation
    (`systemAllocateSigned` + `systemAssignSigned` + `tokenInitializeAccount3`)**. -/
theorem commitTx_createVaultTokenAccount_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid s1 s2 s3 : SvmState} (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes progId)
    (hPriv : sMid.callerSlotPrivileges = (serializeTx c metas signers ix progId).callerSlotPrivileges)
    (hOrig : sMid.callerSlotOrigDataLens = (serializeTx c metas signers ix progId).callerSlotOrigDataLens)
    (hSpLo : 649 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {iSys iTok iVault iMint : Nat}
    (hiSys : iSys < metas.length) (hiTok : iTok < metas.length) (hiVault : iVault < metas.length) (hiMint : iMint < metas.length)
    (hNeVS : iVault ≠ iSys) (hNeVT : iVault ≠ iTok) (hNeVM : iVault ≠ iMint)
    (hNdSys : ((txAccSpecs c metas signers)[iSys]'(by rw [txAccSpecs_length]; exact hiSys)).isDup = false)
    (hNdTok : ((txAccSpecs c metas signers)[iTok]'(by rw [txAccSpecs_length]; exact hiTok)).isDup = false)
    (hNdVault : ((txAccSpecs c metas signers)[iVault]'(by rw [txAccSpecs_length]; exact hiVault)).isDup = false)
    (hNdMint : ((txAccSpecs c metas signers)[iMint]'(by rw [txAccSpecs_length]; exact hiMint)).isDup = false)
    (hSysKey : (metas[iSys]'hiSys).key = systemProgId) (hTokKey : (metas[iTok]'hiTok).key = splTokenProgId)
    (hAgreeSys : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSys) 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hAgreeTok : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iTok) 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hAgreeVault : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hAgreeMint : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) 170 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    {tagU32 : UInt32} {keySeedPtr ownerKeyPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOwnDisj : spansDisjoint ownerKeyPtr 32 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) 10328)
    (hVaultLam : (c.acctOrEmpty (metas[iVault]'hiVault).key).lamports ≠ 0)
    (hAlloc : CPI.systemAllocateSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSys) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) 165 tagU32 keySeedPtr bump sMid = .ok () s1)
    (hAssign : CPI.systemAssignSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSys) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iTok)) tagU32 keySeedPtr bump s1 = .ok () s2)
    (hInit3 : CPI.tokenInitializeAccount3 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iTok) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) ownerKeyPtr s2 = .ok () s3) :
    ((metas[iVault]'hiVault).key ∉ signers →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey sMid keySeedPtr) bump) (pubkeyToBytes progId) = pubkeyToBytes (metas[iVault]'hiVault).key) ∧
    (∃ a', (commitTx c metas signers s3).accts (metas[iVault]'hiVault).key = some a' ∧
      a'.owner = splTokenProgId ∧ a'.data.size = 165 ∧ a'.isInitSplTokenV1 ∧
      a'.splMint = (metas[iMint]'hiMint).key ∧ a'.splOwner = readPubkey sMid ownerKeyPtr ∧
      a'.splAmount =
        (if (metas[iMint]'hiMint).key == nativeMintPubkey then
          (c.acctOrEmpty (metas[iVault]'hiVault).key).lamports -
            UInt64.ofNat (rentExemptMinBalance sMid.rent 165)
        else 0) ∧
      a'.splState = 1 ∧ a'.splDelegateOpt = 0 ∧
      ((metas[iMint]'hiMint).key ≠ nativeMintPubkey → a'.splIsNative = 0) ∧
      ((metas[iMint]'hiMint).key = nativeMintPubkey →
        rentExemptMinBalance sMid.rent 165 ≤
          (c.acctOrEmpty (metas[iVault]'hiVault).key).lamports.toNat ∧
        a'.splIsNative = 1 ∧
        a'.splNativeReserve = UInt64.ofNat (rentExemptMinBalance sMid.rent 165))) ∧
    (∀ (k : Pubkey) (a : ChainAcct), k ≠ (metas[iVault]'hiVault).key → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + a.data.size) x →
          sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
      (commitTx c metas signers s3).accts k = some a) := by
  have hIS := serializeTx_slot_info c metas signers ix progId hB hiSys hNdSys
  have hIT := serializeTx_slot_info c metas signers ix progId hB hiTok hNdTok
  have hIV := serializeTx_slot_info c metas signers ix progId hB hiVault hNdVault
  have hIM := serializeTx_slot_info c metas signers ix progId hB hiMint hNdMint
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDVS := serializeTx_nonDup_disj_slots c metas signers ix progId hB hiVault hiSys hNeVS hNdVault hNdSys
  have hDVT := serializeTx_nonDup_disj_slots c metas signers ix progId hB hiVault hiTok hNeVT hNdVault hNdTok
  have hDVM := serializeTx_nonDup_disj_slots c metas signers ix progId hB hiVault hiMint hNeVM hNdVault hNdMint
  have hVD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) (by have := hIV.2.1; omega)
  have hV80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) ABI.accDataLenOffset 80 (by have := hIV.2.1; omega)
  have hVOw := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) (by have := hIV.2.1; omega)
  have h165 : (165 : UInt64).toNat = 165 := rfl; have h200 : (200 : UInt64).toNat = 200 := rfl; have h224 : (224 : UInt64).toNat = 224 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl; have h253 : (253 : UInt64).toNat = 253 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases systemAllocateSigned_ok hPol hHand (by omega) hSpHi hIS.1
      (by
        have := hIS.2.1
        omega)
      ((slot_key_eq_of_agree hB hiSys hNdSys (by decide) hAgreeSys).trans hSysKey)
      hIV.1
      (by
        have := hIV.2.1
        omega)
      hSeedLo hSeedNW hAlloc with
    ⟨hSp1, hH1, hC1, hVLen0, _, hVWrt, _, _, hPda1, hFr1, hRent1⟩
  -- the vault has no data before the calls, so what they clear of it lies in its own slot
  have hSpecLen : ∀ (i : Nat) (hi : i < metas.length),
      ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
      (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset) =
          ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).dataLen ∧
        (serializeTx c metas signers ix progId).callerSlotOrigDataLens (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) =
          some ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).dataLen := by
    intro i hi nd
    have valid := serializeTx_valid_input_of_bounds c metas signers ix progId hB
    have hil : i < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hi
    have slot := valid.slotsValid i hil
    simp only [ValidAccSlot, nd, Bool.false_eq_true, ↓reduceIte] at slot
    exact ⟨slot.2.2.2.2.2.2.2.1, valid.origDataLensOfSpecs_accPtr hil nd⟩
  have hVLen : sMid.readU64 ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) + ABI.accDataLenOffset) =
      (serializeTx c metas signers ix progId).readU64 ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by have := hIV.2.1; omega) fun x hx =>
      hAgreeVault x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hVSpec : ((txAccSpecs c metas signers)[iVault]'(by rw [txAccSpecs_length]; exact hiVault)).dataLen = 0 :=
    (hSpecLen iVault hiVault hNdVault).1.symm.trans (hVLen.symm.trans hVLen0)
  have hVClear : ∀ s : SvmState, s.callerSlotOrigDataLens = sMid.callerSlotOrigDataLens → ∀ x : UInt64,
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault).toNat + 88 ∨ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault).toNat + 10328 ≤ x.toNat → BehindData s [(accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault)] x = false := by
    intro s same x out
    have original : s.callerSlotOrigDataLens (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) = some 0 := by
      rw [same, hOrig, (hSpecLen iVault hiVault hNdVault).2, hVSpec]
    have zero : (0 : UInt64).toNat = 0 := rfl
    have big := hIV.2.1
    rcases out with low | high
    · exact behindData_below_data s _ (by omega) low
    · exact behindData_single original rfl (by omega) (.inr (by omega))
  have hOrig1 : s1.callerSlotOrigDataLens = sMid.callerSlotOrigDataLens := systemAllocateSigned_lens _ _ _ hAlloc
  have hFr1Out : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault).toNat ∨ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault).toNat + 10328 ≤ x.toNat → s1.mem x = sMid.mem x :=
    fun x hx hOut => hFr1 x hx (fun h => by unfold inSpan at h; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (fun h => by unfold inSpanNat at h; omega) (hVClear sMid rfl x (by omega))
  have hTK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iTok) (by have := hIT.2.1; omega)
  rcases systemAssignSigned_ok hPol (hH1.trans hHand)
      (by
        rw [hSp1, u64_sub_toNat_noWrap (by omega)]
        omega)
      (by
        rw [hSp1, u64_sub_toNat_noWrap (by omega)]
        omega)
      hIS.1
      (by
        have := hIS.2.1
        omega)
      (by
        unfold accKey
        have := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSys)
          (by
            have := hIS.2.1
            omega)
        rw [readPubkey_eq_of_memEqRange (s1 := s1) (s2 := sMid)
          (by
            have := hIS.2.1
            omega)
          (fun x hx => hFr1Out x
            (by
              unfold inSpan at hx
              have := hIS.1
              omega)
            (by unfold inSpan at hx; rcases hDVS with h1 | h2 <;> omega))]
        exact (slot_key_eq_of_agree hB hiSys hNdSys (by decide) hAgreeSys).trans hSysKey)
      hIV.1
      (by
        have := hIV.2.1
        omega)
      (by
        have := hIT.1
        omega)
      (by
        have := hIT.2.1
        omega)
      hSeedLo hSeedNW hAssign with
    ⟨hSp2, hH2, hC2, _, _, hFr2, hRent2⟩
  have hOrig2 : s2.callerSlotOrigDataLens = sMid.callerSlotOrigDataLens :=
    (systemAssignSigned_lens _ _ _ hAssign).trans hOrig1
  have hFr2Out : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault).toNat ∨ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault).toNat + 10328 ≤ x.toNat → s2.mem x = sMid.mem x :=
    fun x hx hOut => (hFr2 x hx (fun hin => by unfold inSpanNat at hin; omega)
      (hVClear s1 hOrig1 x (by omega))).trans (hFr1Out x hx hOut)
  rcases tokenInitializeAccount3_ok (fun m inv spl _ => hPol.1 m inv (Or.inl spl)) (hH2.trans (hH1.trans hHand))
    (by rw [hSp2, hSp1, u64_sub_toNat_noWrap (by rw [u64_sub_toNat_noWrap (by omega)]; omega), u64_sub_toNat_noWrap (by omega)]; omega)
    (by rw [hSp2, hSp1, u64_sub_toNat_noWrap (by rw [u64_sub_toNat_noWrap (by omega)]; omega), u64_sub_toNat_noWrap (by omega)]; omega)
    hIT.1 (by have := hIT.2.1; omega)
    (by unfold accKey; rw [readPubkey_eq_of_memEqRange (s1 := s2) (s2 := sMid) (by have := hIT.2.1; omega) (fun x hx => hFr2Out x (by unfold inSpan at hx; have := hIT.1; omega) (by unfold inSpan at hx; rcases hDVT with h1 | h2 <;> omega))]
        exact (slot_key_eq_of_agree hB hiTok hNdTok (by decide) hAgreeTok).trans hTokKey)
    hIV.1 (by
          have := hIV.2.1
          omega) hIM.1 (by
          have := hIM.2.1
          omega) hOwnLo hOwnNW hInit3 with ⟨_, _, _, hOwn3, hLen3, _, hMint3, hSplOwn3, hBal3, hSt3, hDel3, hNat3,
            hFr3, -⟩
  have hM80 : ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint).toNat + 80 :=
    ptr_add ABI.accDataLenOffset 80 (by have := hIM.2.1; omega)
  have hMLen : sMid.readU64 ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) + ABI.accDataLenOffset) =
      (serializeTx c metas signers ix progId).readU64 ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by have := hIM.2.1; omega) fun x hx =>
      hAgreeMint x (by
        unfold inSpan at hx
        unfold inSpanNat
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
  have hMClear : ∀ x : UInt64, x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint).toNat + 88 + (c.acctOrEmpty (metas[iMint]'hiMint).key).data.size ∨
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint).toNat + 88 + (c.acctOrEmpty (metas[iMint]'hiMint).key).data.size + 10240 ≤ x.toNat →
      BehindData s2 [(accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint)] x = false := by
    intro x out
    have big := hIM.2.1
    have width : (c.acctOrEmpty (metas[iMint]'hiMint).key).data.size < 2 ^ 64 := by omega
    have spec : ((txAccSpecs c metas signers)[iMint]'(by rw [txAccSpecs_length]; exact hiMint)).dataLen =
        UInt64.ofNat (c.acctOrEmpty (metas[iMint]'hiMint).key).data.size :=
      (hSpecLen iMint hiMint hNdMint).1.symm.trans hIM.2.2.2.2.2.2.1
    have size : ((txAccSpecs c metas signers)[iMint]'(by rw [txAccSpecs_length]; exact hiMint)).dataLen.toNat =
        (c.acctOrEmpty (metas[iMint]'hiMint).key).data.size := by
      rw [spec, UInt64.toNat_ofNat_of_lt' width]
    have now : s2.readU64 ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) + ABI.accDataLenOffset) =
        ((txAccSpecs c metas signers)[iMint]'(by rw [txAccSpecs_length]; exact hiMint)).dataLen := by
      refine (readU64_eq_of_memEqRange (s2 := sMid) (by omega) fun y hy => ?_).trans
        (hMLen.trans (hSpecLen iMint hiMint hNdMint).1)
      unfold inSpan at hy
      have : (8 : UInt64).toNat = 8 := rfl
      exact hFr2Out y (by have := hIM.1; omega) (by rcases hDVM with h1 | h2 <;> omega)
    refine behindData_single (by rw [hOrig2, hOrig, (hSpecLen iMint hiMint hNdMint).2]) now (by omega) ?_
    rw [size]
    exact out
  have hFrAll : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault).toNat ∨ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault).toNat + 10328 ≤ x.toNat → BehindData s2 [(accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint)] x = false → s3.mem x = sMid.mem x :=
    fun x hx hOut clear => by
      refine (hFr3 x hx (fun hin => by unfold inSpanNat at hin; omega) ?_).trans (hFr2Out x hx hOut)
      have vault := hVClear s2 hOrig2 x (by omega)
      unfold BehindData at vault clear ⊢
      rw [List.any_cons, List.any_nil, Bool.or_false] at vault clear
      rw [List.any_cons, List.any_cons, List.any_nil, Bool.or_false, vault, clear, Bool.or_false]
  have hWrtV : metaIsWritable metas (metas[iVault]'hiVault).key = true :=
    (accCallerWritable_iff_metaIsWritable c metas signers ix progId hB hPriv hiVault hNdVault).mp hVWrt
  have hMintEq : accKey s2 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) = (metas[iMint]'hiMint).key := by
    have hMK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) (by have := hIM.2.1; omega)
    unfold accKey; rw [readPubkey_eq_of_memEqRange (s1 := s2) (s2 := sMid) (by have := hIM.2.1; omega) (fun x hx => hFr2Out x (by unfold inSpan at hx; have := hIM.1; omega) (by unfold inSpan at hx; rcases hDVM with h1 | h2 <;> omega))]
    exact slot_key_eq_of_agree hB hiMint hNdMint (by decide) hAgreeMint
  have hOwnKeyEq : readPubkey s2 ownerKeyPtr = readPubkey sMid ownerKeyPtr :=
    readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hFr2Out x (by unfold inSpan at hx; omega) (by unfold spansDisjoint at hOwnDisj; unfold inSpan at hx; have : (10328 : UInt64).toNat = 10328 := rfl; rcases hOwnDisj with h1 | h2 <;> omega)
  have hRent2 : s2.rent = sMid.rent := hRent2.trans hRent1
  have hVLam2 :
      s2.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault + ABI.accLamportsOffset) =
        (c.acctOrEmpty (metas[iVault]'hiVault).key).lamports := by
    have hVaultBd : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault).toNat + 88 <
        2 ^ 64 := by
      have := hIV.2.1
      omega
    have hV72 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault)
      ABI.accLamportsOffset 72 (by omega)
    have hV72NW :
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault + ABI.accLamportsOffset).toNat + 8 ≤
          2 ^ 64 := by
      rw [hV72]
      omega
    have hEqMid :
        s2.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault + ABI.accLamportsOffset) =
          sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault +
            ABI.accLamportsOffset) := by
      refine readU64_eq_of_memEqRange (s1 := s2) (s2 := sMid) hV72NW fun x hx => ?_
      unfold inSpan at hx
      rw [hV72] at hx
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
        have := hIV.1
        omega
      have h21 : s2.mem x = s1.mem x := by
        refine hFr2 x hxLo (fun hin => ?_) (hVClear s1 hOrig1 x (.inl (by have := hIV.2.1; omega)))
        unfold inSpanNat at hin
        rw [hVOw] at hin
        omega
      have h10 : s1.mem x = sMid.mem x := by
        refine hFr1 x hxLo (fun hin => ?_) (fun hin => ?_) (hVClear sMid rfl x (.inl (by have := hIV.2.1; omega)))
        · unfold inSpan at hin
          rw [hV80] at hin
          omega
        · unfold inSpanNat at hin
          rw [hVD] at hin
          omega
      exact h21.trans h10
    have hEqSer :
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault + ABI.accLamportsOffset) =
          (serializeTx c metas signers ix progId).readU64
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault + ABI.accLamportsOffset) := by
      refine readU64_eq_of_memEqRange hV72NW fun x hx => hAgreeVault x ?_
      unfold inSpan at hx
      rw [hV72] at hx
      unfold inSpanNat
      have h8n : (8 : UInt64).toNat = 8 := rfl
      rw [h8n] at hx
      omega
    exact hEqMid.trans (hEqSer.trans hIV.2.2.2.2.2.1)
  have hVLam3 : s3.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault + ABI.accLamportsOffset) ≠ 0 := by
    have hV72 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault)
      ABI.accLamportsOffset 72 (by
        have := hIV.2.1
        omega)
    have hEq32 : s3.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault + ABI.accLamportsOffset) =
        s2.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault + ABI.accLamportsOffset) := by
      refine readU64_eq_of_memEqRange (s1 := s3) (s2 := s2) (by
        rw [hV72]
        have := hIV.2.1
        omega) fun x hx => ?_
      unfold inSpan at hx
      rw [hV72] at hx
      have inVault : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault).toNat + 88 := by
        have := hIV.2.1
        omega
      refine hFr3 x (by
        have := hIV.1
        omega) (fun hin => by
          unfold inSpanNat at hin
          rw [hVD] at hin
          omega) ?_
      have vault := hVClear s2 hOrig2 x (.inl inVault)
      have mint := hMClear x (by have := hIV.2.1; rcases hDVM with h1 | h2 <;> omega)
      unfold BehindData at vault mint ⊢
      rw [List.any_cons, List.any_nil, Bool.or_false] at vault mint
      rw [List.any_cons, List.any_cons, List.any_nil, Bool.or_false, vault, mint, Bool.or_false]
    rw [hEq32, hVLam2]
    exact hVaultLam
  have hCommitV := commitTx_slot_live c metas signers s3 hWrtV hiVault rfl hNdVault hVLam3
  have hNativeEq : isNativeMintKey s2.mem (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint)) =
      ((metas[iMint]'hiMint).key == nativeMintPubkey) := by
    apply Bool.eq_iff_iff.mpr
    rw [isNativeMintKey_iff_readPubkey s2 _, beq_iff_eq]
    change accKey s2 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) = nativeMintPubkey ↔
      (metas[iMint]'hiMint).key = nativeMintPubkey
    rw [hMintEq]
  have hLen3N : (s3.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault + ABI.accDataLenOffset)).toNat = 165 := by rw [hLen3]; rfl
  have hDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault)).toNat + 165 < 2 ^ 64 := by have := hIV.2.1; omega
  refine ⟨fun hNotMem => ?_, ⟨readChainAcctFromSlot s3 (metas[iVault]'hiVault).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) (c.acctOrEmpty (metas[iVault]'hiVault).key).executable,
      hCommitV, hOwn3, by rw [readChainAcctFromSlot_size, hLen3N],
      ⟨hOwn3, by rw [readChainAcctFromSlot_size, hLen3N], by unfold ChainAcct.splState; rw [readChainAcctFromSlot_byte s3 _ _ _ 108 (by omega)]; exact hSt3⟩,
      by unfold ChainAcct.splMint; rw [readChainAcctFromSlot_readPubkey s3 _ _ _ 0 (by omega) (by rw [hLen3N]; omega), show UInt64.ofNat 0 = 0 from rfl, u64_add_0]; unfold splMint SPL_TOKEN_MINT_OFF at hMint3; rw [u64_add_0] at hMint3; exact hMint3.trans hMintEq,
      by unfold ChainAcct.splOwner; rw [readChainAcctFromSlot_readPubkey s3 _ _ _ 32 (by omega) (by rw [hLen3N]; omega)]; exact hSplOwn3.trans hOwnKeyEq,
      by
        unfold ChainAcct.splAmount
        unfold splBalance SPL_TOKEN_AMOUNT_OFF at hBal3
        rw [readChainAcctFromSlot_readU64 s3 _ _ _ 64 (by omega) (by omega),
          show (UInt64.ofNat 64 : UInt64) = 64 from rfl, hBal3, hNativeEq, hRent2, hVLam2],
      by unfold ChainAcct.splState; rw [readChainAcctFromSlot_byte s3 _ _ _ 108 (by omega)]; exact hSt3,
      by unfold ChainAcct.splDelegateOpt; rw [readChainAcctFromSlot_readU32 s3 _ _ _ 72 (by omega) (by rw [hLen3N]; omega)]; exact hDel3,
      ⟨fun hNe => by
         have hLen3N_gt : 109 + 4 ≤ (s3.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault +
             ABI.accDataLenOffset)).toNat := by
           rw [hLen3N]
           omega
         unfold ChainAcct.splIsNative
         rw [readChainAcctFromSlot_readU32 s3 _ _ _ 109 hLen3N_gt (by omega)]
         exact hNat3.1 (by
           rw [hNativeEq]
           exact Bool.eq_false_iff.mpr fun h => hNe (beq_iff_eq.mp h)),
       fun hEq => by
         have hLen3N_gt : 109 + 4 ≤ (s3.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault +
             ABI.accDataLenOffset)).toNat := by
           rw [hLen3N]
           omega
         have hNat := hNat3.2 (by
           rw [hNativeEq, beq_iff_eq]
           exact hEq)
         rw [hRent2, hVLam2] at hNat
         have hLen3N_113 : 113 + 8 ≤ (s3.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault +
             ABI.accDataLenOffset)).toNat := by
           rw [hLen3N]
           omega
         refine ⟨hNat.1, ?_, ?_⟩
         · unfold ChainAcct.splIsNative
           rw [readChainAcctFromSlot_readU32 s3 _ _ _ 109 hLen3N_gt (by omega)]
           exact hNat.2.1
         · unfold ChainAcct.splNativeReserve
           rw [readChainAcctFromSlot_readU64 s3 _ _ _ 113 hLen3N_113 (by omega),
             show UInt64.ofNat 113 = 113 from rfl]
           exact hNat.2.2⟩⟩, ?_⟩
  · have hSig0 : accCallerSigner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) = false :=
      Bool.eq_false_iff.mpr fun hT =>
        hNotMem ((accCallerSigner_iff_mem_signers c metas signers ix progId hB hPriv hiVault hNdVault).mp hT)
    have hD := hPda1 hSig0
    rw [hCaller, slot_key_eq_of_agree hB hiVault hNdVault (by decide) hAgreeVault] at hD
    exact hD
  · intro k a hkV hGet hLive hAgreeK
    refine commitTx_acct_unchanged_of_mem_agree c metas signers ix progId s3 k a
      hB hGet hLive fun j hj hkj hndj x hx => ?_
    have hjV : j ≠ iVault := fun h => hkV (by subst h; exact hkj.symm)
    have hIJ := serializeTx_slot_info c metas signers ix progId hB hj hndj
    have hOrJ : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hGet]
    have hDJ := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hiVault hjV hndj hNdVault; rw [hOrJ] at hDJ
    have hPJ40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hIJ.2.1; rw [hOrJ] at this; omega)
    unfold inSpanNat at hx
    have big := hIJ.2.1; rw [hOrJ] at big
    have hDMJ : j ≠ iMint → _ := fun ne => serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hiMint ne hndj hNdMint
    have mint : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint).toNat + 88 + (c.acctOrEmpty (metas[iMint]'hiMint).key).data.size ∨
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint).toNat + 88 + (c.acctOrEmpty (metas[iMint]'hiMint).key).data.size + 10240 ≤ x.toNat := by
      by_cases same : j = iMint
      · subst same
        left
        rw [hOrJ]
        omega
      · have apart := hDMJ same
        rw [hOrJ] at apart
        omega
    rw [hFrAll x (by have := hIJ.1; omega) (by rcases hDJ with h1 | h2 <;> omega) (hMClear x mint), hAgreeK j hj hkj hndj x hx]

/-- **Chain-Level Off-Curve Vault PDA Genesis Corollary (`commitTx_createVaultTokenAccount_pda_and_offCurve`)**:
    When the vault PDA account is NOT in `signers`, a succeeding `CPI.systemAllocateSigned`
    provably derives `(metas[iVault]'hiVault).key` from `(tagU32, readPubkey sMid keySeedPtr, bump)`
    AND certifies it OFF the Ed25519 curve (`ConcreteIsOffCurvePda`). -/
theorem commitTx_createVaultTokenAccount_pda_and_offCurve
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid s1 : SvmState} (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes progId)
    (hPriv : sMid.callerSlotPrivileges = (serializeTx c metas signers ix progId).callerSlotPrivileges)
    (hSpLo : 201 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {iSys iVault : Nat} (hiSys : iSys < metas.length) (hiVault : iVault < metas.length)
    (hNdSys : ((txAccSpecs c metas signers)[iSys]'(by rw [txAccSpecs_length]; exact hiSys)).isDup = false)
    (hNdVault : ((txAccSpecs c metas signers)[iVault]'(by rw [txAccSpecs_length]; exact hiVault)).isDup = false)
    (hSysKey : (metas[iSys]'hiSys).key = systemProgId)
    (hAgreeSys : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSys) 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hAgreeVault : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    {space : UInt64} (hSpaceLe : space.toNat ≤ ABI.maxPermittedDataIncrease.toNat)
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hNotMem : (metas[iVault]'hiVault).key ∉ signers)
    (hAlloc : CPI.systemAllocateSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSys) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) space tagU32 keySeedPtr bump sMid = .ok () s1) :
    pdaDerive (pda3SeedsBytes tagU32 (readPubkey sMid keySeedPtr) bump) (pubkeyToBytes progId) = pubkeyToBytes (metas[iVault]'hiVault).key ∧
    ConcreteIsOffCurvePda (metas[iVault]'hiVault).key := by
  have hIS := serializeTx_slot_info c metas signers ix progId hB hiSys hNdSys
  have hIV := serializeTx_slot_info c metas signers ix progId hB hiVault hNdVault
  have hSig0 : accCallerSigner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iVault) = false :=
    Bool.eq_false_iff.mpr fun hT =>
      hNotMem ((accCallerSigner_iff_mem_signers c metas signers ix progId hB hPriv hiVault hNdVault).mp hT)
  have hPda := cpi_systemAllocateSigned_implies_pda_and_offCurve hPol hHand hSpLo hSpHi
    hIS.1 (by have := hIS.2.1; omega) ((slot_key_eq_of_agree hB hiSys hNdSys (by decide) hAgreeSys).trans hSysKey)
    hIV.1 (by have := hIV.2.1; omega) hSeedLo hSeedNW hSig0 hAlloc
  rw [hCaller, slot_key_eq_of_agree hB hiVault hNdVault (by decide) hAgreeVault] at hPda
  exact hPda

/-! ### 5. General (Native + Non-Native, Delegated + Non-Delegated) `TransferChecked` Specs -/

/-- `[108, 121)` (state, `isNative` option+flag, native amount) of the source account is never written by
    an SPL `TransferChecked` (op 12), for native/non-native and delegated/non-delegated transfers alike. -/
private theorem defaultCpiHandler_splTransferChecked_midFrame
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos mem inv = some (src :: mint :: dst :: auth :: rest))
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64) (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDisjSD : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8)
    (hDisjSL : spansDisjoint src.lamportsPtr 8 (src.dataPtr + 64) 65)
    (hDisjDL : spansDisjoint dst.lamportsPtr 8 (src.dataPtr + 64) 65)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    ∀ x : UInt64, inSpan (src.dataPtr + 108) 13 x → mem' x = mem x := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 && memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c && memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
  have hLen10 : ¬ (inv.dataLen < 10) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
      mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
      !memEq32 mem src.dataPtr mint.keyPtr) = true
  · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
  simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
      cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
      memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
      (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
      memEq32 mem src.dataPtr dst.dataPtr)) = true
  · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
  simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
  · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
  simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hNoAuth : (!(if memReadU32 mem (src.dataPtr + 72) == 1 &&
      memEq32 mem (src.dataPtr + 76) auth.keyPtr then
      decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
      else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) = true
  · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
  simp only [hNoAuth, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
  · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
  simp only [hLowBal, hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
  let amt := memReadU64 mem (inv.dataPtr + 1)
  let isDel := (memReadU32 mem (src.dataPtr + 72) == 1) &&
    memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
  let m0 := if isDel then
      let newDel := memReadU64 mem (src.dataPtr + 121) - amt
      let md := memWriteU64 mem (src.dataPtr + 121) newDel
      if newDel == 0 then memWriteU32 md (src.dataPtr + 72) 0 else md
    else mem
  let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
  let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
  let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
  change (if dstAmt + amt < dstAmt then (1, mem)
    else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
      if (decide (memReadU64 m2 src.lamportsPtr < amt) || decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true then (1, mem)
      else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt)) dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt))
    else (0, m2)) = (0, mem') at hOk
  intro x hx
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h13 : (13 : UInt64).toNat = 13 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
  have h57 : (57 : UInt64).toNat = 57 := rfl
  have h64 : (src.dataPtr + 64).toNat + 44 ≤ 2 ^ 64 := by omega
  have h72Eq : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by rw [u64_add_assoc]; rfl
  have h121Eq : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by rw [u64_add_assoc]; rfl
  have h108Eq : src.dataPtr + 108 = src.dataPtr + 64 + 44 := by rw [u64_add_assoc]; rfl
  have hn72 : (src.dataPtr + 72).toNat = (src.dataPtr + 64).toNat + 8 := by rw [h72Eq, u64_add_toNat_noWrap (by omega), h8]
  have hn121 : (src.dataPtr + 121).toNat = (src.dataPtr + 64).toNat + 57 := by rw [h121Eq, u64_add_toNat_noWrap (by omega), h57]
  have hn108 : (src.dataPtr + 108).toNat = (src.dataPtr + 64).toNat + 44 := by
    have h44 : (44 : UInt64).toNat = 44 := rfl
    rw [h108Eq, u64_add_toNat_noWrap (by omega), h44]
  have hx' : (src.dataPtr + 108).toNat ≤ x.toNat ∧ x.toNat < (src.dataPtr + 108).toNat + 13 := by
    unfold inSpan at hx; rw [h13] at hx; exact hx
  have h72NW : (src.dataPtr + 72).toNat + 4 ≤ 2 ^ 64 := by omega
  have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by omega
  have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := fun hin => by unfold inSpan at hin; omega
  have hx72 : ¬ inSpanNat (src.dataPtr + 72) 4 x := fun hin => by
    unfold inSpanNat at hin
    omega
  have hxS : ¬ inSpan (src.dataPtr + 64) 8 x := fun hin => by unfold inSpan at hin; omega
  have hxD : ¬ inSpan (dst.dataPtr + 64) 8 x := fun hin => by
    have := not_inSpan_of_spansDisjoint hDisjSD hin
    apply this; unfold inSpan at hin ⊢; omega
  have hxSL : ¬ inSpan src.lamportsPtr 8 x := fun hin => by
    have := not_inSpan_of_spansDisjoint hDisjSL (show inSpan (src.dataPtr + 64) 65 x by unfold inSpan; omega)
    exact this hin
  have hxDL : ¬ inSpan dst.lamportsPtr 8 x := fun hin => by
    have := not_inSpan_of_spansDisjoint hDisjDL (show inSpan (src.dataPtr + 64) 65 x by unfold inSpan; omega)
    exact this hin
  have hm0 : m0 x = mem x := by
    dsimp only [m0]; split
    · split
      · rw [memWriteU32_outside _ _ x 0 h72NW hx72, memWriteU64_outside mem _ x _ h121NW hx121]
      · exact memWriteU64_outside mem _ x _ h121NW hx121
    · rfl
  have hSrcNW8 : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have hm2 : m2 x = mem x := by
    dsimp only [m2, m1]
    rw [memWriteU64_outside _ _ x _ hDstDNW hxD, memWriteU64_outside _ _ x _ hSrcNW8 hxS]; exact hm0
  by_cases hOv : dstAmt + amt < dstAmt
  · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
  · simp -zeta only [hOv, ↓reduceIte] at hOk
    by_cases hNat : (memReadU32 mem (src.dataPtr + 109) != 0) = true
    · simp -zeta only [hNat, ↓reduceIte] at hOk
      by_cases hLamBad : (decide (memReadU64 m2 src.lamportsPtr < amt) ||
          decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true
      · simp -zeta only [hLamBad, ↓reduceIte] at hOk; cases hOk
      simp -zeta only [hLamBad, Bool.false_eq_true, ↓reduceIte] at hOk
      injection hOk with _ hm'; subst hm'
      rw [memWriteU64_outside _ _ x _ hDstLNW hxDL, memWriteU64_outside _ _ x _ hSrcLNW hxSL]; exact hm2
    · simp -zeta only [hNat, Bool.false_eq_true, ↓reduceIte] at hOk
      injection hOk with _ hm'; subst hm'; exact hm2

/-- Exact natural-number equations for SPL transfer lamports, including both no-wrap checks. -/
def TransferLamports (native : UInt32) (amt src dst src' dst' : UInt64) : Prop :=
  let moved := if native = 0 then 0 else amt.toNat
  src'.toNat + moved = src.toNat ∧ dst'.toNat = dst.toNat + moved

/-- The low-level handler uses independent pointers. Serialized slots supply their separation. -/
abbrev SplHandlerLamports (mem mem' : UInt64 → UInt8) (src dst : CpiAccountInfo) (amt : UInt64) : Prop :=
  spansDisjoint src.lamportsPtr 8 dst.lamportsPtr 8 →
    TransferLamports (memReadU32 mem (src.dataPtr + 109)) amt
      (memReadU64 mem src.lamportsPtr) (memReadU64 mem dst.lamportsPtr)
      (memReadU64 mem' src.lamportsPtr) (memReadU64 mem' dst.lamportsPtr)

private theorem transferLamports_native {mem m : UInt64 → UInt8} {a b amt : UInt64} {native : UInt32}
    (hn : native ≠ 0) (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (sa : memReadU64 m a = memReadU64 mem a) (sb : memReadU64 m b = memReadU64 mem b)
    (ok : ¬ (decide (memReadU64 m a < amt) || decide (memReadU64 m b + amt < memReadU64 m b)) = true)
    (sep : spansDisjoint a 8 b 8) :
    let out := memWriteU64 (memWriteU64 m a (memReadU64 m a - amt)) b (memReadU64 m b + amt)
    TransferLamports native amt (memReadU64 mem a) (memReadU64 mem b) (memReadU64 out a) (memReadU64 out b) := by
  have sub := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp (show ¬ memReadU64 m a < amt from
    fun bad => ok (by simp [bad])))
  have add := (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp
    (show ¬ memReadU64 m b + amt < memReadU64 m b from fun bad => ok (by simp [bad])))
  dsimp only [TransferLamports]
  rw [ite_eq_right hn, memReadU64_writeU64_disjoint _ _ _ _ hb ha (spansDisjoint_symm sep),
    memReadU64_writeU64_same, memReadU64_writeU64_same, u64_sub_toNat_noWrap sub, u64_add_toNat_noWrap add,
    Nat.sub_add_cancel sub, sa, sb]
  exact ⟨rfl, rfl⟩

private theorem defaultCpiHandler_splTransferChecked_both_core
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos mem inv = some (src :: mint :: dst :: auth :: rest))
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64) (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDisjSD : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8)
    (hDisjSL_SD : spansDisjoint src.lamportsPtr 8 (src.dataPtr + 64) 65)
    (hDisjSL_DD : spansDisjoint src.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hDisjDL_SD : spansDisjoint dst.lamportsPtr 8 (src.dataPtr + 64) 65)
    (hDisjDL_DD : spansDisjoint dst.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧ cpiCalleeIsWritable mem inv 2 dst = true ∧
    cpiCalleeIsSigner mem inv 3 auth = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧ memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨ memReadU32 mem (src.dataPtr + 72) = 1) ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
    (∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
      ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) ∧
    (memReadU32 mem (src.dataPtr + 72) = 0 →
      memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) ∧
    SplHandlerLamports mem mem' src dst amt := by
  have hBase := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth rest hProg hLen hOp hResolved hOk
  have hGen := defaultCpiHandler_splTransferChecked_general_frame mem mem' inv src mint dst auth rest hProg hLen hOp hResolved hOk hSrcDNW hDstDNW hSrcLNW hDstLNW
  rcases hBase with ⟨hW0, hW2, hS3, hSrcOwn, _, hDstOwn, hSrcSz, hDstSz, _, _, _, _, _, _, _, hAmtLe, _, hNonNatSpec⟩
  rcases hGen with ⟨_, hAuth, hGenFrame⟩
  let amt := memReadU64 mem (inv.dataPtr + 1)
  have kept {m : UInt64 → UInt8} (frame : ∀ x, ¬ inSpan (src.dataPtr + 64) 65 x →
      ¬ inSpan (dst.dataPtr + 64) 8 x → m x = mem x) :
      memReadU64 m src.lamportsPtr = memReadU64 mem src.lamportsPtr ∧
      memReadU64 m dst.lamportsPtr = memReadU64 mem dst.lamportsPtr := by
    have read (a : UInt64) (nw : a.toNat + 8 ≤ 2 ^ 64)
        (s : spansDisjoint a 8 (src.dataPtr + 64) 65) (d : spansDisjoint a 8 (dst.dataPtr + 64) 8) :
        memReadU64 m a = memReadU64 mem a :=
      memReadU64_eq_of_span nw fun x hx => frame x (not_inSpan_of_spansDisjoint (spansDisjoint_symm s) hx)
        (not_inSpan_of_spansDisjoint (spansDisjoint_symm d) hx)
    exact ⟨read _ hSrcLNW hDisjSL_SD hDisjSL_DD, read _ hDstLNW hDisjDL_SD hDisjDL_DD⟩
  have hNatSpec :
      (memReadU64 mem (dst.dataPtr + 64)).toNat + (amt).toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
      (memReadU32 mem (src.dataPtr + 72) = 0 →
        ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
          ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) ∧
      SplHandlerLamports mem mem' src dst amt := by
    by_cases hNN : memReadU32 mem (src.dataPtr + 109) = 0
    · rcases hNonNatSpec hNotSelf hNN hDisjSD hSrcDNW hDstDNW with ⟨hOv, hS', hD', frame⟩
      obtain ⟨sa, sb⟩ := kept frame
      refine ⟨hOv, hS', hD', fun hDel0 x hx1 hx2 _ _ =>
        (defaultCpiHandler_splTransferChecked_delZero_frame mem mem' inv src mint dst auth rest
          hProg hLen hOp hResolved hOk hDel0 hNN (by omega) hDstDNW).2 x hx1 hx2, fun _ => ?_⟩
      simp [TransferLamports, hNN, sa, sb]
    · have hNatT : (memReadU32 mem (src.dataPtr + 109) != 0) = true := bne_iff_ne.mpr hNN
      rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
      have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by rw [hw0, hw1, hw2, hw3]; decide
      have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 && memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c && memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by rw [hw0, hw1, hw2, hw3]; decide
      have hLen1 : ¬ (inv.dataLen < 1) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
      have hLen10 : ¬ (inv.dataLen < 10) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
      unfold defaultCpiHandler at hOk
      simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
        show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
      by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
          mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
          !memEq32 mem src.dataPtr mint.keyPtr) = true
      · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
      simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
          cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
          memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
          (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
          memEq32 mem src.dataPtr dst.dataPtr)) = true
      · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
      simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
      · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
      simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hNoAuth : (!(if memReadU32 mem (src.dataPtr + 72) == 1 &&
          memEq32 mem (src.dataPtr + 76) auth.keyPtr then
          decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
          else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) = true
      · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
      simp only [hNoAuth, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
      · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
      simp only [hLowBal, hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
      let isDel := (memReadU32 mem (src.dataPtr + 72) == 1) &&
        memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
      let m0 := if isDel then
          let newDel := memReadU64 mem (src.dataPtr + 121) - amt
          let md := memWriteU64 mem (src.dataPtr + 121) newDel
          if newDel == 0 then memWriteU32 md (src.dataPtr + 72) 0 else md
        else mem
      let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
      let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
      let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
      change (if dstAmt + amt < dstAmt then (1, mem)
        else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
          if (decide (memReadU64 m2 src.lamportsPtr < amt) || decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true then (1, mem)
          else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt)) dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt))
        else (0, m2)) = (0, mem') at hOk
      by_cases hOv : dstAmt + amt < dstAmt
      · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
      · simp -zeta only [hOv, hNatT, ↓reduceIte] at hOk
        by_cases hLamBad : (decide (memReadU64 m2 src.lamportsPtr < amt) ||
            decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true
        · simp -zeta only [hLamBad, ↓reduceIte] at hOk; cases hOk
        simp -zeta only [hLamBad, Bool.false_eq_true, ↓reduceIte] at hOk
        injection hOk with _ hm'; subst hm'
        have h8 : (8 : UInt64).toNat = 8 := rfl; have h57 : (57 : UInt64).toNat = 57 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
        have h72Eq : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by rw [u64_add_assoc]; rfl
        have h121Eq : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by rw [u64_add_assoc]; rfl
        have h72NW : (src.dataPtr + 72).toNat + 4 ≤ 2 ^ 64 := by
          rw [h72Eq, u64_add_toNat_noWrap (by omega), h8]
          omega
        have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by rw [h121Eq, u64_add_toNat_noWrap (by omega), h57]; omega
        have hm0_out : ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → m0 x = mem x := fun x hx => by
          dsimp only [m0]; split
          · have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := fun hin => hx <| by unfold inSpan at hin ⊢; rw [h121Eq, u64_add_toNat_noWrap (by omega), h57] at hin; omega
            have hx72 : ¬ inSpanNat (src.dataPtr + 72) 4 x := fun hin => hx <| by
              unfold inSpanNat at hin
              unfold inSpan
              rw [h72Eq, u64_add_toNat_noWrap (by omega), h8] at hin
              omega
            split
            · rw [memWriteU32_outside _ _ x 0 h72NW hx72,
                memWriteU64_outside mem _ x _ h121NW hx121]
            · exact memWriteU64_outside mem _ x _ h121NW hx121
          · rfl
        have hSubDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 := by
          unfold spansDisjoint at hDisjSD ⊢; exact hDisjSD.elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by omega))
        have hDstEq : dstAmt = memReadU64 mem (dst.dataPtr + 64) := by
          dsimp only [dstAmt, m1]
          rw [memReadU64_writeU64_disjoint m0 (src.dataPtr + 64) (dst.dataPtr + 64) _ (by omega) hDstDNW hSubDisj]
          exact readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := m0 }) (s2 := { SvmState.empty with mem := mem }) hDstDNW
            (fun x hx => hm0_out x (not_inSpan_of_spansDisjoint hDisjSD hx))
        have narrow {a : UInt64} (h : spansDisjoint a 8 (src.dataPtr + 64) 65) :
            spansDisjoint a 8 (src.dataPtr + 64) 8 := by
          unfold spansDisjoint at h ⊢
          omega
        rw [hDstEq] at hOv
        refine ⟨(u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hOv), ?_, ?_, fun hDel0 x hxS hxD hxSL hxDL => ?_, ?_⟩
        · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW (by omega) (narrow hDisjDL_SD),
              memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW (by omega) (narrow hDisjSL_SD),
              memReadU64_writeU64_disjoint _ _ _ _ hDstDNW (by omega) (spansDisjoint_symm hSubDisj), memReadU64_writeU64_same]
        · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW hDstDNW hDisjDL_DD,
              memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW hDstDNW hDisjSL_DD, memReadU64_writeU64_same, hDstEq]
        · have hDelF : isDel = false := by dsimp only [isDel]; rw [hDel0, show ((0 : UInt32) == 1) = false by decide]; simp
          rw [memWriteU64_outside _ _ x _ hDstLNW hxDL, memWriteU64_outside _ _ x _ hSrcLNW hxSL]
          dsimp only [m2, m1]; rw [memWriteU64_outside _ _ x _ hDstDNW hxD, memWriteU64_outside _ _ x _ (by omega) hxS]
          dsimp only [m0]; rw [hDelF]; simp
        · obtain ⟨sa, sb⟩ := kept (m := m2) fun x hx hy => by
            dsimp only [m2, m1]
            have hx8 : ¬ inSpan (src.dataPtr + 64) 8 x := fun h => hx (by
              unfold inSpan at h ⊢
              omega)
            rw [memWriteU64_outside _ _ _ _ hDstDNW hy, memWriteU64_outside _ _ _ _ (by omega) hx8, hm0_out _ hx]
          exact transferLamports_native hNN hSrcLNW hDstLNW sa sb hLamBad
  obtain ⟨hOv, hSB, hDB, tight, lam⟩ := hNatSpec
  refine ⟨hW0, hW2, hS3, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hAuth, hAmtLe, hOv, hSB, hDB, hGenFrame,
    fun hDel0 => ?_, lam⟩
  exact ⟨hAuth.elim id (fun hd => absurd (hDel0.symm.trans hd) (by decide)), tight hDel0⟩

/-- **Full `TransferChecked` (op 12) Handler Spec — Native & Non-Native, Delegated & Non-Delegated**
    (`defaultCpiHandler_splTransferChecked_full`): no `delegate`/`isNative` side conditions.
    Besides the validation facts, balance debit/credit and the general frame (outside
    `src.data[64..129) ∪ dst.data[64..72) ∪ src.lamports ∪ dst.lamports`), it exports the untouched
    status bytes `src.data[108..121)`, exact lamport movement for disjoint lamport fields and the tight
    `src.data[64..72)` frame when the source has no delegate. -/
theorem defaultCpiHandler_splTransferChecked_full
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos mem inv = some (src :: mint :: dst :: auth :: rest))
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64) (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDisjSD : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8)
    (hDisjSL_SD : spansDisjoint src.lamportsPtr 8 (src.dataPtr + 64) 65)
    (hDisjSL_DD : spansDisjoint src.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hDisjDL_SD : spansDisjoint dst.lamportsPtr 8 (src.dataPtr + 64) 65)
    (hDisjDL_DD : spansDisjoint dst.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧ cpiCalleeIsWritable mem inv 2 dst = true ∧
    cpiCalleeIsSigner mem inv 3 auth = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧ memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    mem (src.dataPtr + 108) = 1 ∧ mem (dst.dataPtr + 108) = 1 ∧
    memEq32 mem src.dataPtr mint.keyPtr = true ∧ memEq32 mem src.dataPtr dst.dataPtr = true ∧
    ((memReadU32 mem (src.dataPtr + 109) != 0) = (memReadU32 mem (dst.dataPtr + 109) != 0)) ∧
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨ memReadU32 mem (src.dataPtr + 72) = 1) ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
    (∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
      ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) ∧
    (∀ x : UInt64, inSpan (src.dataPtr + 108) 13 x → mem' x = mem x) ∧
    (memReadU32 mem (src.dataPtr + 72) = 0 →
      memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) ∧
    SplHandlerLamports mem mem' src dst amt := by
  have hCore := defaultCpiHandler_splTransferChecked_both_core mem mem' inv src mint dst auth rest hProg hLen hOp hResolved
    hNotSelf hSrcDNW hDstDNW hSrcLNW hDstLNW hDisjSD
    hDisjSL_SD hDisjSL_DD hDisjDL_SD hDisjDL_DD hOk
  have hBase := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth rest hProg hLen hOp hResolved hOk
  have hGen := defaultCpiHandler_splTransferChecked_general_frame mem mem' inv src mint dst auth rest hProg hLen hOp hResolved hOk
    hSrcDNW hDstDNW hSrcLNW hDstLNW
  have hMid := defaultCpiHandler_splTransferChecked_midFrame mem mem' inv src mint dst auth rest hProg hLen hOp hResolved
    hNotSelf hSrcDNW hDstDNW hSrcLNW hDstLNW hDisjSD hDisjSL_SD hDisjDL_SD hOk
  rcases hBase with ⟨_, _, _, _, _, _, _, _, _, _, _, hSrcSt, hDstSt, hSrcMint, hSrcDstMint, _⟩
  rcases hCore with ⟨hW0, hW2, hS3, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hAuth, hAmtLe, hNoOv, hSB, hDB, hFr, hDel, lam⟩
  exact ⟨hW0, hW2, hS3, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hSrcSt, hDstSt, hSrcMint, hSrcDstMint, hGen.1, hAuth,
    hAmtLe, hNoOv, hSB, hDB, hFr, hMid, hDel, lam⟩

/-- 65-byte `src.data[64..129)` ∪ 8-byte `dst.data[64..72)` ∪ both lamport fields: the exact (general)
    write footprint of an SPL `TransferChecked`, valid for native & non-native, delegated & not. -/
def SplTransferFootprintGen (src dst : AccountView) (x : UInt64) : Prop :=
  inSpan (AccountView.dataPtr src + 64) 65 x ∨ inSpan (AccountView.dataPtr dst + 64) 8 x ∨
  inSpan (src + ABI.accLamportsOffset) 8 x ∨ inSpan (dst + ABI.accLamportsOffset) 8 x

/-- Tight `src.data[64..72)` ∪ `dst.data[64..72)` ∪ both lamport fields footprint (source without delegate). -/
def SplTransferFootprintTight (src dst : AccountView) (x : UInt64) : Prop :=
  inSpan (AccountView.dataPtr src + 64) 8 x ∨ inSpan (AccountView.dataPtr dst + 64) 8 x ∨
  inSpan (src + ABI.accLamportsOffset) 8 x ∨ inSpan (dst + ABI.accLamportsOffset) 8 x


private theorem dpAdd {a : AccountView} (c : UInt64) (n : Nat) (hc : c.toNat = n)
    (h : a.toNat + 88 + n < 2 ^ 64) : (AccountView.dataPtr a + c).toNat = a.toNat + 88 + n := by
  have hD := dataPtr_toNat_of_lt (a := a) (by omega)
  rw [u64_add_toNat_noWrap (by omega), hc, hD]

/-- Regions inside the source/dest slot that avoid the `TransferChecked` write footprint are unchanged. -/
private theorem splPost_region {s0 sPost : SvmState} {source dest : AccountView}
    (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hSlotDisjNat : source.toNat + 253 ≤ dest.toNat ∨ dest.toNat + 253 ≤ source.toNat)
    (hGen : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x →
      TokenAccountBytes source x ∨ TokenAccountBytes dest x → sPost.mem x = s0.mem x)
    (p : UInt64) (len : Nat) (hLo : ACC_MEM_LO.toNat ≤ p.toNat)
    (hReg : (source.toNat + 40 ≤ p.toNat ∧ p.toNat + len ≤ source.toNat + 72) ∨
      (source.toNat + 80 ≤ p.toNat ∧ p.toNat + len ≤ source.toNat + 152) ∨
      (source.toNat + 217 ≤ p.toNat ∧ p.toNat + len ≤ source.toNat + 253) ∨
      (dest.toNat + 40 ≤ p.toNat ∧ p.toNat + len ≤ dest.toNat + 72) ∨
      (dest.toNat + 80 ≤ p.toNat ∧ p.toNat + len ≤ dest.toNat + 152) ∨
      (dest.toNat + 160 ≤ p.toNat ∧ p.toNat + len ≤ dest.toNat + 253)) :
    ∀ x, inSpanNat p len x → sPost.mem x = s0.mem x := by
  intro x hx
  unfold inSpanNat at hx
  refine hGen x (by omega) (fun hf => ?_) (by unfold TokenAccountBytes; omega)
  have hS64 := dpAdd (a := source) 64 64 rfl (by omega)
  have hD64 := dpAdd (a := dest) 64 64 rfl (by omega)
  have hSL : (source + ABI.accLamportsOffset).toNat = source.toNat + 72 := ptr_add (b := source) ABI.accLamportsOffset 72 (by omega)
  have hDL : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := ptr_add (b := dest) ABI.accLamportsOffset 72 (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
  rcases hf with f | f | f | f <;> (unfold inSpan at f; omega)

private theorem splPost_pk {s0 sPost : SvmState} {source dest : AccountView}
    (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hSlotDisjNat : source.toNat + 253 ≤ dest.toNat ∨ dest.toNat + 253 ≤ source.toNat)
    (hGen : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x →
      TokenAccountBytes source x ∨ TokenAccountBytes dest x → sPost.mem x = s0.mem x)
    (p : UInt64) (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 32 < 2 ^ 64)
    (hReg : (source.toNat + 40 ≤ p.toNat ∧ p.toNat + 32 ≤ source.toNat + 72) ∨
      (source.toNat + 80 ≤ p.toNat ∧ p.toNat + 32 ≤ source.toNat + 152) ∨
      (source.toNat + 217 ≤ p.toNat ∧ p.toNat + 32 ≤ source.toNat + 253) ∨
      (dest.toNat + 40 ≤ p.toNat ∧ p.toNat + 32 ≤ dest.toNat + 72) ∨
      (dest.toNat + 80 ≤ p.toNat ∧ p.toNat + 32 ≤ dest.toNat + 152) ∨
      (dest.toNat + 160 ≤ p.toNat ∧ p.toNat + 32 ≤ dest.toNat + 253)) :
    readPubkey sPost p = readPubkey s0 p :=
  readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    splPost_region hSrcNW hDstNW hSlotDisjNat hGen p 32 hLo hReg x
      (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨hx.1, by omega⟩)

private theorem splPost_u64 {s0 sPost : SvmState} {source dest : AccountView}
    (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hSlotDisjNat : source.toNat + 253 ≤ dest.toNat ∨ dest.toNat + 253 ≤ source.toNat)
    (hGen : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x →
      TokenAccountBytes source x ∨ TokenAccountBytes dest x → sPost.mem x = s0.mem x)
    (p : UInt64) (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 8 < 2 ^ 64)
    (hReg : (source.toNat + 40 ≤ p.toNat ∧ p.toNat + 8 ≤ source.toNat + 72) ∨
      (source.toNat + 80 ≤ p.toNat ∧ p.toNat + 8 ≤ source.toNat + 152) ∨
      (source.toNat + 217 ≤ p.toNat ∧ p.toNat + 8 ≤ source.toNat + 253) ∨
      (dest.toNat + 40 ≤ p.toNat ∧ p.toNat + 8 ≤ dest.toNat + 72) ∨
      (dest.toNat + 80 ≤ p.toNat ∧ p.toNat + 8 ≤ dest.toNat + 152) ∨
      (dest.toNat + 160 ≤ p.toNat ∧ p.toNat + 8 ≤ dest.toNat + 253)) :
    sPost.readU64 p = s0.readU64 p :=
  readU64_eq_of_memEqRange (by omega) fun x hx =>
    splPost_region hSrcNW hDstNW hSlotDisjNat hGen p 8 hLo hReg x
      (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, by omega⟩)

private theorem splPost_u32 {s0 sPost : SvmState} {source dest : AccountView}
    (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hSlotDisjNat : source.toNat + 253 ≤ dest.toNat ∨ dest.toNat + 253 ≤ source.toNat)
    (hGen : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x →
      TokenAccountBytes source x ∨ TokenAccountBytes dest x → sPost.mem x = s0.mem x)
    (p : UInt64) (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 4 < 2 ^ 64)
    (hReg : (source.toNat + 40 ≤ p.toNat ∧ p.toNat + 4 ≤ source.toNat + 72) ∨
      (source.toNat + 80 ≤ p.toNat ∧ p.toNat + 4 ≤ source.toNat + 152) ∨
      (source.toNat + 217 ≤ p.toNat ∧ p.toNat + 4 ≤ source.toNat + 253) ∨
      (dest.toNat + 40 ≤ p.toNat ∧ p.toNat + 4 ≤ dest.toNat + 72) ∨
      (dest.toNat + 80 ≤ p.toNat ∧ p.toNat + 4 ≤ dest.toNat + 152) ∨
      (dest.toNat + 160 ≤ p.toNat ∧ p.toNat + 4 ≤ dest.toNat + 253)) :
    sPost.readU32 p = s0.readU32 p :=
  readU32_eq_of_memEqRange (by omega) fun x hx =>
    splPost_region hSrcNW hDstNW hSlotDisjNat hGen p 4 hLo hReg x
      (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨hx.1, by omega⟩)

theorem splTransfer_post_reads_pk {s0 sPost : SvmState} {source dest : AccountView}
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hSlotDisjNat : source.toNat + 253 ≤ dest.toNat ∨ dest.toNat + 253 ≤ source.toNat)
    (hGen : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x →
      TokenAccountBytes source x ∨ TokenAccountBytes dest x → sPost.mem x = s0.mem x) :
    accOwner sPost source = accOwner s0 source ∧ accOwner sPost dest = accOwner s0 dest ∧
    splMint sPost source = splMint s0 source ∧ splMint sPost dest = splMint s0 dest ∧
    splOwner sPost source = splOwner s0 source ∧ splOwner sPost dest = splOwner s0 dest := by
  have hSO := ownerPtr_toNat_of_lt (a := source) (by omega); have hDO := ownerPtr_toNat_of_lt (a := dest) (by omega)
  have hSD := dataPtr_toNat_of_lt (a := source) (by omega); have hDD := dataPtr_toNat_of_lt (a := dest) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact splPost_pk hSrcNW hDstNW hSlotDisjNat hGen _ (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
  · exact splPost_pk hSrcNW hDstNW hSlotDisjNat hGen _ (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  · unfold splMint SPL_TOKEN_MINT_OFF; rw [u64_add_0]
    exact splPost_pk hSrcNW hDstNW hSlotDisjNat hGen _ (by omega) (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · unfold splMint SPL_TOKEN_MINT_OFF; rw [u64_add_0]
    exact splPost_pk hSrcNW hDstNW hSlotDisjNat hGen _ (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · have h := dpAdd (a := source) 32 32 rfl (by omega)
    unfold splOwner SPL_TOKEN_OWNER_OFF
    exact splPost_pk hSrcNW hDstNW hSlotDisjNat hGen _ (by omega) (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · have h := dpAdd (a := dest) 32 32 rfl (by omega)
    unfold splOwner SPL_TOKEN_OWNER_OFF
    exact splPost_pk hSrcNW hDstNW hSlotDisjNat hGen _ (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))

private theorem splTransfer_post_reads_len_state {s0 sPost : SvmState} {source dest : AccountView}
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hSlotDisjNat : source.toNat + 253 ≤ dest.toNat ∨ dest.toNat + 253 ≤ source.toNat)
    (hGen : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x →
      TokenAccountBytes source x ∨ TokenAccountBytes dest x → sPost.mem x = s0.mem x)
    (hMid : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpan (AccountView.dataPtr source + 108) 13 x → sPost.mem x = s0.mem x) :
    sPost.readU64 (source + ABI.accDataLenOffset) = s0.readU64 (source + ABI.accDataLenOffset) ∧
    sPost.readU64 (dest + ABI.accDataLenOffset) = s0.readU64 (dest + ABI.accDataLenOffset) ∧
    splState sPost source = splState s0 source ∧ splState sPost dest = splState s0 dest := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ptr_add (b := source) ABI.accDataLenOffset 80 (by omega)
    exact splPost_u64 hSrcNW hDstNW hSlotDisjNat hGen _ (by omega) (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · have h := ptr_add (b := dest) ABI.accDataLenOffset 80 (by omega)
    exact splPost_u64 hSrcNW hDstNW hSlotDisjNat hGen _ (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · have h := dpAdd (a := source) 108 108 rfl (by omega)
    unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8
    exact hMid _ (by omega) ⟨Nat.le_refl _, by have : (13 : UInt64).toNat = 13 := rfl; omega⟩
  · have h := dpAdd (a := dest) 108 108 rfl (by omega)
    unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8
    exact splPost_region hSrcNW hDstNW hSlotDisjNat hGen _ 1 (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))) _ ⟨Nat.le_refl _, by omega⟩

private theorem splTransfer_post_reads_u32 {s0 sPost : SvmState} {source dest : AccountView}
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 + 10240 < 2 ^ 64)
    (hSlotDisjNat : source.toNat + 253 ≤ dest.toNat ∨ dest.toNat + 253 ≤ source.toNat)
    (hGen : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x →
      TokenAccountBytes source x ∨ TokenAccountBytes dest x → sPost.mem x = s0.mem x)
    (hMid : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpan (AccountView.dataPtr source + 108) 13 x → sPost.mem x = s0.mem x)
    (hTight : s0.readU32 (AccountView.dataPtr source + 72) = 0 →
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → TokenAccountBytes source x ∨ TokenAccountBytes dest x →
        ¬ SplTransferFootprintTight source dest x → sPost.mem x = s0.mem x) :
    sPost.readU32 (AccountView.dataPtr source + 109) = s0.readU32 (AccountView.dataPtr source + 109) ∧
    sPost.readU32 (AccountView.dataPtr dest + 109) = s0.readU32 (AccountView.dataPtr dest + 109) ∧
    sPost.readU32 (AccountView.dataPtr dest + 72) = s0.readU32 (AccountView.dataPtr dest + 72) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 → sPost.readU32 (AccountView.dataPtr source + 72) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := dpAdd (a := source) 109 109 rfl (by omega)
    have h108 := dpAdd (a := source) 108 108 rfl (by omega)
    exact readU32_eq_of_memEqRange (by omega) fun x hx => hMid x (by unfold inSpan at hx; omega)
      (by unfold inSpan at hx ⊢; have : (13 : UInt64).toNat = 13 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega)
  · have h := dpAdd (a := dest) 109 109 rfl (by omega)
    exact splPost_u32 hSrcNW hDstNW hSlotDisjNat hGen _ (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
  · have h := dpAdd (a := dest) 72 72 rfl (by omega)
    exact splPost_u32 hSrcNW hDstNW hSlotDisjNat hGen _ (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
  · intro hDel0
    have h := dpAdd (a := source) 72 72 rfl (by omega)
    have hSL : (source + ABI.accLamportsOffset).toNat = source.toNat + 72 := ptr_add (b := source) ABI.accLamportsOffset 72 (by omega)
    have hDL : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := ptr_add (b := dest) ABI.accLamportsOffset 72 (by omega)
    have hS64 := dpAdd (a := source) 64 64 rfl (by omega)
    have hD64 := dpAdd (a := dest) 64 64 rfl (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [show sPost.readU32 (AccountView.dataPtr source + 72) = s0.readU32 (AccountView.dataPtr source + 72) from
      readU32_eq_of_memEqRange (by omega) fun x hx => hTight hDel0 x (by unfold inSpan at hx; omega) (by refine Or.inl ?_; unfold TokenAccountBytes; unfold inSpan at hx; omega) fun hf => by
        rcases hf with f | f | f | f <;> (unfold inSpan at f hx; omega)]
    exact hDel0

/-- Lamports read from the actual caller states before and after a distinct-account transfer. -/
abbrev SplTransferLamports (s t : SvmState) (src dst : AccountView) (amt : UInt64) : Prop :=
  TransferLamports (s.readU32 (AccountView.dataPtr src + 109)) amt
    (s.readU64 (src + ABI.accLamportsOffset)) (s.readU64 (dst + ABI.accLamportsOffset))
    (t.readU64 (src + ABI.accLamportsOffset)) (t.readU64 (dst + ABI.accLamportsOffset))

private theorem transferLamports_of_above {s u t : SvmState} {src dst : AccountView} {amt : UInt64}
    (hs : ACC_MEM_LO.toNat ≤ src.toNat) (hs' : src.toNat + 253 < 2 ^ 64)
    (hd : ACC_MEM_LO.toNat ≤ dst.toNat) (hd' : dst.toNat + 253 < 2 ^ 64)
    (same : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x)
    (h : SplTransferLamports u t src dst amt) : SplTransferLamports s t src dst amt := by
  have a := ptr_add (b := src) ABI.accLamportsOffset 72 (by omega)
  have b := ptr_add (b := dst) ABI.accLamportsOffset 72 (by omega)
  have c := dataPtr_toNat_of_lt (a := src) (by omega)
  have d := ptr_add (b := AccountView.dataPtr src) 109 109 (by omega)
  unfold SplTransferLamports at h
  rw [u32_eq_abv _ (by omega) (by omega) same, u64_eq_abv _ (by omega) (by omega) same,
    u64_eq_abv _ (by omega) (by omega) same] at h
  exact h

private theorem owned_lamports_writeback {s t : SvmState} {m : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} {i : Nat}
    (write : ∀ a, t.mem a = if cpiAddrWritable s.mem m inv a (cpiModeOf s inv) then m a else if cpiClears s inv a then 0 else s.mem a)
    (active : info ∈ cpiActiveInfos s.mem inv) (w : cpiCalleeIsWritable s.mem inv i info = true)
    (owner : memEq32 s.mem info.ownerPtr inv.progKeyPtr = true) (nw : info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 info.lamportsPtr = memReadU64 m info.lamportsPtr := by
  refine memReadU64_eq_of_span (m1 := t.mem) nw fun x hx => ?_
  rw [write x, ite_eq_left]
  apply cpiAddrWritable_mono_mode
  refine List.any_eq_true.mpr ⟨info, active, ?_⟩
  have inside : x - info.lamportsPtr < 8 := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [u64_sub_toNat_noWrap hx.1]
    unfold inSpan at hx
    omega
  simp [cpiAccountWritable, cpiWriteWindowOf, cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w,
    owner, CpiWriteWindow.contains, inside]

private theorem mirrorExecTransferChecked_general_core
    {hCpi : VerifyCpiHandler}
    (hModel : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 12 → hCpi mem inv = defaultCpiHandler mem inv)
    {tokProg source mint dest authority : AccountView} {accs4Ptr signersPtr : Ptr}
    {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 344 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc0 : s0.readU64 accs4Ptr = source) (hAcc1 : s0.readU64 (accs4Ptr + 8) = mint)
    (hAcc2 : s0.readU64 (accs4Ptr + 16) = dest) (hAcc3 : s0.readU64 (accs4Ptr + 24) = authority)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat)
    (hSrcNW : source.toNat + 88 + (s0.readU64 (source + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat)
    (hDstNW : dest.toNat + 88 + (s0.readU64 (dest + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hExec : mirrorExecTransferChecked tokProg accs4Ptr amount decimals signersPtr s0 = .ok () sPost) :
    let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
    let buf := s0.stackSp - 344
    (sPost.stackSp = buf ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    sPost.slot = s0.slot ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    (splOwner s0 source = accKey s0 authority ∨ s0.readU32 (AccountView.dataPtr source + 72) = 1) ∧
    splOwner sPost source = splOwner s0 source ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = s0.readU32 (AccountView.dataPtr source + 109) ∧
    sPost.readU32 (AccountView.dataPtr dest + 109) = s0.readU32 (AccountView.dataPtr dest + 109) ∧
    ((s0.readU32 (AccountView.dataPtr source + 109) != 0) = (s0.readU32 (AccountView.dataPtr dest + 109) != 0)) ∧
    sPost.readU32 (AccountView.dataPtr dest + 72) = s0.readU32 (AccountView.dataPtr dest + 72) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 → sPost.readU32 (AccountView.dataPtr source + 72) = 0) ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    ((∃ a ∈ [source, mint, dest, authority],
        accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true) ∨
      ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat buf 344 x → sPrep.mem x = s0.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr authority) signersPtr signersLen = true) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 →
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintTight source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splState s0 source = 1 ∧ splState s0 dest = 1 ∧
    SplTransferLamports s0 sPost source dest amount) ∧
    (splOwner s0 source = accKey s0 authority ∨
      (s0.readU32 (AccountView.dataPtr source + 72) = 1 ∧
        readPubkey s0 (AccountView.dataPtr source + 76) = accKey s0 authority ∧
        amount.toNat ≤ (s0.readU64 (AccountView.dataPtr source + 121)).toNat)) := by
  obtain ⟨sPrep, sI0, sI2, proposedMem, hAbvI0, hAbvI2, hPrepOut, hAboveEq, hPrepSp, hPrepHand, hPrepCaller,
    hPrepPriv, hPrepOrig, hSpPost, hHandPost, hCallerPost, hSlotPost, hInvProg, hInvDP, hInvDL, hOp12, hAmt,
    hInvInfos, ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMR0, hMR1, hMR2, hMR3⟩, hProgSpl, hPrivValid, hDefOk, hMemPost⟩ :=
    mirrorExecTransferChecked_base_of_model hModel hHand hSpLo hSpHi hAcc0 hAcc1 hAcc2 hAcc3 hTokLo (by omega)
      hTokId hSrcLo (by omega) hDstLo (by omega) hExec
  have hRS1 := accHeader_eq_of_above hMintLo (by omega) hAbvI0
  have hRS3 := accHeader_eq_of_above hAuthLo (by omega) hAbvI2
  dsimp only [tcInfo] at hInvInfos
  rw [hRS1.1, hRS1.2.1, hRS1.2.2, hRS3.1, hRS3.2.1, hRS3.2.2] at hInvInfos
  let b := s0.stackSp - 344
  have hBufEq : s0.stackSp - 344 = b := rfl
  let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  have hNotSelf : memEq32 sPrep.mem (AccountView.keyPtr source) (AccountView.keyPtr dest) = false := by
    cases heq : memEq32 sPrep.mem (AccountView.keyPtr source) (AccountView.keyPtr dest)
    · rfl
    · exfalso
      apply hDistinct
      have hEqP : accKey sPrep source = accKey sPrep dest := (memEq32_iff_readPubkey sPrep _ _).mp heq
      rw [key_eq_abv source hSrcLo (by omega) hAboveEq, key_eq_abv dest hDstLo (by omega) hAboveEq] at hEqP
      exact hEqP
  obtain ⟨dst', auth', _, hDstEq, _, hAuthMem, hAuthKey, hInvRes⟩ :=
    resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem proposedMem inv _ _ _ _
      hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvInfos
      hInvMLen hMPtrNe0 (by rw [hInvMPtr]; exact hMR0) (by rw [hInvMPtr]; exact hMR1)
      (by rw [hInvMPtr]; exact hMR2) (by rw [hInvMPtr]; exact hMR3) hDefOk
  have hDstEq' : dst' = tcInfo s0 (b + 216) dest := hDstEq hNotSelf
  subst hDstEq'
  have hTC := defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem inv _ _ _ auth' []
    hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvRes hDefOk
  rcases hTC with ⟨_, _, _, _, _, _, hSrcSz0, hDstSz0, hMintSz0, _⟩
  have hSrcSz165 : s0.readU64 (source + ABI.accDataLenOffset) = 165 := hSrcSz0
  have hDstSz165 : s0.readU64 (dest + ABI.accDataLenOffset) = 165 := hDstSz0
  have h165 : (165 : UInt64).toNat = 165 := rfl
  rw [hSrcSz165, h165] at hSrcNW; rw [hDstSz165, h165] at hDstNW
  have hSrcD := dataPtr_toNat_of_lt (a := source) (by omega); have hDstD := dataPtr_toNat_of_lt (a := dest) (by omega)
  have hS64 : (AccountView.dataPtr source + 64).toNat = source.toNat + 152 := by rw [ptr_add 64 64 (by omega), hSrcD]
  have hD64 : (AccountView.dataPtr dest + 64).toNat = dest.toNat + 152 := by rw [ptr_add 64 64 (by omega), hDstD]
  have hSL : (source + ABI.accLamportsOffset).toNat = source.toNat + 72 := ptr_add ABI.accLamportsOffset 72 (by omega)
  have hDL : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := ptr_add ABI.accLamportsOffset 72 (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have hSlotDisjNat : source.toNat + 253 ≤ dest.toNat ∨ dest.toNat + 253 ≤ source.toNat := by
    unfold spansDisjoint at hSlotsDisj; omega
  have hDisj : spansDisjoint (AccountView.dataPtr source + 64) 65 (AccountView.dataPtr dest + 64) 8 := by
    unfold spansDisjoint; omega
  have hDisjSL : spansDisjoint (source + ABI.accLamportsOffset) 8 (AccountView.dataPtr source + 64) 65 := by
    unfold spansDisjoint; omega
  have hDisjSLD : spansDisjoint (source + ABI.accLamportsOffset) 8 (AccountView.dataPtr dest + 64) 8 := by
    unfold spansDisjoint; omega
  have hDisjDL : spansDisjoint (dest + ABI.accLamportsOffset) 8 (AccountView.dataPtr source + 64) 65 := by
    unfold spansDisjoint; omega
  have hDisjDLD : spansDisjoint (dest + ABI.accLamportsOffset) 8 (AccountView.dataPtr dest + 64) 8 := by
    unfold spansDisjoint; omega
  have hFull := defaultCpiHandler_splTransferChecked_full sPrep.mem proposedMem inv _ _ _ auth' []
    hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInvRes hNotSelf
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    hDisj hDisjSL hDisjSLD hDisjDL hDisjDLD hDefOk
  rcases hFull with ⟨hW0, hW2, hS3, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hSrcSt, hDstSt, hSrcMint, hSrcDstMint, hNatEqP, hAuth,
    hBalLe, hNoOvP, hSrcBalP, hDstBalP, hGenFr, hMidFr, hTight, hLam⟩
  rw [hInvDP, hAmt] at hBalLe hNoOvP hSrcBalP hDstBalP hLam
  have hSrcAct : tcInfo s0 (b + 104) source ∈ cpiActiveInfos sPrep.mem inv :=
    mem_cpiActiveInfos_of_writable_head sPrep.mem inv _ _ hInvInfos hPrivValid
      (cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 _ hW0)
  have hDstAct : tcInfo s0 (b + 216) dest ∈ cpiActiveInfos sPrep.mem inv :=
    resolveDefaultCpiInfos_splTransferChecked_dest_active sPrep.mem inv
      _ _ _ _ auth'
      hPrivValid hInvInfos hInvMLen hMPtrNe0
      (hInvMPtr ▸ hMR0) (hInvMPtr ▸ hMR1)
      (hInvMPtr ▸ hMR2) (hInvMPtr ▸ hMR3)
      hInvRes hNotSelf hMintSz0 hDstSz
      (cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 2 _ hW2)
  have hCpiW : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true →
        proposedMem x = sPrep.mem x) →
      cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true ∨ cpiClears sPrep inv x = false →
      sPost.mem x = s0.mem x := fun x hx hW either => by
    rw [hMemPost x]
    change (if cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true then
      proposedMem x else if cpiClears sPrep inv x then 0 else sPrep.mem x) = _
    by_cases hcw : cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true
    · simp only [hcw, ↓reduceIte]
      rw [hW hcw]
      exact hAboveEq x hx
    · simp only [hcw, Bool.false_eq_true, ↓reduceIte, either.resolve_left hcw]
      exact hAboveEq x hx
  have hHeld : ∀ x, TokenAccountBytes source x ∨ TokenAccountBytes dest x →
      cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true := fun x held =>
    held.elim (tokenBytes_writable _ source 0 hSrcAct hW0 hSrcOwn hSrcSz (by omega) x)
      (tokenBytes_writable _ dest 2 hDstAct hW2 hDstOwn hDstSz (by omega) x)
  have hEither : ∀ x, TransferKeeps s0 source mint dest authority x →
      cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true ∨ cpiClears sPrep inv x = false :=
    fun x keeps => by
      rcases keeps with clear | held
      · exact .inr (cpiClears_false_of_transfer hAboveEq hPrepCaller hPrepOrig hInvInfos hSrcLo (by omega) hDstLo
          (by omega) hMintLo (by omega) hAuthLo (by omega) clear)
      · exact .inl (hHeld x held)
  have hPostGen : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x :=
    fun x hx hNotF keeps => hCpiW x hx (fun _ =>
      hGenFr x (fun h => hNotF (Or.inl h)) (fun h => hNotF (Or.inr (Or.inl h)))
        (fun h => hNotF (Or.inr (Or.inr (Or.inl h)))) (fun h => hNotF (Or.inr (Or.inr (Or.inr h))))) (hEither x keeps)
  have hPostMid : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSpan (AccountView.dataPtr source + 108) 13 x → sPost.mem x = s0.mem x :=
    fun x hx hin => hCpiW x hx (fun _ => hMidFr x hin) (.inl (hHeld x (.inl (by
      have := dataPtr_toNat_of_lt (a := source) (by omega)
      have at108 : (AccountView.dataPtr source + 108).toNat = source.toNat + 196 := by
        rw [ptr_add 108 108 (by omega), this]
      have : (13 : UInt64).toNat = 13 := rfl
      unfold inSpan at hin
      unfold TokenAccountBytes
      omega))))
  have hSrcBalPre : memReadU64 sPrep.mem (AccountView.dataPtr source + 64) = splBalance s0 source := by
    unfold splBalance SPL_TOKEN_AMOUNT_OFF; exact u64_eq_abv _ (by omega) (by omega) hAboveEq
  have hDstBalPre : memReadU64 sPrep.mem (AccountView.dataPtr dest + 64) = splBalance s0 dest := by
    unfold splBalance SPL_TOKEN_AMOUNT_OFF; exact u64_eq_abv _ (by omega) (by omega) hAboveEq
  rw [hSrcBalPre] at hBalLe; rw [hDstBalPre] at hNoOvP
  have hWrtSpan : ∀ (info : CpiAccountInfo) (acc : AccountView) (idx : Nat), info ∈ cpiActiveInfos sPrep.mem inv →
      cpiCalleeIsWritable sPrep.mem inv idx info = true → memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true →
      info.dataPtr = AccountView.dataPtr acc → info.dataLen = 165 → acc.toNat + 253 + 10240 < 2 ^ 64 →
      ∀ x, inSpan (AccountView.dataPtr acc + 64) 8 x → sPost.mem x = proposedMem x := by
    intro info acc idx hMemI hWI hOwnI hDP hDL hNW x hx
    rw [hMemPost x]
    have hIn : x - info.dataPtr < info.dataLen := by
      rw [hDP, hDL]
      unfold inSpan at hx
      have hD := dataPtr_toNat_of_lt (a := acc) (by omega)
      have h64 : (AccountView.dataPtr acc + 64).toNat = acc.toNat + 152 := by rw [ptr_add 64 64 (by omega), hD]
      exact UInt64.lt_iff_toNat_lt.mpr (by
        rw [u64_sub_toNat_noWrap (by omega)]
        omega)
    have hDLDec : info.dataLen = 165 := hDL
    rw [cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_data sPrep.mem proposedMem inv info x hMemI
      (cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv idx info hWI) hOwnI
      (by
        rw [hDLDec]
        decide)
      (by
        rw [hDLDec]
        decide)
      hIn)]
    rfl
  have hS32 : (AccountView.dataPtr source + 32).toNat = source.toNat + 120 := by rw [ptr_add 32 32 (by omega), hSrcD]
  have hD32 : (AccountView.dataPtr dest + 32).toNat = dest.toNat + 120 := by rw [ptr_add 32 32 (by omega), hDstD]
  have hS108 : (AccountView.dataPtr source + 108).toNat = source.toNat + 196 := by rw [ptr_add 108 108 (by omega), hSrcD]
  have hD108 : (AccountView.dataPtr dest + 108).toNat = dest.toNat + 196 := by rw [ptr_add 108 108 (by omega), hDstD]
  have hD109 : (AccountView.dataPtr dest + 109).toNat = dest.toNat + 197 := by rw [ptr_add 109 109 (by omega), hDstD]
  have hS109 : (AccountView.dataPtr source + 109).toNat = source.toNat + 197 := by rw [ptr_add 109 109 (by omega), hSrcD]
  have hS72 : (AccountView.dataPtr source + 72).toNat = source.toNat + 160 := by rw [ptr_add 72 72 (by omega), hSrcD]
  have hSrcOwnEq : accOwner s0 source = splTokenProgId := by
    have h1 : accOwner sPrep source = accKey sPrep tokProg := by unfold accOwner accKey; rw [← hInvProg]; exact (memEq32_iff_readPubkey sPrep _ _).mp hSrcOwn
    rw [owner_eq_abv source hSrcLo (by omega) hAboveEq, key_eq_abv tokProg hTokLo hTokNW hAboveEq] at h1; exact h1.trans hTokId
  have hDstOwnEq : accOwner s0 dest = splTokenProgId := by
    have h1 : accOwner sPrep dest = accKey sPrep tokProg := by unfold accOwner accKey; rw [← hInvProg]; exact (memEq32_iff_readPubkey sPrep _ _).mp hDstOwn
    rw [owner_eq_abv dest hDstLo (by omega) hAboveEq, key_eq_abv tokProg hTokLo hTokNW hAboveEq] at h1; exact h1.trans hTokId
  have hSrcMintEq : readPubkey s0 (AccountView.dataPtr source) = accKey s0 mint := by
    have h1 : readPubkey sPrep (AccountView.dataPtr source) = accKey sPrep mint := (memEq32_iff_readPubkey sPrep _ _).mp hSrcMint
    rw [pk_eq_abv (AccountView.dataPtr source) (by omega) (by omega) hAboveEq, key_eq_abv mint hMintLo (by omega) hAboveEq] at h1; exact h1
  have hDstMintEq : readPubkey s0 (AccountView.dataPtr dest) = accKey s0 mint := by
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hSrcDstMint
    rw [pk_eq_abv (AccountView.dataPtr source) (by omega) (by omega) hAboveEq, pk_eq_abv (AccountView.dataPtr dest) (by omega) (by omega) hAboveEq] at h1; exact h1.symm.trans hSrcMintEq
  have hAuthS0 : splOwner s0 source = accKey s0 authority ∨ s0.readU32 (AccountView.dataPtr source + 72) = 1 := by
    rcases hAuth with h | h
    · left
      have hEqA : memEq32 sPrep.mem (AccountView.dataPtr source + 32) (AccountView.keyPtr authority) = true := by
        rw [← memEq32_congr_right sPrep.mem (AccountView.dataPtr source + 32) auth'.keyPtr
          (AccountView.keyPtr authority) hAuthKey]
        exact h
      have h1 : splOwner sPrep source = accKey sPrep authority := (memEq32_iff_readPubkey sPrep _ _).mp hEqA
      unfold splOwner SPL_TOKEN_OWNER_OFF at h1 ⊢
      rw [pk_eq_abv (AccountView.dataPtr source + 32) (by omega) (by omega) hAboveEq, key_eq_abv authority hAuthLo hAuthNW hAboveEq] at h1; exact h1
    · right
      exact (u32_eq_abv (AccountView.dataPtr source + 72) (by omega) (by omega) hAboveEq).symm.trans h
  have hNatEq0 : ((s0.readU32 (AccountView.dataPtr source + 109) != 0) = (s0.readU32 (AccountView.dataPtr dest + 109) != 0)) := by
    have e1 : memReadU32 sPrep.mem (AccountView.dataPtr source + 109) = s0.readU32 (AccountView.dataPtr source + 109) :=
      u32_eq_abv _ (by omega) (by omega) hAboveEq
    have e2 : memReadU32 sPrep.mem (AccountView.dataPtr dest + 109) = s0.readU32 (AccountView.dataPtr dest + 109) :=
      u32_eq_abv _ (by omega) (by omega) hAboveEq
    rw [← e1, ← e2]; exact hNatEqP
  have hTightPost : s0.readU32 (AccountView.dataPtr source + 72) = 0 →
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintTight source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x :=
    fun hDel0 x hx hNotF keeps => by
      have hDel0P : memReadU32 sPrep.mem (AccountView.dataPtr source + 72) = 0 :=
        (u32_eq_abv _ (by omega) (by omega) hAboveEq).trans hDel0
      exact hCpiW x hx (fun _ => (hTight hDel0P).2 x (fun h => hNotF (Or.inl h)) (fun h => hNotF (Or.inr (Or.inl h)))
        (fun h => hNotF (Or.inr (Or.inr (Or.inl h)))) (fun h => hNotF (Or.inr (Or.inr (Or.inr h))))) (hEither x keeps)
  have hSrcNW' : source.toNat + 253 + 10240 < 2 ^ 64 := by omega
  have hDstNW' : dest.toNat + 253 + 10240 < 2 ^ 64 := by omega
  obtain ⟨rOwS, rOwD, rMintS, rMintD, rSplOwS, rSplOwD⟩ :=
    splTransfer_post_reads_pk (s0 := s0) (sPost := sPost) hSrcLo hSrcNW' hDstLo hDstNW' hSlotDisjNat (fun x hx hn held => hPostGen x hx hn (.inr held))
  obtain ⟨rLenS, rLenD, rStS, rStD⟩ :=
    splTransfer_post_reads_len_state (s0 := s0) (sPost := sPost) hSrcLo hSrcNW' hDstLo hDstNW' hSlotDisjNat (fun x hx hn held => hPostGen x hx hn (.inr held)) hPostMid
  obtain ⟨rNatS, rNatD, rDelD, rDelS⟩ :=
    splTransfer_post_reads_u32 (s0 := s0) (sPost := sPost) hSrcLo hSrcNW' hDstLo hDstNW' hSlotDisjNat (fun x hx hn held => hPostGen x hx hn (.inr held)) hPostMid (fun h0 x hx held hn => hTightPost h0 x hx hn (.inr held))
  have lam : SplTransferLamports s0 sPost source dest amount := by
    apply transferLamports_of_above hSrcLo (by omega) hDstLo (by omega) hAboveEq
    have sep : spansDisjoint (source + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8 := by
      unfold spansDisjoint
      omega
    have src := owned_lamports_writeback hMemPost hSrcAct hW0 hSrcOwn (by
      dsimp only [tcInfo]
      omega)
    have dst := owned_lamports_writeback hMemPost hDstAct hW2 hDstOwn (by
      dsimp only [tcInfo]
      omega)
    dsimp only [tcInfo] at src dst
    unfold SplTransferLamports
    rw [src, dst]
    exact hLam sep
  have who : (splOwner s0 source = accKey s0 authority ∨
        (s0.readU32 (AccountView.dataPtr source + 72) = 1 ∧
          readPubkey s0 (AccountView.dataPtr source + 76) = accKey s0 authority ∧
          amount.toNat ≤ (s0.readU64 (AccountView.dataPtr source + 121)).toNat)) := by
    have keyOf : ∀ off : UInt64, memEq32 sPrep.mem (AccountView.dataPtr source + off) auth'.keyPtr = true →
        readPubkey sPrep (AccountView.dataPtr source + off) = accKey sPrep authority := fun off h =>
      (memEq32_iff_readPubkey sPrep _ _).mp (by
        rw [← memEq32_congr_right sPrep.mem (AccountView.dataPtr source + off) auth'.keyPtr
          (AccountView.keyPtr authority) hAuthKey]
        exact h)
    have key := key_eq_abv authority hAuthLo hAuthNW hAboveEq
    have h32 : (AccountView.dataPtr source + 32).toNat = source.toNat + 120 := by
      rw [ptr_add 32 32 (by omega), dataPtr_toNat_of_lt (by omega)]
    have h72 : (AccountView.dataPtr source + 72).toNat = source.toNat + 160 := by
      rw [ptr_add 72 72 (by omega), dataPtr_toNat_of_lt (by omega)]
    have h76 : (AccountView.dataPtr source + 76).toNat = source.toNat + 164 := by
      rw [ptr_add 76 76 (by omega), dataPtr_toNat_of_lt (by omega)]
    have h121 : (AccountView.dataPtr source + 121).toNat = source.toNat + 209 := by
      rw [ptr_add 121 121 (by omega), dataPtr_toNat_of_lt (by omega)]
    have long : inv.dataLen ≥ 10 := by
      rw [hInvDL]
      decide
    rcases defaultCpiHandler_splTransferChecked_authority sPrep.mem proposedMem inv _ _ _ auth' [] hProgSpl
        long (hInvDP ▸ hOp12) hInvRes hDefOk with owner | ⟨tag, delegate, enough⟩
    · left
      have h := keyOf 32 owner
      unfold splOwner SPL_TOKEN_OWNER_OFF
      rw [pk_eq_abv (AccountView.dataPtr source + 32) (by omega) (by omega) hAboveEq, key] at h
      exact h
    · right
      have h := keyOf 76 delegate
      rw [pk_eq_abv (AccountView.dataPtr source + 76) (by omega) (by omega) hAboveEq, key] at h
      refine ⟨(u32_eq_abv (AccountView.dataPtr source + 72) (by omega) (by omega) hAboveEq).symm.trans tag, h, ?_⟩
      rw [hInvDP, hAmt] at enough
      exact Nat.le_trans enough (Nat.le_of_eq (congrArg UInt64.toNat
        (u64_eq_abv (AccountView.dataPtr source + 121) (by omega) (by omega) hAboveEq)))
  refine ⟨⟨hSpPost, hHandPost, hCallerPost, hSlotPost,
    hBalLe, hNoOvP, ?_, ?_, rOwS.trans hSrcOwnEq, rOwD.trans hDstOwnEq, rLenS.trans hSrcSz165, rLenD.trans hDstSz165,
    ?_, ?_, hAuthS0, rSplOwS, rSplOwD, ?_, ?_, rNatS, rNatD, hNatEq0, rDelD, rDelS,
    ?_, ?_, ?_, hPostGen, hTightPost,
    hSrcOwnEq, hDstOwnEq, hSrcSz165, hDstSz165, ?_, ?_, lam⟩, who⟩
  · unfold splBalance SPL_TOKEN_AMOUNT_OFF
    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := { SvmState.empty with mem := proposedMem }) (by omega)
      (hWrtSpan _ source 0 hSrcAct hW0 hSrcOwn rfl hSrcSz (by omega))]
    show memReadU64 proposedMem _ = _
    rw [hSrcBalP, hSrcBalPre]
    rfl
  · unfold splBalance SPL_TOKEN_AMOUNT_OFF
    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := { SvmState.empty with mem := proposedMem }) (by omega)
      (hWrtSpan _ dest 2 hDstAct hW2 hDstOwn rfl hDstSz (by omega))]
    show memReadU64 proposedMem _ = _
    rw [hDstBalP, hDstBalPre]
    rfl
  · refine rMintS.trans ?_
    unfold splMint SPL_TOKEN_MINT_OFF; rw [u64_add_0]; exact hSrcMintEq
  · refine rMintD.trans ?_
    unfold splMint SPL_TOKEN_MINT_OFF; rw [u64_add_0]; exact hDstMintEq
  · refine rStS.trans ?_
    unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8; rw [← hAboveEq _ (by omega)]; exact hSrcSt
  · refine rStD.trans ?_
    unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8; rw [← hAboveEq _ (by omega)]; exact hDstSt
  · have hW0' : (cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem
        (tcInfo s0 (b + 104) source)).2 = true := by
      have hw := writable_nz_of_cpi hW0
      change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).2 = true at hw
      rwa [hPrepPriv] at hw
    exact accCallerWritable_of_cpi rfl rfl hSrcLo (by omega) hAboveEq hW0'
  · have hW2' : (cpiCallerPrivileges s0.callerSlotPrivileges sPrep.mem
        (tcInfo s0 (b + 216) dest)).2 = true := by
      have hw := writable_nz_of_cpi hW2
      change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).2 = true at hw
      rwa [hPrepPriv] at hw
    exact accCallerWritable_of_cpi rfl rfl hDstLo (by omega) hAboveEq hW2'
  · have hCheckAuth : ∀ (acc : AccountView) (p : Ptr),
        acc ∈ [source, mint, dest, authority] →
        ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
        auth' = tcInfo s0 p acc →
        (∃ a ∈ [source, mint, dest, authority],
          accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true) ∨
        ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat b 344 x → sPrep.mem x = s0.mem x) ∧
          cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr authority)
            signersPtr (if signersPtr == 0 then 0 else 1) = true := by
      intro acc p hAccMem hAccLo hAccNW hEqInfo
      subst hEqInfo
      by_cases hSig : accCallerSigner s0 acc = true
      · left
        have hK : accKey sPrep acc = accKey sPrep authority :=
          (memEq32_iff_readPubkey sPrep _ _).mp hAuthKey
        rw [key_eq_abv acc hAccLo hAccNW hAboveEq, key_eq_abv authority hAuthLo hAuthNW hAboveEq] at hK
        exact ⟨acc, hAccMem, hK, hSig⟩
      · right
        refine ⟨sPrep, hPrepOut, ?_⟩
        have hSigF : accCallerSigner s0 acc = false := Bool.eq_false_iff.mpr hSig
        have hF := accCallerSigner_false_of_cpi (s0 := s0) (sPrep := sPrep)
          (info := tcInfo s0 p acc) rfl rfl hAccLo (by omega) hAboveEq hSigF
        have hF' : (cpiCallerPrivileges inv.callerSlotPrivileges sPrep.mem
            (tcInfo s0 p acc)).1 = false := by
          change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).1 = false
          rw [hPrepPriv]
          exact hF
        have hSd := signedBySeeds_of_cpi_nonSigner hF' hS3
        rw [show inv.callerProgramId = s0.callerProgramId from hPrepCaller] at hSd
        rwa [cpiSignedBySeeds_congr_keyPtr sPrep.mem s0.callerProgramId
          (AccountView.keyPtr acc) (AccountView.keyPtr authority) _ _ hAuthKey] at hSd
    rcases hAuthMem with hEq | hEq | hEq | hEq
    · exact hCheckAuth source (b + 104) (by simp) hSrcLo (by omega) hEq
    · exact hCheckAuth mint (b + 160) (by simp) hMintLo (by omega) hEq
    · exact hCheckAuth dest (b + 216) (by simp) hDstLo (by omega) hEq
    · exact hCheckAuth authority (b + 272) (by simp) hAuthLo (by omega) hEq
  · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8; rw [← hAboveEq _ (by omega)]; exact hSrcSt
  · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8; rw [← hAboveEq _ (by omega)]; exact hDstSt

private theorem transferChecked_general_from_prelude
    {hCpi : VerifyCpiHandler}
    (hModel : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 12 → hCpi mem inv = defaultCpiHandler mem inv)
    {tokProg source mint dest authority : AccountView} {a signersPtr : Ptr}
    {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId) (hASl : sA.slot = s0.slot)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges) (hASp : sA.stackSp = a)
    (hAOrig : sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens)
    (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = source) (hA1 : sA.readU64 (a + 8) = mint)
    (hA2 : sA.readU64 (a + 16) = dest) (hA3 : sA.readU64 (a + 24) = authority)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat)
    (hSrcNW : source.toNat + 88 + (s0.readU64 (source + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat)
    (hDstNW : dest.toNat + 88 + (s0.readU64 (dest + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hExec : mirrorExecTransferChecked tokProg a amount decimals signersPtr sA = .ok () sPost) :
    let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
    (sPost.stackSp = a - 344 ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    sPost.slot = s0.slot ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    (splOwner s0 source = accKey s0 authority ∨ s0.readU32 (AccountView.dataPtr source + 72) = 1) ∧
    splOwner sPost source = splOwner s0 source ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = s0.readU32 (AccountView.dataPtr source + 109) ∧
    sPost.readU32 (AccountView.dataPtr dest + 109) = s0.readU32 (AccountView.dataPtr dest + 109) ∧
    ((s0.readU32 (AccountView.dataPtr source + 109) != 0) = (s0.readU32 (AccountView.dataPtr dest + 109) != 0)) ∧
    sPost.readU32 (AccountView.dataPtr dest + 72) = s0.readU32 (AccountView.dataPtr dest + 72) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 → sPost.readU32 (AccountView.dataPtr source + 72) = 0) ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    ((∃ a ∈ [source, mint, dest, authority],
        accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true) ∨
      ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat (a - 344) 344 x → sPrep.mem x = sA.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr authority) signersPtr signersLen = true) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 →
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintTight source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splState s0 source = 1 ∧ splState s0 dest = 1 ∧
    SplTransferLamports s0 sPost source dest amount) ∧
    (splOwner s0 source = accKey s0 authority ∨
      (s0.readU32 (AccountView.dataPtr source + 72) = 1 ∧
        readPubkey s0 (AccountView.dataPtr source + 76) = accKey s0 authority ∧
        amount.toNat ≤ (s0.readU64 (AccountView.dataPtr source + 121)).toNat)) := by
  have hSrcLen : sA.readU64 (source + ABI.accDataLenOffset) = s0.readU64 (source + ABI.accDataLenOffset) := by
    have h80 := ptr_add (b := source) ABI.accDataLenOffset 80 (by omega); exact u64_eq_abv _ (by omega) (by omega) hAbvA
  have hDstLen : sA.readU64 (dest + ABI.accDataLenOffset) = s0.readU64 (dest + ABI.accDataLenOffset) := by
    have h80 := ptr_add (b := dest) ABI.accDataLenOffset 80 (by omega); exact u64_eq_abv _ (by omega) (by omega) hAbvA
  have hBalA : ∀ acc, ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 253 < 2 ^ 64 → splBalance sA acc = splBalance s0 acc := fun acc hLo hNW => by
    have hD := dataPtr_toNat_of_lt (a := acc) (by omega); have h64 : (AccountView.dataPtr acc + 64).toNat = acc.toNat + 152 := by rw [ptr_add 64 64 (by omega), hD]
    unfold splBalance SPL_TOKEN_AMOUNT_OFF; exact u64_eq_abv (AccountView.dataPtr acc + 64) (by omega) (by omega) hAbvA
  have spEq : sA.stackSp.toNat = a.toNat := by rw [hASp]
  have hCore := mirrorExecTransferChecked_general_core hModel (s0 := sA) (hAH.trans hHand) (by omega)
      (by omega)
    hA0 hA1 hA2 hA3 hTokLo hTokNW ((key_eq_abv tokProg hTokLo hTokNW hAbvA).trans hTokId)
    hSrcLo (by rw [hSrcLen]; exact hSrcNW) hDstLo (by rw [hDstLen]; exact hDstNW) hMintLo hMintNW hAuthLo hAuthNW
    (by rw [key_eq_abv source hSrcLo (by omega) hAbvA, key_eq_abv dest hDstLo (by omega) hAbvA]; exact hDistinct)
    hSlotsDisj hExec
  obtain ⟨hCore, who⟩ := hCore
  rcases hCore with ⟨hSp, hH, hC, hSl, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw, hSS, hDS,
    hSN, hDN, hNEq, hDDel, hSDel, hSW, hDW, hAuth, hFr, hFrT, hSO0, hDO0, hSL0, hDL0, hSS0, hDS0, hLam⟩
  rw [hASp] at hSp hAuth; rw [hAC] at hAuth
  have hSrcD := dataPtr_toNat_of_lt (a := source) (by omega); have hDstD := dataPtr_toNat_of_lt (a := dest) (by omega)
  rw [hBalA source hSrcLo (by omega)] at hBL hSB; rw [hBalA dest hDstLo (by omega)] at hNO hDB
  rw [accCallerWritable_eq_of_above hAPriv hSrcLo (by omega) hAbvA] at hSW
  rw [accCallerWritable_eq_of_above hAPriv hDstLo (by omega) hAbvA] at hDW
  have hAuth' : (∃ acc ∈ [source, mint, dest, authority],
        accKey s0 acc = accKey s0 authority ∧ accCallerSigner s0 acc = true) ∨
      ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat (a - 344) 344 x → sPrep.mem x = sA.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr authority)
          signersPtr (if signersPtr == 0 then 0 else 1) = true := by
    rcases hAuth with ⟨acc, hMem, hKey, hs⟩ | hs
    · left
      have hLift : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat + 88 < 2 ^ 64 →
          accKey sA x = accKey sA authority → accCallerSigner sA x = true →
          accKey s0 x = accKey s0 authority ∧ accCallerSigner s0 x = true := by
        intro x hxLo hxNW hK hS
        rw [key_eq_abv x hxLo hxNW hAbvA, key_eq_abv authority hAuthLo hAuthNW hAbvA] at hK
        rw [accCallerSigner_eq_of_above hAPriv hxLo (by omega) hAbvA] at hS
        exact ⟨hK, hS⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with hEq | hEq | hEq | hEq
      · rw [hEq] at hKey hs
        exact ⟨source, by simp, hLift source hSrcLo (by omega) hKey hs⟩
      · rw [hEq] at hKey hs
        exact ⟨mint, by simp, hLift mint hMintLo (by omega) hKey hs⟩
      · rw [hEq] at hKey hs
        exact ⟨dest, by simp, hLift dest hDstLo (by omega) hKey hs⟩
      · rw [hEq] at hKey hs
        exact ⟨authority, by simp, hLift authority hAuthLo (by omega) hKey hs⟩
    · exact Or.inr hs
  have hS72 : (AccountView.dataPtr source + 72).toNat = source.toNat + 160 := by rw [ptr_add 72 72 (by omega), hSrcD]
  have hS109 : (AccountView.dataPtr source + 109).toNat = source.toNat + 197 := by rw [ptr_add 109 109 (by omega), hSrcD]
  have hD109 : (AccountView.dataPtr dest + 109).toNat = dest.toNat + 197 := by rw [ptr_add 109 109 (by omega), hDstD]
  have hD72 : (AccountView.dataPtr dest + 72).toNat = dest.toNat + 160 := by rw [ptr_add 72 72 (by omega), hDstD]
  have hS32 : (AccountView.dataPtr source + 32).toNat = source.toNat + 120 := by rw [ptr_add 32 32 (by omega), hSrcD]
  have hD32 : (AccountView.dataPtr dest + 32).toNat = dest.toNat + 120 := by rw [ptr_add 32 32 (by omega), hDstD]
  have hS108 : (AccountView.dataPtr source + 108).toNat = source.toNat + 196 := by rw [ptr_add 108 108 (by omega), hSrcD]
  have hD108 : (AccountView.dataPtr dest + 108).toNat = dest.toNat + 196 := by rw [ptr_add 108 108 (by omega), hDstD]
  have hSO' : splOwner sA source = splOwner s0 source := by
    unfold splOwner SPL_TOKEN_OWNER_OFF; exact pk_eq_abv _ (by omega) (by omega) hAbvA
  have hAD : sA.readU32 (AccountView.dataPtr source + 72) = s0.readU32 (AccountView.dataPtr source + 72) :=
    u32_eq_abv _ (by omega) (by omega) hAbvA
  have hSO109 : sA.readU32 (AccountView.dataPtr source + 109) = s0.readU32 (AccountView.dataPtr source + 109) :=
    u32_eq_abv _ (by omega) (by omega) hAbvA
  have hDO109 : sA.readU32 (AccountView.dataPtr dest + 109) = s0.readU32 (AccountView.dataPtr dest + 109) :=
    u32_eq_abv _ (by omega) (by omega) hAbvA
  have hDO72 : sA.readU32 (AccountView.dataPtr dest + 72) = s0.readU32 (AccountView.dataPtr dest + 72) :=
    u32_eq_abv _ (by omega) (by omega) hAbvA
  have hDOw' : splOwner sA dest = splOwner s0 dest := by
    unfold splOwner SPL_TOKEN_OWNER_OFF; exact pk_eq_abv _ (by omega) (by omega) hAbvA
  have hLift : ∀ x, TransferKeeps s0 source mint dest authority x → TransferKeeps sA source mint dest authority x :=
    fun x keeps => keeps.imp_left fun clear => (behindData_congr hAbvA hAC hAOrig (fun acc listed => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩) x).trans clear
  refine ⟨⟨hSp, hH.trans hAH, hC.trans hAC, hSl.trans hASl, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL,
    hSM.trans (key_eq_abv mint hMintLo (by omega) hAbvA), hDM.trans (key_eq_abv mint hMintLo (by omega) hAbvA),
    hAuthD.imp (fun h => hSO'.symm.trans (h.trans (key_eq_abv authority hAuthLo hAuthNW hAbvA))) (fun h => hAD.symm.trans h),
    hSOw.trans hSO', hDOw.trans hDOw', hSS, hDS, hSN.trans hSO109, hDN.trans hDO109,
    by rw [← hSO109, ← hDO109]; exact hNEq, hDDel.trans hDO72, fun h0 => hSDel (hAD.trans h0),
    hSW, hDW, hAuth', fun x hx hnf keeps => (hFr x hx hnf (hLift x keeps)).trans (hAbvA x hx),
    fun h0 x hx hnf keeps => (hFrT (hAD.trans h0) x hx hnf (hLift x keeps)).trans (hAbvA x hx),
    (owner_eq_abv source hSrcLo (by omega) hAbvA).symm.trans hSO0, (owner_eq_abv dest hDstLo (by omega) hAbvA).symm.trans hDO0,
    hSrcLen.symm.trans hSL0, hDstLen.symm.trans hDL0, ?_, ?_,
    transferLamports_of_above hSrcLo (by omega) hDstLo (by omega) hAbvA hLam⟩, ?_⟩
  · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8 at hSS0 ⊢; rw [← hAbvA _ (by omega)]; exact hSS0
  · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8 at hDS0 ⊢; rw [← hAbvA _ (by omega)]; exact hDS0
  have h76 : (AccountView.dataPtr source + 76).toNat = source.toNat + 164 := by rw [ptr_add 76 76 (by omega), hSrcD]
  have h121 : (AccountView.dataPtr source + 121).toNat = source.toNat + 209 := by
    rw [ptr_add 121 121 (by omega), hSrcD]
  have key := key_eq_abv authority hAuthLo hAuthNW hAbvA
  rcases who with owner | ⟨tag, delegate, enough⟩
  · exact Or.inl (hSO'.symm.trans (owner.trans key))
  refine Or.inr ⟨hAD.symm.trans tag, ?_, ?_⟩
  · exact (pk_eq_abv (AccountView.dataPtr source + 76) (by omega) (by omega) hAbvA).symm.trans (delegate.trans key)
  · exact Nat.le_trans enough (Nat.le_of_eq (congrArg UInt64.toNat
      (u64_eq_abv (AccountView.dataPtr source + 121) (by omega) (by omega) hAbvA)))

/-- **General Compiled `CPI.tokenTransferChecked` (User-Signed) State-Level Spec** — NO `delegate`/`isNative`
    side conditions: valid for native (`wSOL`) & non-native, delegated & non-delegated source accounts. -/
theorem tokenTransferChecked_general_ok_of_model
    {hCpi : VerifyCpiHandler}
    (hModel : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 12 → hCpi mem inv = defaultCpiHandler mem inv)
    {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat)
    (hSrcNW : source.toNat + 88 + (s0.readU64 (source + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat)
    (hDstNW : dest.toNat + 88 + (s0.readU64 (dest + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hOk : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 = .ok () sPost) :
    (sPost.stackSp = s0.stackSp - 376 ∧
    sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    (splOwner s0 source = accKey s0 authority ∨ s0.readU32 (AccountView.dataPtr source + 72) = 1) ∧
    splOwner sPost source = splOwner s0 source ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = s0.readU32 (AccountView.dataPtr source + 109) ∧
    sPost.readU32 (AccountView.dataPtr dest + 109) = s0.readU32 (AccountView.dataPtr dest + 109) ∧
    ((s0.readU32 (AccountView.dataPtr source + 109) != 0) = (s0.readU32 (AccountView.dataPtr dest + 109) != 0)) ∧
    sPost.readU32 (AccountView.dataPtr dest + 72) = s0.readU32 (AccountView.dataPtr dest + 72) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 → sPost.readU32 (AccountView.dataPtr source + 72) = 0) ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    (∃ a ∈ [source, mint, dest, authority],
      accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 →
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintTight source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splState s0 source = 1 ∧ splState s0 dest = 1 ∧
    SplTransferLamports s0 sPost source dest amount) ∧
    (splOwner s0 source = accKey s0 authority ∨
      (s0.readU32 (AccountView.dataPtr source + 72) = 1 ∧
        readPubkey s0 (AccountView.dataPtr source + 76) = accKey s0 authority ∧
        amount.toNat ≤ (s0.readU64 (AccountView.dataPtr source + 121)).toNat)) := by
  have hDef : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 =
      (do let accs4 ← stackAlloc 32; storeU64 accs4 0 source; storeU64 accs4 8 mint; storeU64 accs4 16 dest
          storeU64 accs4 24 authority; mirrorExecTransferChecked tokProg accs4 amount decimals 0) s0 := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h32 : (32 : UInt64).toNat = 32 := rfl; have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨hA4, hA4Hi, hs1⟩ := stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩; have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩; have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, hW2, hOk⟩; have hs4 := storeU64_ok_elim hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA, hW3, hExec⟩; have hsA := storeU64_ok_elim hW3
  have hsAEq : sA = writePubkey s1 a ⟨source, mint, dest, authority⟩ := by rw [hsA, hs4, hs3, hs2, u64_add_0]; rfl
  have hS4 := store4_u64_spec (a := a) (v0 := source) (v1 := mint) (v2 := dest) (v3 := authority) (s := s1) (by omega)
  have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧ sA.slot = s0.slot ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a ∧
      sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens := by
    rw [hsAEq, hs1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCore := transferChecked_general_from_prelude hModel hHand
    hAEqState.1 hAEqState.2.1 hAEqState.2.2.1 hAEqState.2.2.2.1 hAEqState.2.2.2.2.1 hAEqState.2.2.2.2.2
    (by omega) (by omega) (fun x hx => by rw [hsAEq, stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1])
    (by rw [hsAEq]; exact hS4.1) (by rw [hsAEq]; exact hS4.2.1) (by rw [hsAEq]; exact hS4.2.2.1) (by rw [hsAEq]; exact hS4.2.2.2.1)
    hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hDistinct hSlotsDisj hExec
  obtain ⟨hCore, who⟩ := hCore
  rcases hCore with ⟨hSp, hH, hC, hSl, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw, hSS, hDS,
    hSN, hDN, hNEq, hDDel, hSDel, hSW, hDW, hAuth, hFr, hFrT, hP1, hP2, hP3, hP4, hP5, hP6, hLam⟩
  have hSpEq : a - 344 = s0.stackSp - 376 := by
    apply UInt64.toNat_inj.mp; have : (344 : UInt64).toNat = 344 := rfl; have : (376 : UInt64).toNat = 376 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega
  have hSig : ∃ a ∈ [source, mint, dest, authority],
      accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true := by
    rcases hAuth with hs | ⟨_, _, hSeed⟩
    · exact hs
    · simp only [beq_self_eq_true, ↓reduceIte, cpiSignedBySeeds_eq_false_of_zero] at hSeed
      cases hSeed
  refine ⟨⟨hSp.trans hSpEq, hH, hC, hSl, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw, hSS, hDS,
    hSN, hDN, hNEq, hDDel, hSDel, hSW, hDW, hSig, hFr, hFrT, hP1, hP2, hP3, hP4, hP5, hP6, hLam⟩, who⟩

/-- `tokenTransferChecked_general_ok_of_model` for a CPI handler that satisfies `CpiPolicyAgave`. -/
theorem tokenTransferChecked_general_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
        (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat)
    (hSrcNW : source.toNat + 88 + (s0.readU64 (source + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat)
    (hDstNW : dest.toNat + 88 + (s0.readU64 (dest + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hOk : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 376 ∧
    sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    (splOwner s0 source = accKey s0 authority ∨ s0.readU32 (AccountView.dataPtr source + 72) = 1) ∧
    splOwner sPost source = splOwner s0 source ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = s0.readU32 (AccountView.dataPtr source + 109) ∧
    sPost.readU32 (AccountView.dataPtr dest + 109) = s0.readU32 (AccountView.dataPtr dest + 109) ∧
    ((s0.readU32 (AccountView.dataPtr source + 109) != 0) = (s0.readU32 (AccountView.dataPtr dest + 109) != 0)) ∧
    sPost.readU32 (AccountView.dataPtr dest + 72) = s0.readU32 (AccountView.dataPtr dest + 72) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 → sPost.readU32 (AccountView.dataPtr source + 72) = 0) ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    (∃ a ∈ [source, mint, dest, authority],
      accKey s0 a = accKey s0 authority ∧ accCallerSigner s0 a = true) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 →
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintTight source dest x → TransferKeeps s0 source mint dest authority x → sPost.mem x = s0.mem x) ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splState s0 source = 1 ∧ splState s0 dest = 1 ∧
    SplTransferLamports s0 sPost source dest amount :=
  (tokenTransferChecked_general_ok_of_model (fun mem inv token _ => hPol.1 mem inv (Or.inl token))
    hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo
    hAuthNW hDistinct hSlotsDisj hOk).1

/-- **General Compiled `CPI.tokenTransferCheckedSigned` (PDA-Signed + Off-Curve) State-Level Spec** — NO
    `delegate`/`isNative` side conditions (native & non-native, delegated & non-delegated source). -/
theorem tokenTransferCheckedSigned_general_ok_spec_of_model
    {hCpi : VerifyCpiHandler}
    (hModel : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 12 → hCpi mem inv = defaultCpiHandler mem inv)
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat)
    (hSrcNW : source.toNat + 88 + (s0.readU64 (source + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat)
    (hDstNW : dest.toNat + 88 + (s0.readU64 (dest + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuthority.toNat) (hAuthNW : pdaAuthority.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost) :
    (sPost.stackSp = s0.stackSp - 448 ∧
    sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    (splOwner s0 source = accKey s0 pdaAuthority ∨ s0.readU32 (AccountView.dataPtr source + 72) = 1) ∧
    splOwner sPost source = splOwner s0 source ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = s0.readU32 (AccountView.dataPtr source + 109) ∧
    sPost.readU32 (AccountView.dataPtr dest + 109) = s0.readU32 (AccountView.dataPtr dest + 109) ∧
    ((s0.readU32 (AccountView.dataPtr source + 109) != 0) = (s0.readU32 (AccountView.dataPtr dest + 109) != 0)) ∧
    sPost.readU32 (AccountView.dataPtr dest + 72) = s0.readU32 (AccountView.dataPtr dest + 72) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 → sPost.readU32 (AccountView.dataPtr source + 72) = 0) ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    ((∀ a ∈ [source, mint, dest, pdaAuthority],
        accKey s0 a = accKey s0 pdaAuthority → accCallerSigner s0 a = false) →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAuthority) ∧
      ConcreteIsOffCurvePda (accKey s0 pdaAuthority)) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x → TransferKeeps s0 source mint dest pdaAuthority x → sPost.mem x = s0.mem x) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 →
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintTight source dest x → TransferKeeps s0 source mint dest pdaAuthority x → sPost.mem x = s0.mem x) ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splState s0 source = 1 ∧ splState s0 dest = 1 ∧
    SplTransferLamports s0 sPost source dest amount) ∧
    (splOwner s0 source = accKey s0 pdaAuthority ∨
      (s0.readU32 (AccountView.dataPtr source + 72) = 1 ∧
        readPubkey s0 (AccountView.dataPtr source + 76) = accKey s0 pdaAuthority ∧
        amount.toNat ≤ (s0.readU64 (AccountView.dataPtr source + 121)).toNat)) := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump =
      (do let sbuf ← stackAlloc 104; storeU64 sbuf 0 source; storeU64 sbuf 8 mint; storeU64 sbuf 16 dest; storeU64 sbuf 24 pdaAuthority
          storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump
          storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4; storeU64 (sbuf + 40) 16 keySeedPtr
          storeU64 (sbuf + 40) 24 32; storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3
          mirrorExecTransferChecked tokProg sbuf amount decimals (sbuf + 88)) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h104 : (104 : UInt64).toNat = 104 := rfl; have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨hSb, hSbHi, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩; have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩; have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, hW2, hOk⟩; have hs4 := storeU64_ok_elim hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW3, hOk⟩; have hsA0 := storeU64_ok_elim hW3
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 by rw [u64_add_assoc]; rfl,
      show a + 88 = a + 32 + 56 by rw [u64_add_assoc]; rfl] at hOk
  obtain ⟨sA, hASp, hAH, hAC, _, hASl, hAPriv, hAOrig, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) hOk
  have hsA0Eq : sA0 = writePubkey s1 a ⟨source, mint, dest, pdaAuthority⟩ := by rw [hsA0, hs4, hs3, hs2, u64_add_0]; rfl
  have hS4 := store4_u64_spec (a := a) (v0 := source) (v1 := mint) (v2 := dest) (v3 := pdaAuthority) (s := s1) (by omega)
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hsA0Eq, hS4.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩), hs1]
  have hAbvA := stack_preserves_above_accLo (by omega) hAOut
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx => hPdaOut x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧ sA.slot = s0.slot ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a ∧
      sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens := by
    rw [hAH, hAC, hASl, hAPriv, hAOrig, hASp, hsA0Eq, hs1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCore := transferChecked_general_from_prelude hModel hHand
    hAEqState.1 hAEqState.2.1 hAEqState.2.2.1 hAEqState.2.2.2.1 hAEqState.2.2.2.2.1 hAEqState.2.2.2.2.2
    (by omega) (by omega) hAbvA (by rw [hEq0 a (by omega), hsA0Eq]; exact hS4.1)
    (by rw [hEq0 _ (by rw [ptr_add 8 8 (by omega)]; omega), hsA0Eq]; exact hS4.2.1)
    (by rw [hEq0 _ (by rw [ptr_add 16 16 (by omega)]; omega), hsA0Eq]; exact hS4.2.2.1)
    (by rw [hEq0 _ (by rw [ptr_add 24 24 (by omega)]; omega), hsA0Eq]; exact hS4.2.2.2.1)
    hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hDistinct hSlotsDisj hExec
  obtain ⟨hCore, who⟩ := hCore
  rcases hCore with ⟨hSp, hH, hC, hSl, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw, hSS, hDS,
    hSN, hDN, hNEq, hDDel, hSDel, hSW, hDW, hAuth, hFr, hFrT, hP1, hP2, hP3, hP4, hP5, hP6, hLam⟩
  have hSpEq : a - 344 = s0.stackSp - 448 := by
    apply UInt64.toNat_inj.mp; have : (344 : UInt64).toNat = 344 := rfl; have : (448 : UInt64).toNat = 448 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega
  refine ⟨⟨hSp.trans hSpEq, hH, hC, hSl, hBL, hNO, hSB, hDB, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw, hSS, hDS,
    hSN, hDN, hNEq, hDDel, hSDel, hSW, hDW, ?_, hFr, hFrT, hP1, hP2, hP3, hP4, hP5, hP6, hLam⟩, who⟩
  intro hNotSig
  rcases hAuth with ⟨acc, hMem, hKey, hs⟩ | ⟨sPrep, hPrepOut, hSeeds⟩
  · have hF := hNotSig acc hMem hKey
    rw [hF] at hs
    cases hs
  · have hBufHi : (a - 344).toNat + 344 = a.toNat := by have : (344 : UInt64).toNat = 344 := rfl; rw [u64_sub_toNat_noWrap (by omega)]; omega
    have h88 : (a + 32 + 56).toNat = a.toNat + 88 := by rw [ptr_add 56 56 (by omega), ha32]
    have h56Ne : a + 32 + 56 ≠ 0 := fun h => by have := congrArg UInt64.toNat h; change (a + 32 + 56).toNat = 0 at this; omega
    simp only [beq_false_of_ne h56Ne, Bool.false_eq_true, ↓reduceIte] at hSeeds
    have hGeA : ∀ x, a.toNat ≤ x.toNat → sPrep.mem x = sA.mem x := fun x hx => hPrepOut x (fun hin => by unfold inSpanNat at hin; omega)
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    exact pda3_derive_from_buf (s := sPrep) (s0 := s0) (by omega) (by omega) hSeedLo hSeedNW
      (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
      (fun x hx => (hGeA x (by omega)).trans (hAbvA x hx))
      (pda3Buf_transfer (by omega) (fun x hx => hGeA x (by unfold inSpanNat at hx; omega)) hPdaBuf) hSeeds

/-- `tokenTransferCheckedSigned_general_ok_spec_of_model` for a CPI handler that satisfies `CpiPolicyAgave`. -/
theorem tokenTransferCheckedSigned_general_ok_spec
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
        (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat)
    (hSrcNW : source.toNat + 88 + (s0.readU64 (source + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat)
    (hDstNW : dest.toNat + 88 + (s0.readU64 (dest + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuthority.toNat) (hAuthNW : pdaAuthority.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr
        bump s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 448 ∧
    sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    (splOwner s0 source = accKey s0 pdaAuthority ∨ s0.readU32 (AccountView.dataPtr source + 72) = 1) ∧
    splOwner sPost source = splOwner s0 source ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = s0.readU32 (AccountView.dataPtr source + 109) ∧
    sPost.readU32 (AccountView.dataPtr dest + 109) = s0.readU32 (AccountView.dataPtr dest + 109) ∧
    ((s0.readU32 (AccountView.dataPtr source + 109) != 0) = (s0.readU32 (AccountView.dataPtr dest + 109) != 0)) ∧
    sPost.readU32 (AccountView.dataPtr dest + 72) = s0.readU32 (AccountView.dataPtr dest + 72) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 → sPost.readU32 (AccountView.dataPtr source + 72) = 0) ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    ((∀ a ∈ [source, mint, dest, pdaAuthority],
        accKey s0 a = accKey s0 pdaAuthority → accCallerSigner s0 a = false) →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes
          (accKey s0 pdaAuthority) ∧
      ConcreteIsOffCurvePda (accKey s0 pdaAuthority)) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x → TransferKeeps s0 source mint dest pdaAuthority x → sPost.mem x = s0.mem x) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 →
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintTight source dest x → TransferKeeps s0 source mint dest pdaAuthority x → sPost.mem x = s0.mem x) ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splState s0 source = 1 ∧ splState s0 dest = 1 ∧
    SplTransferLamports s0 sPost source dest amount :=
  (tokenTransferCheckedSigned_general_ok_spec_of_model (fun mem inv token _ => hPol.1 mem inv (Or.inl token))
    hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo
    hAuthNW hSeedLo hSeedNW hDistinct hSlotsDisj hOk).1

/-- **General Compiled `CPI.tokenTransferCheckedSigned` (PDA-Signed) State-Level Spec** (no `delegate`/`isNative`
    side conditions): as `tokenTransferCheckedSigned_general_ok_spec` without the off-curve conjunct. -/
theorem tokenTransferCheckedSigned_general_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat)
    (hSrcNW : source.toNat + 88 + (s0.readU64 (source + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat)
    (hDstNW : dest.toNat + 88 + (s0.readU64 (dest + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuthority.toNat) (hAuthNW : pdaAuthority.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 448 ∧
    sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
    amount.toNat ≤ (splBalance s0 source).toNat ∧ (splBalance s0 dest).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance sPost source = splBalance s0 source - amount ∧ splBalance sPost dest = splBalance s0 dest + amount ∧
    accOwner sPost source = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    sPost.readU64 (source + ABI.accDataLenOffset) = 165 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splMint sPost source = accKey s0 mint ∧ splMint sPost dest = accKey s0 mint ∧
    (splOwner s0 source = accKey s0 pdaAuthority ∨ s0.readU32 (AccountView.dataPtr source + 72) = 1) ∧
    splOwner sPost source = splOwner s0 source ∧ splOwner sPost dest = splOwner s0 dest ∧
    splState sPost source = 1 ∧ splState sPost dest = 1 ∧
    sPost.readU32 (AccountView.dataPtr source + 109) = s0.readU32 (AccountView.dataPtr source + 109) ∧
    sPost.readU32 (AccountView.dataPtr dest + 109) = s0.readU32 (AccountView.dataPtr dest + 109) ∧
    ((s0.readU32 (AccountView.dataPtr source + 109) != 0) = (s0.readU32 (AccountView.dataPtr dest + 109) != 0)) ∧
    sPost.readU32 (AccountView.dataPtr dest + 72) = s0.readU32 (AccountView.dataPtr dest + 72) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 → sPost.readU32 (AccountView.dataPtr source + 72) = 0) ∧
    accCallerWritable s0 source = true ∧ accCallerWritable s0 dest = true ∧
    ((∀ a ∈ [source, mint, dest, pdaAuthority],
        accKey s0 a = accKey s0 pdaAuthority → accCallerSigner s0 a = false) →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId = pubkeyToBytes (accKey s0 pdaAuthority)) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen source dest x → TransferKeeps s0 source mint dest pdaAuthority x → sPost.mem x = s0.mem x) ∧
    (s0.readU32 (AccountView.dataPtr source + 72) = 0 →
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintTight source dest x → TransferKeeps s0 source mint dest pdaAuthority x → sPost.mem x = s0.mem x) ∧
    accOwner s0 source = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (source + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    splState s0 source = 1 ∧ splState s0 dest = 1 := by
  rcases tokenTransferCheckedSigned_general_ok_spec hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW
    hMintLo hMintNW hAuthLo hAuthNW hSeedLo hSeedNW hDistinct hSlotsDisj hOk with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
      h26, hPda, hF1, hF2, hP1, hP2, hP3, hP4, hP5, hP6, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
    h26, fun hNS => (hPda hNS).1, hF1, hF2, hP1, hP2, hP3, hP4, hP5, hP6⟩

/-! ### 6. General (Native + Non-Native, Delegated + Non-Delegated) `commitTx` Lifts for `TransferChecked` -/

/-- Valid 5-slot SPL `TransferChecked` context WITHOUT any `isInitSplTokenV1` / `delegate` / `isNative`
    side conditions on the source or destination (all of that is derived from the successful CPI). -/
structure SplTransferSlotsGen (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sMid : SvmState) where
  iTok : Nat
  iSrc : Nat
  iMint : Nat
  iDst : Nat
  iAuth : Nat
  hiTok : iTok < metas.length
  hiSrc : iSrc < metas.length
  hiMint : iMint < metas.length
  hiDst : iDst < metas.length
  hiAuth : iAuth < metas.length
  hNeSD : iSrc ≠ iDst
  hNdTok : ((txAccSpecs c metas signers)[iTok]'(by rw [txAccSpecs_length]; exact hiTok)).isDup = false
  hNdSrc : ((txAccSpecs c metas signers)[iSrc]'(by rw [txAccSpecs_length]; exact hiSrc)).isDup = false
  hNdMint : ((txAccSpecs c metas signers)[iMint]'(by rw [txAccSpecs_length]; exact hiMint)).isDup = false
  hNdDst : ((txAccSpecs c metas signers)[iDst]'(by rw [txAccSpecs_length]; exact hiDst)).isDup = false
  hNdAuth : ((txAccSpecs c metas signers)[iAuth]'(by rw [txAccSpecs_length]; exact hiAuth)).isDup = false
  hTokKey : (metas[iTok]'hiTok).key = splTokenProgId
  srcAcct : ChainAcct
  dstAcct : ChainAcct
  hSrcGet : c.accts (metas[iSrc]'hiSrc).key = some srcAcct
  hDstGet : c.accts (metas[iDst]'hiDst).key = some dstAcct
  hAgreeTok : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iTok) 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x
  hAgreeSrc : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) 253 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x
  hAgreeMint : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iMint) 170 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x
  hAgreeDst : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) 253 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x
  hAgreeAuth : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iAuth) 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x
  hPriv : sMid.callerSlotPrivileges = (serializeTx c metas signers ix progId).callerSlotPrivileges
  hOrig : sMid.callerSlotOrigDataLens = (serializeTx c metas signers ix progId).callerSlotOrigDataLens

/-- Every `SplTransferSlots` is an `SplTransferSlotsGen` (forgetting the init/delegate/native side conditions). -/
def SplTransferSlots.toGen {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sMid : SvmState} (S : SplTransferSlots c metas signers ix progId sMid) :
    SplTransferSlotsGen c metas signers ix progId sMid :=
  { iTok := S.iTok, iSrc := S.iSrc, iMint := S.iMint, iDst := S.iDst, iAuth := S.iAuth,
    hiTok := S.hiTok, hiSrc := S.hiSrc, hiMint := S.hiMint, hiDst := S.hiDst, hiAuth := S.hiAuth,
    hNeSD := S.hNeSD, hNdTok := S.hNdTok, hNdSrc := S.hNdSrc, hNdMint := S.hNdMint, hNdDst := S.hNdDst,
    hNdAuth := S.hNdAuth, hTokKey := S.hTokKey, srcAcct := S.srcAcct, dstAcct := S.dstAcct,
    hSrcGet := S.hSrcGet, hDstGet := S.hDstGet, hAgreeTok := S.hAgreeTok, hAgreeSrc := S.hAgreeSrc,
    hAgreeMint := S.hAgreeMint, hAgreeDst := S.hAgreeDst, hAgreeAuth := S.hAgreeAuth, hPriv := S.hPriv,
    hOrig := S.hOrig }

private theorem transfer5_slot_preconds_gen {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sMid : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (S : SplTransferSlotsGen c metas signers ix progId sMid) :
    let tokP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok; let srcP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc
    let mintP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint; let dstP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst
    let authP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth
    ACC_MEM_LO.toNat ≤ tokP.toNat ∧ tokP.toNat + 88 < 2 ^ 64 ∧ accKey sMid tokP = splTokenProgId ∧
    ACC_MEM_LO.toNat ≤ srcP.toNat ∧
    srcP.toNat + 88 + (sMid.readU64 (srcP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ dstP.toNat ∧
    dstP.toNat + 88 + (sMid.readU64 (dstP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ mintP.toNat ∧ mintP.toNat + 170 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ authP.toNat ∧ authP.toNat + 88 < 2 ^ 64 ∧
    accKey sMid srcP ≠ accKey sMid dstP ∧ spansDisjoint srcP 253 dstP 253 := by
  have hIT := serializeTx_slot_info c metas signers ix progId hB S.hiTok S.hNdTok
  have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
  have hIM := serializeTx_slot_info c metas signers ix progId hB S.hiMint S.hNdMint
  have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
  have hIA := serializeTx_slot_info c metas signers ix progId hB S.hiAuth S.hNdAuth
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
  have hLenOf : ∀ (i : Nat) (hi : i < metas.length)
      (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 253 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
      (sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty (metas[i]'hi).key).data.size := by
    intro i hi hnd hAg
    have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
    have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) ABI.accDataLenOffset 80 (by have := hI.2.1; omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [readU64_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by have := hI.2.1; omega)
      (fun x hx => hAg x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩), hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by have := hI.2.1; omega)]
  have hLS := hLenOf S.iSrc S.hiSrc S.hNdSrc S.hAgreeSrc
  have hLD := hLenOf S.iDst S.hiDst S.hNdDst S.hAgreeDst
  have h253 : (253 : UInt64).toNat = 253 := rfl
  refine ⟨hIT.1, by have := hIT.2.1; omega, (slot_key_eq_of_agree hB S.hiTok S.hNdTok (by decide) S.hAgreeTok).trans S.hTokKey,
    hIS.1, by have := hIS.2.1; omega, hID.1, by have := hID.2.1; omega, hIM.1, by have := hIM.2.1; omega,
    hIA.1, by have := hIA.2.1; omega,
    by rw [slot_key_eq_of_agree hB S.hiSrc S.hNdSrc (by decide) S.hAgreeSrc, slot_key_eq_of_agree hB S.hiDst S.hNdDst (by decide) S.hAgreeDst]
       exact txAccSpecs_nonDup_key_ne c metas signers S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst,
    by unfold spansDisjoint; omega⟩

/-- Per-slot general `commitTx` readback of a writable SPL Token v1 slot whose memory-level post-state facts
    (owner/size/state at the pre-state, mint/owner bytes `[0..64)` and `isNative` words unchanged, state byte
    `= 1` afterwards) are known: derives `isInitSplTokenV1` for BOTH the old and the committed account. -/
private theorem commitTx_spl_slot_gen
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sMid sPost : SvmState) (k : Pubkey) (oldAcct : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct)
    (j : Nat) (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hLamNz :
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) ≠ 0)
    (hAgree : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hOwn : accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = splTokenProgId)
    (hLen : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165)
    (hSt0 : splState sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = 1)
    (hMetaEq : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → sPost.mem x = sMid.mem x)
    (hLow : ∀ i : Nat, i < 64 →
      sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) =
        sMid.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hNat : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) =
      sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109))
    (hSt : splState sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = 1) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      oldAcct.isInitSplTokenV1 ∧ a'.isInitSplTokenV1 ∧ a'.splMint = oldAcct.splMint ∧ a'.splOwner = oldAcct.splOwner ∧
      a'.splIsNative = oldAcct.splIsNative ∧
      a'.splDelegateOpt = sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 72) ∧
      oldAcct.splDelegateOpt = sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 72) ∧
      a'.splAmount = splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ∧
      oldAcct.splAmount = splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = oldAcct := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hP := hI.2.1; rw [hOr] at hP
  have hPLo := hI.1
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h4 : (4 : UInt64).toNat = 4 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have hO := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have hPLen := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by omega)
  -- old account is a 165-byte initialized SPL token account
  have hSzNat : oldAcct.data.size = 165 := by
    have h := hI.2.2.2.2.2.2.1
    rw [← readU64_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
      (fun x hx => hAgree x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩), hLen, hOr] at h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  have hOwnOld : oldAcct.owner = splTokenProgId := by
    have h := hI.2.2.2.2.1
    rw [← readPubkey_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
      (fun x hx => hAgree x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩), hOr] at h
    exact h.symm.trans hOwn
  have hDA : ∀ i : Nat, i < 165 → (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + i := fun i hi =>
    u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by omega)
  have hStOld : oldAcct.splState = 1 := by
    have hR := hI.2.2.2.2.2.2.2.2.2 108 (by rw [hOr, hSzNat]; decide)
    rw [hOr] at hR
    have hSt0' : sMid.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat 108) = 1 := by
      unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8 at hSt0; exact hSt0
    have e108 := hDA 108 (by omega)
    have hAg108 := hAgree (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat 108)
      ⟨by omega, by omega⟩
    unfold ChainAcct.splState; rw [← hR]
    exact hAg108.symm.trans hSt0'
  have hInitOld : oldAcct.isInitSplTokenV1 := ⟨hOwnOld, hSzNat, hStOld⟩
  obtain ⟨a', hCommit, hOwn', hSz', _, hByte', _, hU32', hU64', _⟩ :=
    commitTx_writable_slot_read c metas signers ix progId sPost k oldAcct hB hOld j hj hkj hnd hWrt hLamNz
      (fun x hx => by
        rw [hMetaEq x (Or.inl hx)]
        exact hAgree x ⟨by unfold inSpanNat at hx; have : (40 : UInt64).toNat = 40 := rfl; have := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by omega); omega,
          by have := hx.1; have := hx.2; have := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by omega); omega⟩)
      (fun x hx => by
        rw [hMetaEq x (Or.inr hx)]
        exact hAgree x ⟨by have := hx.1; have := hx.2; have := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 80 80 (by omega); omega,
          by have := hx.1; have := hx.2; have := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 80 80 (by omega); omega⟩)
  rw [hSzNat] at hByte' hU32' hU64'
  have hByteUnch : ∀ i : Nat, i < 64 → byteArrayRead a'.data i = byteArrayRead oldAcct.data i := fun i hi => by
    rw [hByte' i (by omega), hLow i hi]
    have hb := hI.2.2.2.2.2.2.2.2.2 i (by rw [hOr, hSzNat]; omega); rw [hOr] at hb
    rw [← hb]; exact hAgree _ ⟨by have := hDA i (by omega); omega, by have := hDA i (by omega); omega⟩
  have hU32Old : ∀ off : Nat, off + 4 ≤ 165 → sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) =
      byteArrayReadU32 oldAcct.data off := fun off hoff => by
    have hR := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd off (by rw [hOr, hSzNat]; exact hoff)
    rw [hOr] at hR; rw [← hR]
    have e1 := hDA off (by omega); have e2 := hDA (off + 3) (by omega)
    exact readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
      (fun x hx => hAgree x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩)
  have hStNew : a'.splState = 1 := by
    unfold ChainAcct.splState; rw [hByte' 108 (by omega)]
    rw [← hSt]; unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8; rfl
  refine ⟨a', hCommit, hInitOld, ⟨hOwn'.trans hOwnOld, hSz'.trans hSzNat, hStNew⟩,
    byteArrayReadPubkey_eq_of_bytes fun i hi => by simpa using hByteUnch i (by omega),
    byteArrayReadPubkey_eq_of_bytes fun i hi => hByteUnch (32 + i) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · unfold ChainAcct.splIsNative
    rw [hU32' 109 (by omega), show UInt64.ofNat 109 = 109 from rfl, hNat]
    exact hU32Old 109 (by omega)
  · unfold ChainAcct.splDelegateOpt; rw [hU32' 72 (by omega)]; rfl
  · unfold ChainAcct.splDelegateOpt; rw [← hU32Old 72 (by omega)]; rfl
  · unfold splBalance SPL_TOKEN_AMOUNT_OFF ChainAcct.splAmount; rw [hU64' 64 (by omega)]; rfl
  · unfold splBalance SPL_TOKEN_AMOUNT_OFF ChainAcct.splAmount
    have hR := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd 64 (by rw [hOr, hSzNat]; decide)
    rw [hOr] at hR; rw [← hR]
    have e1 := hDA 64 (by omega); have e2 := hDA (64 + 7) (by omega)
    exact (readU64_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
      (fun x hx => hAgree x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩)).symm

private theorem commitTx_splTransfer_lift_gen {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sMid sPost : SvmState} {amount : UInt64}
    (hB : AgaveTxBounds c metas signers ix) (S : SplTransferSlotsGen c metas signers ix progId sMid)
    (hSrcLam :
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc + ABI.accLamportsOffset) ≠ 0)
    (hDstLam :
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst + ABI.accLamportsOffset) ≠ 0)
    (hSrcOwn : accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) = splTokenProgId) (hDstOwn : accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) = splTokenProgId)
    (hSrcLen : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc + ABI.accDataLenOffset) = 165)
    (hDstLen : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst + ABI.accDataLenOffset) = 165)
    (hSrcSt0 : splState sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) = 1) (hDstSt0 : splState sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) = 1)
    (hSrcSt : splState sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) = 1) (hDstSt : splState sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) = 1)
    (hSN : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109) = sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109))
    (hDN : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + 109) = sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + 109))
    (hDDel : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + 72) = sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + 72))
    (hSDel : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72) = 0 → sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72) = 0)
    (hSrcWrt : accCallerWritable sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) = true)
    (hDstWrt : accCallerWritable sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) = true)
    (hBalLe : amount.toNat ≤ (splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)).toNat)
    (hNoOv : (splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst)).toNat + amount.toNat < 2 ^ 64)
    (hSrcBal : splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) = splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) - amount)
    (hDstBal : splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) = splBalance sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + amount)
    (hFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → TransferKeeps sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth) x →
      ¬ SplTransferFootprintGen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) x → sPost.mem x = sMid.mem x) :
    (∃ src', (commitTx c metas signers sPost).accts (metas[S.iSrc]'S.hiSrc).key = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.data.size = 165 ∧
      src'.splMint = S.srcAcct.splMint ∧ src'.splOwner = S.srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splIsNative = S.srcAcct.splIsNative ∧
      (S.srcAcct.splDelegateOpt = 0 → src'.splDelegateOpt = 0) ∧
      amount.toNat ≤ S.srcAcct.splAmount.toNat ∧ src'.splAmount = S.srcAcct.splAmount - amount) ∧
    (∃ dst', (commitTx c metas signers sPost).accts (metas[S.iDst]'S.hiDst).key = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.data.size = 165 ∧
      dst'.splMint = S.dstAcct.splMint ∧ dst'.splOwner = S.dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = S.dstAcct.splDelegateOpt ∧ dst'.splIsNative = S.dstAcct.splIsNative ∧
      S.dstAcct.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ dst'.splAmount = S.dstAcct.splAmount + amount) ∧
    (∀ (k : Pubkey) (a : ChainAcct), k ≠ (metas[S.iSrc]'S.hiSrc).key → k ≠ (metas[S.iDst]'S.hiDst).key → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + a.data.size) x →
          sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
      (commitTx c metas signers sPost).accts k = some a) := by
  have hPassed : ∀ acc ∈ [accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc,
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint, accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst,
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth], ∃ (i : Nat) (hi : i < metas.length),
      ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false ∧
      acc = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i ∧
      ∀ x, inSpanNat acc 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x := by
    intro acc listed
    have narrow : ∀ (p : Ptr) (n : Nat), 88 ≤ n →
        (∀ x, inSpanNat p n x → sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
        ∀ x, inSpanNat p 88 x → sMid.mem x = (serializeTx c metas signers ix progId).mem x :=
      fun p n le agree x inside => agree x ⟨inside.1, by have := inside.2; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact ⟨S.iSrc, S.hiSrc, S.hNdSrc, rfl, narrow _ 253 (by omega) S.hAgreeSrc⟩
    · exact ⟨S.iMint, S.hiMint, S.hNdMint, rfl, narrow _ 170 (by omega) S.hAgreeMint⟩
    · exact ⟨S.iDst, S.hiDst, S.hNdDst, rfl, narrow _ 253 (by omega) S.hAgreeDst⟩
    · exact ⟨S.iAuth, S.hiAuth, S.hNdAuth, rfl, narrow _ 88 (by omega) S.hAgreeAuth⟩
  have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
  have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
  have hOrS : c.acctOrEmpty (metas[S.iSrc]'S.hiSrc).key = S.srcAcct := by unfold Chain.acctOrEmpty; rw [S.hSrcGet]
  have hOrD : c.acctOrEmpty (metas[S.iDst]'S.hiDst).key = S.dstAcct := by unfold Chain.acctOrEmpty; rw [S.hDstGet]
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
  rw [hOrS, hOrD] at hDS
  have hPS := hIS.2.1; rw [hOrS] at hPS; have hPD := hID.2.1; rw [hOrD] at hPD
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (by omega)
  have hDD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (by omega)
  have hS64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 152 := by rw [ptr_add 64 64 (by omega), hSD]
  have hD64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst).toNat + 152 := by rw [ptr_add 64 64 (by omega), hDD]
  have hSL : ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 72 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) ABI.accLamportsOffset 72 (by omega)
  have hDL : ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst).toNat + 72 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) ABI.accLamportsOffset 72 (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
  have hWrtS : metaIsWritable metas (metas[S.iSrc]'S.hiSrc).key = true :=
    (accCallerWritable_iff_metaIsWritable c metas signers ix progId hB S.hPriv S.hiSrc S.hNdSrc).mp hSrcWrt
  have hWrtD : metaIsWritable metas (metas[S.iDst]'S.hiDst).key = true :=
    (accCallerWritable_iff_metaIsWritable c metas signers ix progId hB S.hPriv S.hiDst S.hNdDst).mp hDstWrt
  have hSLo := hIS.1; have hDLo := hID.1
  have hHdrS : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) x → sPost.mem x = sMid.mem x := fun x hx => by
    have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) 40 40 (by omega); have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) 80 80 (by omega)
    refine hFrame x (by rcases hx with h | h <;> (unfold inSpanNat at h; omega)) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) fun hf => ?_
    rcases hx with h | h <;> unfold inSpanNat at h <;> rcases hf with f | f | f | f <;> (unfold inSpan at f; omega)
  have hHdrD : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) x → sPost.mem x = sMid.mem x := fun x hx => by
    have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) 40 40 (by omega); have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) 80 80 (by omega)
    refine hFrame x (by rcases hx with h | h <;> (unfold inSpanNat at h; omega)) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) fun hf => ?_
    rcases hx with h | h <;> unfold inSpanNat at h <;> rcases hf with f | f | f | f <;> (unfold inSpan at f; omega)
  have hLowS : ∀ i : Nat, i < 64 → sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + UInt64.ofNat i) =
      sMid.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + UInt64.ofNat i) := fun i hi => by
    have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)) (k := i) (by omega)
    exact hFrame _ (by omega) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) fun hf => by rcases hf with f | f | f | f <;> (unfold inSpan at f; omega)
  have hLowD : ∀ i : Nat, i < 64 → sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + UInt64.ofNat i) =
      sMid.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + UInt64.ofNat i) := fun i hi => by
    have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst)) (k := i) (by omega)
    exact hFrame _ (by omega) (by first
      | (refine Or.inr (Or.inl ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)
      | (refine Or.inr (Or.inr ?_); unfold TokenAccountBytes; (try unfold inSpan at *); (try unfold inSpanNat at *); (try unfold inSlotOwnerDataLen at *); (try unfold inSpanNat at *); omega)) fun hf => by rcases hf with f | f | f | f <;> (unfold inSpan at f; omega)
  obtain ⟨src', hCS, _, hInitS, hMS, hOS, hNS, hDelS', hDelSOld, hAmtS, hAmtSOld⟩ :=
    commitTx_spl_slot_gen c metas signers ix progId sMid sPost _ S.srcAcct hB S.hSrcGet S.iSrc S.hiSrc rfl S.hNdSrc hWrtS
      hSrcLam S.hAgreeSrc hSrcOwn hSrcLen hSrcSt0 hHdrS hLowS hSN hSrcSt
  obtain ⟨dst', hCD, _, hInitD, hMD, hOD, hND, hDelD', hDelDOld, hAmtD, hAmtDOld⟩ :=
    commitTx_spl_slot_gen c metas signers ix progId sMid sPost _ S.dstAcct hB S.hDstGet S.iDst S.hiDst rfl S.hNdDst hWrtD
      hDstLam S.hAgreeDst hDstOwn hDstLen hDstSt0 hHdrD hLowD hDN hDstSt
  refine ⟨⟨src', hCS, hInitS, hInitS.1, hInitS.2.1, hMS, hOS, hInitS.2.2, hNS, ?_, ?_, ?_⟩,
    ⟨dst', hCD, hInitD, hInitD.1, hInitD.2.1, hMD, hOD, hInitD.2.2, ?_, hND, ?_, ?_⟩, ?_⟩
  · intro h0; rw [hDelS']; exact hSDel (by rw [← hDelSOld]; exact h0)
  · rw [hAmtSOld]; exact hBalLe
  · rw [hAmtS, hSrcBal, hAmtSOld]
  · rw [hDelD', hDDel, ← hDelDOld]
  · rw [hAmtDOld]; exact hNoOv
  · rw [hAmtD, hDstBal, hAmtDOld]
  · intro k a hkS hkD hGet hLive hAgreeK
    refine commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k a
      hB hGet hLive fun j hj hkj hndj x hx => ?_
    have hjS : j ≠ S.iSrc := fun h => hkS (by subst h; exact hkj.symm); have hjD : j ≠ S.iDst := fun h => hkD (by subst h; exact hkj.symm)
    have hIJ := serializeTx_slot_info c metas signers ix progId hB hj hndj
    have hOrJ : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hGet]
    have hDJ1 := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj S.hiSrc hjS hndj S.hNdSrc
    have hDJ2 := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj S.hiDst hjD hndj S.hNdDst
    rw [hOrJ, hOrS] at hDJ1; rw [hOrJ, hOrD] at hDJ2
    have hPJ40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hIJ.2.1; rw [hOrJ] at this; omega)
    unfold inSpanNat at hx
    rw [hFrame x (by have := hIJ.1; omega) (Or.inl (behindData_false_of_slot hB S.hOrig hPassed hj hndj (by have := hx.1; have := hx.2; have := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hIJ.2.1; omega); omega)
      (by rw [hOrJ]; have := hx.1; have := hx.2; have := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hIJ.2.1; omega); omega))) (fun hf => by rcases hf with f | f | f | f <;> (unfold inSpan at f; omega)),
      hAgreeK j hj hkj hndj x hx]

/-- **General Chain-Level `commitTx` Spec for User-Signed `CPI.tokenTransferChecked`** — NO `hSrcDel0`,
    `hSrcNonNat`, `hSrcInit`, `hDstInit`: native & non-native, delegated & non-delegated source/destination. -/
theorem commitTx_tokenTransferChecked_general_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid sPost : SvmState} (S : SplTransferSlotsGen c metas signers ix progId sMid)
    (hHand : sMid.cpiHandler = hCpi) (hSpLo : 376 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {decimals : UInt8}
    (hOk : CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount decimals sMid = .ok () sPost)
    (hSrcLam :
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc + ABI.accLamportsOffset) ≠ 0)
    (hDstLam :
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst + ABI.accLamportsOffset) ≠ 0) :
    (metas[S.iAuth]'S.hiAuth).key ∈ signers ∧
    (∃ src', (commitTx c metas signers sPost).accts (metas[S.iSrc]'S.hiSrc).key = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.data.size = 165 ∧
      src'.splMint = S.srcAcct.splMint ∧ src'.splOwner = S.srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splIsNative = S.srcAcct.splIsNative ∧
      (S.srcAcct.splDelegateOpt = 0 → src'.splDelegateOpt = 0) ∧
      amount.toNat ≤ S.srcAcct.splAmount.toNat ∧ src'.splAmount = S.srcAcct.splAmount - amount) ∧
    (∃ dst', (commitTx c metas signers sPost).accts (metas[S.iDst]'S.hiDst).key = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.data.size = 165 ∧
      dst'.splMint = S.dstAcct.splMint ∧ dst'.splOwner = S.dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = S.dstAcct.splDelegateOpt ∧ dst'.splIsNative = S.dstAcct.splIsNative ∧
      S.dstAcct.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ dst'.splAmount = S.dstAcct.splAmount + amount) ∧
    (∀ (k : Pubkey) (a : ChainAcct), k ≠ (metas[S.iSrc]'S.hiSrc).key → k ≠ (metas[S.iDst]'S.hiDst).key → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + a.data.size) x →
          sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
      (commitTx c metas signers sPost).accts k = some a) := by
  rcases transfer5_slot_preconds_gen hB S with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases tokenTransferChecked_general_ok hPol hHand hSpLo hSpHi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hOk with
    ⟨_, _, _, _, hBalLe, hNoOv, hSB, hDB, _, _, _, _, _, _, _, _, _, hSS, hDS, hSN, hDN, _, hDDel, hSDel, hSW, hDW, hSig, hFr, _,
      hSO0, hDO0, hSL0, hDL0, hSS0, hDS0, _⟩
  have hSigIn : (metas[S.iAuth]'S.hiAuth).key ∈ signers := by
    rcases hSig with ⟨a, hMem, hKeyEq, hSigA⟩
    have hAuthK := slot_key_eq_of_agree hB S.hiAuth S.hNdAuth (by decide) S.hAgreeAuth
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · have hK := slot_key_eq_of_agree hB S.hiSrc S.hNdSrc (by decide) S.hAgreeSrc
      rw [hK, hAuthK] at hKeyEq
      rw [← hKeyEq]
      exact (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiSrc S.hNdSrc).mp hSigA
    · have hK := slot_key_eq_of_agree hB S.hiMint S.hNdMint (by decide) S.hAgreeMint
      rw [hK, hAuthK] at hKeyEq
      rw [← hKeyEq]
      exact (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiMint S.hNdMint).mp hSigA
    · have hK := slot_key_eq_of_agree hB S.hiDst S.hNdDst (by decide) S.hAgreeDst
      rw [hK, hAuthK] at hKeyEq
      rw [← hKeyEq]
      exact (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiDst S.hNdDst).mp hSigA
    · exact (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiAuth S.hNdAuth).mp hSigA
  exact ⟨hSigIn, commitTx_splTransfer_lift_gen hB S hSrcLam hDstLam
    hSO0 hDO0 hSL0 hDL0 hSS0 hDS0 hSS hDS hSN hDN hDDel hSDel hSW hDW
    hBalLe hNoOv hSB hDB (fun x hx keeps hn => hFr x hx hn keeps)⟩

/-- **General Chain-Level `commitTx` Spec for PDA-Signed `CPI.tokenTransferCheckedSigned`** — NO `hSrcDel0`,
    `hSrcNonNat`, `hSrcInit`, `hDstInit`: native & non-native, delegated & non-delegated source/destination. -/
theorem commitTx_tokenTransferCheckedSigned_general_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid sPost : SvmState} (S : SplTransferSlotsGen c metas signers ix progId sMid)
    (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes progId)
    (hSpLo : 449 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {decimals : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount decimals tagU32 keySeedPtr bump sMid = .ok () sPost)
    (hSrcLam :
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc + ABI.accLamportsOffset) ≠ 0)
    (hDstLam :
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst + ABI.accLamportsOffset) ≠ 0) :
    ((metas[S.iAuth]'S.hiAuth).key ∉ signers →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey sMid keySeedPtr) bump) (pubkeyToBytes progId) = pubkeyToBytes (metas[S.iAuth]'S.hiAuth).key) ∧
    (∃ src', (commitTx c metas signers sPost).accts (metas[S.iSrc]'S.hiSrc).key = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.data.size = 165 ∧
      src'.splMint = S.srcAcct.splMint ∧ src'.splOwner = S.srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splIsNative = S.srcAcct.splIsNative ∧
      (S.srcAcct.splDelegateOpt = 0 → src'.splDelegateOpt = 0) ∧
      amount.toNat ≤ S.srcAcct.splAmount.toNat ∧ src'.splAmount = S.srcAcct.splAmount - amount) ∧
    (∃ dst', (commitTx c metas signers sPost).accts (metas[S.iDst]'S.hiDst).key = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.data.size = 165 ∧
      dst'.splMint = S.dstAcct.splMint ∧ dst'.splOwner = S.dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = S.dstAcct.splDelegateOpt ∧ dst'.splIsNative = S.dstAcct.splIsNative ∧
      S.dstAcct.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ dst'.splAmount = S.dstAcct.splAmount + amount) ∧
    (∀ (k : Pubkey) (a : ChainAcct), k ≠ (metas[S.iSrc]'S.hiSrc).key → k ≠ (metas[S.iDst]'S.hiDst).key → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + a.data.size) x →
          sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
      (commitTx c metas signers sPost).accts k = some a) := by
  rcases transfer5_slot_preconds_gen hB S with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases tokenTransferCheckedSigned_general_ok hPol hHand hSpLo hSpHi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hSeedLo hSeedNW h12 h13 hOk with
    ⟨_, _, _, _, hBalLe, hNoOv, hSB, hDB, _, _, _, _, _, _, _, _, _, hSS, hDS, hSN, hDN, _, hDDel, hSDel, hSW, hDW, hPda, hFr, _,
      hSO0, hDO0, hSL0, hDL0, hSS0, hDS0⟩
  refine ⟨fun hNotMem => ?_, commitTx_splTransfer_lift_gen hB S hSrcLam hDstLam
    hSO0 hDO0 hSL0 hDL0 hSS0 hDS0 hSS hDS hSN hDN hDDel hSDel hSW hDW
    hBalLe hNoOv hSB hDB (fun x hx keeps hn => hFr x hx hn keeps)⟩
  have hSig0 : ∀ a ∈ [accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc,
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint,
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst,
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth],
      accKey sMid a = accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth) →
      accCallerSigner sMid a = false := by
    intro a hMem hKeyEq
    have hAuthK := slot_key_eq_of_agree hB S.hiAuth S.hNdAuth (by decide) S.hAgreeAuth
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · have hK := slot_key_eq_of_agree hB S.hiSrc S.hNdSrc (by decide) S.hAgreeSrc
      rw [hK, hAuthK] at hKeyEq
      exact Bool.eq_false_iff.mpr fun hT =>
        hNotMem (hKeyEq ▸ (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiSrc S.hNdSrc).mp hT)
    · have hK := slot_key_eq_of_agree hB S.hiMint S.hNdMint (by decide) S.hAgreeMint
      rw [hK, hAuthK] at hKeyEq
      exact Bool.eq_false_iff.mpr fun hT =>
        hNotMem (hKeyEq ▸ (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiMint S.hNdMint).mp hT)
    · have hK := slot_key_eq_of_agree hB S.hiDst S.hNdDst (by decide) S.hAgreeDst
      rw [hK, hAuthK] at hKeyEq
      exact Bool.eq_false_iff.mpr fun hT =>
        hNotMem (hKeyEq ▸ (accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiDst S.hNdDst).mp hT)
    · exact Bool.eq_false_iff.mpr fun hT =>
        hNotMem ((accCallerSigner_iff_mem_signers c metas signers ix progId hB S.hPriv S.hiAuth S.hNdAuth).mp hT)
  have hD := hPda hSig0
  rw [hCaller, slot_key_eq_of_agree hB S.hiAuth S.hNdAuth (by decide) S.hAgreeAuth] at hD
  exact hD

end LeanSVM.Verify.SplTokenSpecs
