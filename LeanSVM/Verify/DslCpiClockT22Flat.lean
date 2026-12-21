import LeanSVM.CPI
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCpiClockT22Flat

O(1) stack/account flattening helpers for live `token2022CpiHandler` execution tests.
Replaces deep `writeU8` closure chains with flat `patchFn` views while preserving exact
`SvmState` equality (`mem_eq_patchFn`, `writeMeta_eq_raw`, `writeAccountInfo_eq_raw`,
`writeInstruction_eq_raw`).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiClockT22Flat

open LeanSVM LeanSVM.Verify

def u64Byte (v : UInt64) (i : Nat) : UInt8 := ((v >>> UInt64.ofNat (i * 8)) &&& 0xFF).toUInt8

def pkByte (pk : Pubkey) (i : Nat) : UInt8 :=
  if i < 8 then u64Byte pk.w0 i
  else if i < 16 then u64Byte pk.w1 (i - 8)
  else if i < 24 then u64Byte pk.w2 (i - 16)
  else if i < 32 then u64Byte pk.w3 (i - 24)
  else 0

def mkSlotByte (isSig isWr isExec : UInt8) (key owner : Pubkey)
    (lam dLen : UInt64) (db : Nat → UInt8) (off : Nat) : UInt8 :=
  if off == 0 then ABI.nonDupMarker
  else if off == 1 then isSig
  else if off == 2 then isWr
  else if off == 3 then isExec
  else if off < 8 then 0
  else if off < 40 then pkByte key (off - 8)
  else if off < 72 then pkByte owner (off - 40)
  else if off < 80 then u64Byte lam (off - 72)
  else if off < 88 then u64Byte dLen (off - 80)
  else db (off - 88)

def metaByte (v : AccountView) (w sg : UInt8) (off : Nat) : UInt8 :=
  if off < 8 then u64Byte (AccountView.keyPtr v) off
  else if off == 8 then w else if off == 9 then sg else 0

def infoByte (v : AccountView) (dLen : UInt64) (sg wr ex : UInt8) (off : Nat) : UInt8 :=
  if off < 8 then u64Byte (AccountView.keyPtr v) off
  else if off < 16 then u64Byte (v + ABI.accLamportsOffset) (off - 8)
  else if off < 24 then u64Byte dLen (off - 16)
  else if off < 32 then u64Byte (AccountView.dataPtr v) (off - 24)
  else if off < 40 then u64Byte (AccountView.ownerPtr v) (off - 32)
  else if off < 48 then 0
  else if off == 48 then sg else if off == 49 then wr else if off == 50 then ex else 0

def mkBa (n : Nat) (f : Nat → UInt8) : ByteArray := ⟨Array.ofFn (fun i : Fin n => f i.val)⟩

def patchFn (m₀ : UInt64 → UInt8) (lo : UInt64) (n : Nat) (f : Nat → UInt8) : UInt64 → UInt8 :=
  fun a => if lo ≤ a ∧ a.toNat < lo.toNat + n then f (a.toNat - lo.toNat) else m₀ a

theorem mem_eq_patchFn {m₀ m₁ : UInt64 → UInt8} {lo : UInt64} {n : Nat} {f : Nat → UInt8}
    (hNW : lo.toNat + n ≤ 2 ^ 64)
    (hOut : ∀ a : UInt64, a.toNat < lo.toNat ∨ lo.toNat + n ≤ a.toNat → m₁ a = m₀ a)
    (hIn : ∀ i : Fin n, m₁ (lo + UInt64.ofNat i.val) = f i.val) :
    m₁ = patchFn m₀ lo n f := by
  funext a
  unfold patchFn
  by_cases h : lo ≤ a ∧ a.toNat < lo.toNat + n
  · simp only [h]
    have hLo : lo.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp h.1
    have hi : a.toNat - lo.toNat < n := by omega
    have hAddr : lo + UInt64.ofNat (a.toNat - lo.toNat) = a := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    simpa [hAddr] using hIn ⟨a.toNat - lo.toNat, hi⟩
  · simp only [h, ↓reduceIte]
    refine hOut a ?_
    by_cases h1 : lo ≤ a
    · exact Or.inr (by
        have : ¬ a.toNat < lo.toNat + n := fun hlt => h ⟨h1, hlt⟩
        omega)
    · exact Or.inl (by
        have := mt UInt64.le_iff_toNat_le.mpr h1
        omega)

theorem patchFn_out {m₀ : UInt64 → UInt8} {lo : UInt64} {n : Nat} {f : Nat → UInt8} {a : UInt64}
    (hOut : a.toNat < lo.toNat ∨ lo.toNat + n ≤ a.toNat) :
    patchFn m₀ lo n f a = m₀ a := by
  unfold patchFn
  have hN : ¬ (lo ≤ a ∧ a.toNat < lo.toNat + n) := fun h => by
    have := UInt64.le_iff_toNat_le.mp h.1
    omega
  simp [hN]

theorem writeU8_mem_out_range {s : SvmState} {lo a : UInt64} {n : Nat} {v : UInt8}
    (hIn : lo.toNat ≤ a.toNat ∧ a.toNat < lo.toNat + n)
    {x : UInt64} (hOut : x.toNat < lo.toNat ∨ lo.toNat + n ≤ x.toNat) :
    (s.writeU8 a v).mem x = s.mem x := by
  have hNe : x ≠ a := fun h => by
    have := congrArg UInt64.toNat h
    omega
  simp [SvmState.writeU8, hNe]

theorem writeU64_mem_out_range {s : SvmState} {lo a v : UInt64} {n : Nat}
    (hNW : a.toNat + 8 ≤ 2 ^ 64)
    (hIn : lo.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ lo.toNat + n)
    {x : UInt64} (hOut : x.toNat < lo.toNat ∨ lo.toNat + n ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_span s a x v hNW fun h => by
    unfold inSpan at h
    have : (8 : UInt64).toNat = 8 := rfl
    omega

def writeMetaRaw (m : Ptr) (a : AccountView) (w sg : UInt8) (s : SvmState) : SvmState :=
  ((s.writeU64 m (AccountView.keyPtr a)).writeU8 (m + 8) w).writeU8 (m + 9) sg

def writeInfoRaw (p : Ptr) (a : AccountView) (dLen : UInt64) (isSig isWr isEx : UInt8)
    (s : SvmState) : SvmState :=
  ((((((((s.writeU64 p (AccountView.keyPtr a)).writeU64 (p + 8) (a + ABI.accLamportsOffset)).writeU64
    (p + 16) dLen).writeU64 (p + 24) (AccountView.dataPtr a)).writeU64 (p + 32) (AccountView.ownerPtr a)).writeU64
    (p + 40) 0).writeU8 (p + 48) isSig).writeU8 (p + 49) isWr).writeU8 (p + 50) isEx

def writeIxRaw (p pk mp nm dp dl : UInt64) (s : SvmState) : SvmState :=
  ((((s.writeU64 p pk).writeU64 (p + 8) mp).writeU64 (p + 16) nm).writeU64 (p + 24) dp).writeU64 (p + 32) dl

theorem writeMeta_eq_raw (m a : UInt64) (w sg : UInt8) (s : SvmState) :
    CPI.writeMeta m a w sg s = .ok () (writeMetaRaw m a w sg s) := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 writeMetaRaw
  simp only [Bind.bind, SolanaM.bind, u64_add_0]

theorem writeAccountInfo_eq_raw {p a : UInt64} {s : SvmState} {dLen : UInt64} {sg wr ex : UInt8}
    (hLen : s.readU64 (a + ABI.accDataLenOffset) = dLen)
    (hSg : s.readU8 (a + ABI.accIsSignerOffset) = sg)
    (hWr : s.readU8 (a + ABI.accIsWritableOffset) = wr)
    (hEx : s.readU8 (a + ABI.accIsExecutableOffset) = ex) :
    CPI.writeAccountInfo p a s = .ok () (writeInfoRaw p a dLen sg wr ex s) := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64
    storeU8 rawStoreU8 writeInfoRaw
  simp only [Bind.bind, SolanaM.bind, u64_add_0, hLen, hSg, hWr, hEx]

theorem writeInstruction_eq_raw (p pk mp nm dp dl : UInt64) (s : SvmState) :
    CPI.writeInstruction p pk mp nm dp dl s = .ok () (writeIxRaw p pk mp nm dp dl s) := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 writeIxRaw
  simp only [Bind.bind, SolanaM.bind, u64_add_0]

theorem writeMetaRaw_mem_out {s : SvmState} {lo m a : UInt64} {n : Nat} {w sg : UInt8}
    (hNW : m.toNat + 16 ≤ 2 ^ 64) (hIn : lo.toNat ≤ m.toNat ∧ m.toNat + 16 ≤ lo.toNat + n)
    {x : UInt64} (hOut : x.toNat < lo.toNat ∨ lo.toNat + n ≤ x.toNat) :
    (writeMetaRaw m a w sg s).mem x = s.mem x := by
  have h8 : (m + 8).toNat = m.toNat + 8 := u64_add_toNat_noWrap (by
    change m.toNat + 8 < 2 ^ 64
    omega)
  have h9 : (m + 9).toNat = m.toNat + 9 := u64_add_toNat_noWrap (by
    change m.toNat + 9 < 2 ^ 64
    omega)
  unfold writeMetaRaw
  rw [writeU8_mem_out_range (by omega) hOut, writeU8_mem_out_range (by omega) hOut,
    writeU64_mem_out_range (by omega) (by omega) hOut]

theorem writeInfoRaw_mem_out {s : SvmState} {lo p a dLen : UInt64} {n : Nat} {sg wr ex : UInt8}
    (hNW : p.toNat + 56 ≤ 2 ^ 64) (hIn : lo.toNat ≤ p.toNat ∧ p.toNat + 56 ≤ lo.toNat + n)
    {x : UInt64} (hOut : x.toNat < lo.toNat ∨ lo.toNat + n ≤ x.toNat) :
    (writeInfoRaw p a dLen sg wr ex s).mem x = s.mem x := by
  have hOff : ∀ (k : UInt64) (kn : Nat), k.toNat = kn → kn < 56 → (p + k).toNat = p.toNat + kn :=
    fun k kn hk hlt => hk ▸ u64_add_toNat_noWrap (by omega)
  have h8 := hOff 8 8 rfl (by decide)
  have h16 := hOff 16 16 rfl (by decide)
  have h24 := hOff 24 24 rfl (by decide)
  have h32 := hOff 32 32 rfl (by decide)
  have h40 := hOff 40 40 rfl (by decide)
  have h48 := hOff 48 48 rfl (by decide)
  have h49 := hOff 49 49 rfl (by decide)
  have h50 := hOff 50 50 rfl (by decide)
  unfold writeInfoRaw
  rw [writeU8_mem_out_range (by omega) hOut, writeU8_mem_out_range (by omega) hOut,
    writeU8_mem_out_range (by omega) hOut, writeU64_mem_out_range (by omega) (by omega) hOut,
    writeU64_mem_out_range (by omega) (by omega) hOut, writeU64_mem_out_range (by omega) (by omega) hOut,
    writeU64_mem_out_range (by omega) (by omega) hOut, writeU64_mem_out_range (by omega) (by omega) hOut,
    writeU64_mem_out_range (by omega) (by omega) hOut]

theorem writeIxRaw_mem_out {s : SvmState} {lo p pk mp nm dp dl : UInt64} {n : Nat}
    (hNW : p.toNat + 40 ≤ 2 ^ 64) (hIn : lo.toNat ≤ p.toNat ∧ p.toNat + 40 ≤ lo.toNat + n)
    {x : UInt64} (hOut : x.toNat < lo.toNat ∨ lo.toNat + n ≤ x.toNat) :
    (writeIxRaw p pk mp nm dp dl s).mem x = s.mem x := by
  have hOff : ∀ (k : UInt64) (kn : Nat), k.toNat = kn → kn < 40 → (p + k).toNat = p.toNat + kn :=
    fun k kn hk hlt => hk ▸ u64_add_toNat_noWrap (by omega)
  have h8 := hOff 8 8 rfl (by decide)
  have h16 := hOff 16 16 rfl (by decide)
  have h24 := hOff 24 24 rfl (by decide)
  have h32 := hOff 32 32 rfl (by decide)
  unfold writeIxRaw
  rw [writeU64_mem_out_range (by omega) (by omega) hOut, writeU64_mem_out_range (by omega) (by omega) hOut,
    writeU64_mem_out_range (by omega) (by omega) hOut, writeU64_mem_out_range (by omega) (by omega) hOut,
    writeU64_mem_out_range (by omega) (by omega) hOut]

theorem solanaM_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) (s : SvmState) :
    ((m >>= f) >>= g) s = (m >>= fun a => f a >>= g) s := by
  simp only [Bind.bind, SolanaM.bind]
  cases m s with
  | ok a s' => rfl
  | err c s' => rfl

private theorem solanaM_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) (s : SvmState) :
    ((Pure.pure a : SolanaM α) >>= f) s = f a s := rfl

def cpiChunk1 (src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × Ptr) := do
  let accs4 ← stackAlloc 32
  storeU64 accs4 0 src
  storeU64 accs4 8 mint
  storeU64 accs4 16 dst
  storeU64 accs4 24 auth
  let source ← loadU64 accs4 0
  let m ← loadU64 accs4 8
  let d ← loadU64 accs4 16
  let authority ← loadU64 accs4 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let data := buf + 328
  storeU8 data 0 12
  storeU64 data 1 amt
  storeU8 data 9 dec
  CPI.writeMeta metas source 1 0
  CPI.writeMeta (metas + 16) m 0 0
  CPI.writeMeta (metas + 32) d 1 0
  CPI.writeMeta (metas + 48) authority 0 1
  return (source, m, d, authority, buf)

def cpiChunk2 (buf : Ptr) (source mint : AccountView) : SolanaM Unit := do
  CPI.writeAccountInfo (buf + 104) source
  CPI.writeAccountInfo ((buf + 104) + 56) mint

def cpiChunk3 (tokProg : AccountView) (buf : Ptr) (dest authority : AccountView) : SolanaM Unit := do
  CPI.writeAccountInfo ((buf + 104) + 112) dest
  CPI.writeAccountInfo ((buf + 104) + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) (buf + 40) 4 (buf + 328) 10

def cpiInvoke (buf : Ptr) : SolanaM Unit := do
  let rc ← sysInvokeSignedC buf (buf + 104) 4 0 0
  SolanaM.require (rc == 0) rc

private theorem step_bind_eq {α β : Type} (m : SolanaM α) (f g : α → SolanaM β)
    (h : ∀ a s, f a s = g a s) (s : SvmState) :
    (m >>= f) s = (m >>= g) s := by
  simp only [Bind.bind, SolanaM.bind]
  cases m s with
  | ok a s' => exact h a s'
  | err c s' => rfl

theorem cpi_split_abstract (tokProg src mint dst auth : AccountView)
    (amt : UInt64) (dec : UInt8) (s : SvmState) :
    CPI.tokenTransferChecked tokProg src mint dst auth amt dec s =
    (do
      let (source, m, d, authority, buf) ← cpiChunk1 src mint dst auth amt dec
      cpiChunk2 buf source m
      cpiChunk3 tokProg buf d authority
      cpiInvoke buf) s := by
  have hMir : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s =
    (do
      let accs4 ← stackAlloc 32
      storeU64 accs4 0 src
      storeU64 accs4 8 mint
      storeU64 accs4 16 dst
      storeU64 accs4 24 auth
      SplTokenSpecs.mirrorExecTransferChecked tokProg accs4 amt dec 0) s := rfl
  rw [hMir]
  unfold SplTokenSpecs.mirrorExecTransferChecked cpiChunk1 cpiChunk2 cpiChunk3 cpiInvoke
  refine (step_bind_eq _ _ _ (fun accs4 s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun source s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun m s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun d s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun authority s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun buf s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  rw [solanaM_pure_bind]
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine step_bind_eq _ _ _ (fun _ s => ?_) s
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine (step_bind_eq _ _ _ (fun _ s => ?_) s).trans (solanaM_bind_assoc ..).symm
  refine step_bind_eq _ _ _ (fun _ s => ?_) s
  rfl

theorem writeU8_sp_comm (s : SvmState) (p : UInt64) (v : UInt8) (sp : UInt64) :
    { s.writeU8 p v with stackSp := sp } = { s with stackSp := sp }.writeU8 p v := rfl

theorem writeU16_sp_comm (s : SvmState) (p : UInt64) (v : UInt16) (sp : UInt64) :
    { s.writeU16 p v with stackSp := sp } = { s with stackSp := sp }.writeU16 p v := by
  unfold SvmState.writeU16
  rw [writeU8_sp_comm, writeU8_sp_comm]

theorem writeU32_sp_comm (s : SvmState) (p : UInt64) (v : UInt32) (sp : UInt64) :
    { s.writeU32 p v with stackSp := sp } = { s with stackSp := sp }.writeU32 p v := by
  unfold SvmState.writeU32
  rw [writeU16_sp_comm, writeU16_sp_comm]

theorem writeU64_sp_comm (s : SvmState) (p v sp : UInt64) :
    { s.writeU64 p v with stackSp := sp } = { s with stackSp := sp }.writeU64 p v := by
  unfold SvmState.writeU64
  rw [writeU32_sp_comm, writeU32_sp_comm]

theorem writeU8_with_mem (s : SvmState) (p : UInt64) (v : UInt8) (m : UInt64 → UInt8) :
    { s.writeU8 p v with mem := m } = { s with mem := m } := rfl

theorem writeU16_with_mem (s : SvmState) (p : UInt64) (v : UInt16) (m : UInt64 → UInt8) :
    { s.writeU16 p v with mem := m } = { s with mem := m } := by
  unfold SvmState.writeU16
  rw [writeU8_with_mem, writeU8_with_mem]

theorem writeU32_with_mem (s : SvmState) (p : UInt64) (v : UInt32) (m : UInt64 → UInt8) :
    { s.writeU32 p v with mem := m } = { s with mem := m } := by
  unfold SvmState.writeU32
  rw [writeU16_with_mem, writeU16_with_mem]

theorem writeU64_with_mem (s : SvmState) (p v : UInt64) (m : UInt64 → UInt8) :
    { s.writeU64 p v with mem := m } = { s with mem := m } := by
  unfold SvmState.writeU64
  rw [writeU32_with_mem, writeU32_with_mem]

theorem writeU8_eq_with_mem (s : SvmState) (p : UInt64) (v : UInt8) :
    s.writeU8 p v = { s with mem := (s.writeU8 p v).mem } := rfl

theorem writeU16_eq_with_mem (s : SvmState) (p : UInt64) (v : UInt16) :
    s.writeU16 p v = { s with mem := (s.writeU16 p v).mem } := by
  unfold SvmState.writeU16
  rw [writeU8_eq_with_mem, writeU8_with_mem]

theorem writeU32_eq_with_mem (s : SvmState) (p : UInt64) (v : UInt32) :
    s.writeU32 p v = { s with mem := (s.writeU32 p v).mem } := by
  unfold SvmState.writeU32
  rw [writeU16_eq_with_mem, writeU16_with_mem]

theorem writeU64_eq_with_mem (s : SvmState) (p v : UInt64) :
    s.writeU64 p v = { s with mem := (s.writeU64 p v).mem } := by
  unfold SvmState.writeU64
  rw [writeU32_eq_with_mem, writeU32_with_mem]

theorem writeMetaRaw_with_mem (m a : UInt64) (w sg : UInt8) (s : SvmState) (f : UInt64 → UInt8) :
    { writeMetaRaw m a w sg s with mem := f } = { s with mem := f } := by
  unfold writeMetaRaw
  rw [writeU8_with_mem, writeU8_with_mem, writeU64_with_mem]

theorem writeMetaRaw_eq_with_mem (m a : UInt64) (w sg : UInt8) (s : SvmState) :
    writeMetaRaw m a w sg s = { s with mem := (writeMetaRaw m a w sg s).mem } := by
  unfold writeMetaRaw
  rw [writeU8_eq_with_mem, writeU8_with_mem, writeU64_with_mem]

theorem forall_fin_376 {P : Fin 376 → Prop}
    (h : ∀ (q : Fin 8) (r : Fin 47), P ⟨q.val * 47 + r.val, by omega⟩) :
    ∀ i : Fin 376, P i := fun ⟨v, hv⟩ => by
  have hEq : (v / 47) * 47 + (v % 47) = v := by omega
  simpa [hEq] using h ⟨v / 47, by omega⟩ ⟨v % 47, Nat.mod_lt _ (by decide)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiClockT22Flat."

end LeanSVM.Verify.DslCpiClockT22Flat
