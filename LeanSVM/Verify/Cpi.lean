/-
  LeanSVM.Verify.Cpi
  Enforced CPI isolation & ownership theorems (A3/C10), general `defaultCpiHandler`
  safety & liveness specs for SPL Token v1 (`TransferChecked`, `InitializeAccount3`) &
  System Program (`Transfer`, `Allocate`, `Assign`) (A1/C9), and satisfiable PDA
  abstractions (`PdaListDistinct`, `PdaTargetSeedUnique`, Ed25519 `IsOffCurvePda`) (A4/C11).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.Layout

namespace LeanSVM.Verify

/-! ### 1. Raw Memory-Map Bridge Lemmas (`memReadU64` / `memWriteU64` / `memEq32`) -/

/-- `memReadU32 s.mem p` equals `s.readU32 p`. -/
theorem memReadU32_eq_readU32 (s : SvmState) (p : UInt64) :
    memReadU32 s.mem p = s.readU32 p := rfl

/-- `memReadU64 s.mem p` equals `s.readU64 p`. -/
theorem memReadU64_eq_readU64 (s : SvmState) (p : UInt64) :
    memReadU64 s.mem p = s.readU64 p := rfl

/-- `memWriteU64 s.mem p v` equals `(s.writeU64 p v).mem` at every byte `a`. -/
theorem memWriteU64_eq_writeU64_mem (s : SvmState) (p v a : UInt64) :
    memWriteU64 s.mem p v a = (s.writeU64 p v).mem a := by
  have h41 : p + 4 + 1 = p + 5 := u64_add_assoc p 4 1
  have h42 : p + 4 + 2 = p + 6 := u64_add_assoc p 4 2
  have h421 : p + 4 + 2 + 1 = p + 7 := by rw [u64_add_assoc, u64_add_assoc]; rfl
  have h21 : p + 2 + 1 = p + 3 := u64_add_assoc p 2 1
  unfold memWriteU64 memWriteU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  dsimp only
  rw [h421, h42, h41, h21]
  have b1 : (v.toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 8 + i < 64 by omega]
  have b2 : ((v.toUInt32 >>> 16).toUInt16).toUInt8 = (v >>> 16).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 16 + i < 32 by omega, show 16 + i < 64 by omega]
  have b3 : (((v.toUInt32 >>> 16).toUInt16) >>> 8).toUInt8 = (v >>> 24).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 24 + i < 32 by omega, show 24 + i < 64 by omega,
          show 16 + (8 + i) = 24 + i by omega]
  have b4 : (((v >>> 32).toUInt32).toUInt16).toUInt8 = (v >>> 32).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 32 + i < 64 by omega]
  have b5 : ((((v >>> 32).toUInt32).toUInt16) >>> 8).toUInt8 = (v >>> 40).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 32 + (8 + i) = 40 + i by omega]
  have b6 : ((((v >>> 32).toUInt32 >>> 16).toUInt16)).toUInt8 = (v >>> 48).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 16 + i < 32 by omega, show 32 + (16 + i) = 48 + i by omega]
  have b7 : (((((v >>> 32).toUInt32 >>> 16).toUInt16)) >>> 8).toUInt8 = (v >>> 56).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) < 32 by omega,
          show 32 + (16 + (8 + i)) = 56 + i by omega]
  have b0 : v.toUInt32.toUInt16.toUInt8 = v.toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

theorem memWriteU64_eq_writeU64_fun (s : SvmState) (p v : UInt64) :
    memWriteU64 s.mem p v = (s.writeU64 p v).mem :=
  funext (memWriteU64_eq_writeU64_mem s p v)

theorem memWriteU32_outside (mem : UInt64 → UInt8) (p x : UInt64) (v : UInt32)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hx : ¬ inSpanNat p 4 x) :
    memWriteU32 mem p v x = mem x := by
  unfold memWriteU32 memWriteU8
  unfold inSpanNat at hx
  have hn1 : (1 : UInt64).toNat = 1 := rfl
  have hn2 : (2 : UInt64).toNat = 2 := rfl
  have hn3 : (3 : UInt64).toNat = 3 := rfl
  have h1 : (p + 1).toNat = p.toNat + 1 := by
    rw [u64_add_toNat_noWrap (by omega), hn1]
  have h2 : (p + 2).toNat = p.toNat + 2 := by
    rw [u64_add_toNat_noWrap (by omega), hn2]
  have h3 : (p + 3).toNat = p.toNat + 3 := by
    rw [u64_add_toNat_noWrap (by omega), hn3]
  have hne0 : x ≠ p := by
    intro h
    apply hx
    subst h
    exact ⟨Nat.le_refl _, by omega⟩
  have hne1 : x ≠ p + 1 := by
    intro h
    apply hx
    rw [h, h1]
    exact ⟨by omega, by omega⟩
  have hne2 : x ≠ p + 2 := by
    intro h
    apply hx
    rw [h, h2]
    exact ⟨by omega, by omega⟩
  have hne3 : x ≠ p + 3 := by
    intro h
    apply hx
    rw [h, h3]
    exact ⟨by omega, by omega⟩
  simp [hne0, hne1, hne2, hne3]

theorem memWriteU32_zero_inside (mem : UInt64 → UInt8) (p x : UInt64)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hx : inSpanNat p 4 x) :
    memWriteU32 mem p 0 x = 0 := by
  unfold memWriteU32 memWriteU8
  unfold inSpanNat at hx
  have hn1 : (1 : UInt64).toNat = 1 := rfl
  have hn2 : (2 : UInt64).toNat = 2 := rfl
  have hn3 : (3 : UInt64).toNat = 3 := rfl
  have h1 : (p + 1).toNat = p.toNat + 1 := by
    rw [u64_add_toNat_noWrap (by omega), hn1]
  have h2 : (p + 2).toNat = p.toNat + 2 := by
    rw [u64_add_toNat_noWrap (by omega), hn2]
  have h3 : (p + 3).toNat = p.toNat + 3 := by
    rw [u64_add_toNat_noWrap (by omega), hn3]
  have hcases : x = p ∨ x = p + 1 ∨ x = p + 2 ∨ x = p + 3 := by
    have h0' : x.toNat = p.toNat ∨ x.toNat = p.toNat + 1 ∨
        x.toNat = p.toNat + 2 ∨ x.toNat = p.toNat + 3 := by omega
    rcases h0' with h | h | h | h
    · left
      exact UInt64.toNat_inj.mp h
    · right
      left
      exact UInt64.toNat_inj.mp (by omega)
    · right
      right
      left
      exact UInt64.toNat_inj.mp (by omega)
    · right
      right
      right
      exact UInt64.toNat_inj.mp (by omega)
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp

theorem memWriteU64_outside (mem : UInt64 → UInt8) (p x v : UInt64)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hx : ¬ inSpan p 8 x) :
    memWriteU64 mem p v x = mem x := by
  let s : SvmState := { SvmState.empty with mem := mem }
  rw [show mem = s.mem from rfl, memWriteU64_eq_writeU64_mem s p v x]
  exact mem_writeU64_outside_span s p x v hp hx

theorem memReadU64_writeU64_same (mem : UInt64 → UInt8) (p v : UInt64) :
    memReadU64 (memWriteU64 mem p v) p = v := by
  let s : SvmState := { SvmState.empty with mem := mem }
  have h1 : memWriteU64 mem p v = (s.writeU64 p v).mem := memWriteU64_eq_writeU64_fun s p v
  rw [h1]
  exact SvmState.readU64_writeU64_same s p v

theorem memReadU64_writeU64_disjoint (mem : UInt64 → UInt8) (p q v : UInt64)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : spansDisjoint p 8 q 8) :
    memReadU64 (memWriteU64 mem p v) q = memReadU64 mem q := by
  let s : SvmState := { SvmState.empty with mem := mem }
  have h1 : memWriteU64 mem p v = (s.writeU64 p v).mem := memWriteU64_eq_writeU64_fun s p v
  rw [h1]
  exact readU64_writeU64_disjoint_span s p q v hp hq hd

theorem memEq32_iff_readPubkey (s : SvmState) (p1 p2 : UInt64) :
    memEq32 s.mem p1 p2 = true ↔ readPubkey s p1 = readPubkey s p2 := by
  unfold memEq32 readPubkey
  simp only [memReadU64_eq_readU64, Bool.and_eq_true, beq_iff_eq, Pubkey.mk.injEq, and_assoc]

theorem memIsZero32_iff_readPubkey (s : SvmState) (p : UInt64) :
    memIsZero32 s.mem p = true ↔ readPubkey s p = Pubkey.zero := by
  unfold memIsZero32 readPubkey Pubkey.zero
  simp only [memReadU64_eq_readU64, beq_iff_eq, Pubkey.mk.injEq]
  have hor0 : ∀ x y : UInt64, (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := fun x y => by
    constructor
    · intro h
      constructor
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero, BitVec.getLsbD_zero,
          Bool.or_eq_false_iff] at this
        simpa [UInt64.toBitVec_zero, BitVec.getLsbD_zero] using this.1
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero, BitVec.getLsbD_zero,
          Bool.or_eq_false_iff] at this
        simpa [UInt64.toBitVec_zero, BitVec.getLsbD_zero] using this.2
    · rintro ⟨rfl, rfl⟩; decide
  rw [hor0, hor0, hor0, and_assoc, and_assoc]

theorem memZeroBytes_outside (mem : UInt64 → UInt8) (dst x : UInt64) (len : Nat)
    (hdst : dst.toNat + len ≤ 2 ^ 64) (hx : ¬ inSpanNat dst len x) :
    memZeroBytes mem dst len x = mem x := by
  unfold memZeroBytes memFillBytes
  have hge : ¬ (x - dst).toNat < len := by
    intro hlt
    apply hx
    unfold inSpanNat
    by_cases hle : dst.toNat ≤ x.toNat
    · rw [u64_sub_toNat_noWrap hle] at hlt; omega
    · have hxlt := x.toNat_lt; have hdlt := dst.toNat_lt
      have hsub : (x - dst).toNat = 2 ^ 64 + x.toNat - dst.toNat := by
        rw [UInt64.toNat_sub]
        have : (2 ^ 64 - dst.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - dst.toNat + x.toNat :=
          Nat.mod_eq_of_lt (by omega)
        omega
      omega
  simp [hge]

theorem memZeroBytes_inside (mem : UInt64 → UInt8) (dst x : UInt64) (len : Nat)
    (hx : inSpanNat dst len x) :
    memZeroBytes mem dst len x = 0 := by
  unfold memZeroBytes memFillBytes
  unfold inSpanNat at hx
  have hlt : (x - dst).toNat < len := by
    rw [u64_sub_toNat_noWrap hx.1]; omega
  simp [hlt]

theorem memCopyBytes_outside (mem : UInt64 → UInt8) (dst src x : UInt64) (len : Nat)
    (hdst : dst.toNat + len ≤ 2 ^ 64) (hx : ¬ inSpanNat dst len x) :
    memCopyBytes mem dst src len x = mem x := by
  unfold memCopyBytes
  have hge : ¬ (x - dst).toNat < len := by
    intro hlt
    apply hx
    unfold inSpanNat
    by_cases hle : dst.toNat ≤ x.toNat
    · rw [u64_sub_toNat_noWrap hle] at hlt; omega
    · have hxlt := x.toNat_lt; have hdlt := dst.toNat_lt
      have hsub : (x - dst).toNat = 2 ^ 64 + x.toNat - dst.toNat := by
        rw [UInt64.toNat_sub]
        have : (2 ^ 64 - dst.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - dst.toNat + x.toNat :=
          Nat.mod_eq_of_lt (by omega)
        omega
      omega
  simp [hge]

theorem memEq32_self (mem : UInt64 → UInt8) (p : UInt64) : memEq32 mem p p = true := by
  unfold memEq32; simp

/-! ### 2. Universal CPI Isolation & Ownership Theorems (A3/C10 — ALL `cpiHandler`s!) -/

/-- **THEOREM (`sysInvokeSignedC_preserves_caller_frame`, A3/C10)**:
    Quantified over ALL `s.cpiHandler`s (including arbitrary adversarial callees!):
    1. All caller metadata (`stackSp`, `slot`, `rent`, `callerProgramId`, `cpiHandler`, etc.)
       is 100% unchanged.
    2. If every callee-writable account's fields (`lamports`, `owner`, `data_len`, `data`)
       lie above `STACK_MEM_HI` (as guaranteed by Solana's ABI `[ACC_MEM_LO, 2^64)`), then
       EVERY caller stack byte `x < STACK_MEM_HI` is byte-for-byte unchanged (`s'.mem x = s.mem x`)! -/
theorem sysInvokeSignedC_preserves_caller_frame
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hAccsAboveStack :
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      ∀ info ∈ inv.infos,
        cpiMetaAllowsWrite s.mem inv info = true →
        STACK_MEM_HI.toNat ≤ info.lamportsPtr.toNat ∧ info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ info.ownerPtr.toNat ∧ info.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ (info.infoPtr + 16).toNat ∧ (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ (info.lamportsPtr + 8).toNat ∧ (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ info.dataPtr.toNat ∧
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
        info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64) :
    s'.stackSp = s.stackSp ∧
    s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x := by
  have hMeta := sysInvokeSignedC_preserves_caller_meta ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep
  refine ⟨hMeta.1, hMeta.2.1, hMeta.2.2.2.2.2.2.2.2, ?_⟩
  intro x hx
  have hSubLt : ∀ (p w : UInt64), STACK_MEM_HI.toNat ≤ p.toNat → p.toNat + w.toNat ≤ 2 ^ 64 →
      ¬ (x - p < w) := fun p w hp hpw hlt => by
    have hltN := UInt64.lt_iff_toNat_lt.mp hlt
    have hxlt := x.toNat_lt; have hplt := p.toNat_lt
    have hsub : (x - p).toNat = 2 ^ 64 + x.toNat - p.toNat := by
      rw [UInt64.toNat_sub]
      have : (2 ^ 64 - p.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + x.toNat :=
        Nat.mod_eq_of_lt (by omega)
      omega
    omega
  apply sysInvokeSignedC_preserves_foreign_account_data ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep x
  dsimp only
  intro info hmem hmaw
  rcases hAccsAboveStack info hmem hmaw with
    ⟨hl1, hl2, ho1, ho2, hi1, hi2, hl81, hl82, hd1, hdlNW, hd2⟩
  exact ⟨hSubLt info.lamportsPtr 8 hl1 hl2,
    Or.inr ⟨UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hdlNW]; omega),
            hSubLt info.ownerPtr 32 ho1 ho2,
            hSubLt (info.infoPtr + 16) 8 hi1 hi2,
            hSubLt (info.lamportsPtr + 8) 8 hl81 hl82,
            hSubLt info.dataPtr (info.dataLen + MAX_PERMITTED_DATA_INCREASE) hd1
              (by rw [u64_add_toNat_noWrap hdlNW]; omega)⟩⟩

/-! ### 3. General `defaultCpiHandler` Safety (`_ok`) & Liveness (`_succeeds`) Specs (A1/C9) -/

/-- Helper predicate: `inv` invokes canonical SPL Token v1 (`Tokenkeg...`). -/
def isSplTokenV1Inv (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  memReadU64 mem inv.progKeyPtr = CPI.TOKEN_PROG_W0 ∧
  memReadU64 mem (inv.progKeyPtr + 8) = CPI.TOKEN_PROG_W1 ∧
  memReadU64 mem (inv.progKeyPtr + 16) = CPI.TOKEN_PROG_W2 ∧
  memReadU64 mem (inv.progKeyPtr + 24) = CPI.TOKEN_PROG_W3

/-- Helper predicate: `inv` invokes canonical Solana System Program (`1111...1111`). -/
def isSystemProgInv (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  memIsZero32 mem inv.progKeyPtr = true

theorem memEq32_symm (mem : UInt64 → UInt8) (a b : UInt64)
    (h : memEq32 mem a b = true) : memEq32 mem b a = true := by
  unfold memEq32 at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨⟨⟨h.1.1.1.symm, h.1.1.2.symm⟩, h.1.2.symm⟩, h.2.symm⟩

theorem memEq32_trans (mem : UInt64 → UInt8) (a b c : UInt64)
    (hab : memEq32 mem a b = true) (hbc : memEq32 mem b c = true) :
    memEq32 mem a c = true := by
  unfold memEq32 at hab hbc ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
  exact ⟨⟨⟨hab.1.1.1.trans hbc.1.1.1, hab.1.1.2.trans hbc.1.1.2⟩,
    hab.1.2.trans hbc.1.2⟩, hab.2.trans hbc.2⟩

theorem memEq32_congr_right (mem : UInt64 → UInt8) (a b c : UInt64)
    (hbc : memEq32 mem b c = true) : memEq32 mem a b = memEq32 mem a c := by
  cases hab : memEq32 mem a b
  · cases hac : memEq32 mem a c
    · rfl
    · exfalso
      have h1 := memEq32_trans mem a c b hac (memEq32_symm mem b c hbc)
      rw [h1] at hab
      cases hab
  · exact (memEq32_trans mem a b c hab hbc).symm

theorem resolveCpiMetaInfos_length (mem : UInt64 → UInt8) (infos : List CpiAccountInfo)
    (callerSlots : List CpiCallerSlot := []) :
    ∀ (ms : List CpiAccountMeta) (res : List CpiAccountInfo),
      resolveCpiMetaInfos mem infos ms callerSlots = some res → res.length = ms.length
  | [], res, h => by
    simp only [resolveCpiMetaInfos, Option.some.injEq] at h
    subst h
    rfl
  | m :: ms, res, h => by
    unfold resolveCpiMetaInfos at h
    dsimp only at h
    split at h
    · cases h
    · rename_i info _
      cases hr : resolveCpiMetaInfos mem infos ms callerSlots with
      | none => simp [hr] at h
      | some rest =>
        simp only [hr, Option.some.injEq] at h
        subst h
        simp [resolveCpiMetaInfos_length mem infos callerSlots ms rest hr]

/-- No program account is recorded with the key at `pkPtr`, so a call takes the account under that key from
    the infos it is given. -/
def cpiNoProgramRecord (mem : UInt64 → UInt8) (slots : List CpiCallerSlot) (pkPtr : UInt64) : Prop :=
  slots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes mem pkPtr 32) = none

theorem cpiNoProgramRecord_nil (mem : UInt64 → UInt8) (pkPtr : UInt64) : cpiNoProgramRecord mem [] pkPtr := rfl

theorem cpiIsExecutableKey_eq_false_of_noProgramRecord {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {pkPtr : UInt64} (h : cpiNoProgramRecord mem inv.callerSlots pkPtr) :
    cpiIsExecutableKey mem inv pkPtr = false := by
  unfold cpiIsExecutableKey cpiCallerSlotLookup
  cases found : inv.callerSlots.find? (fun cs => cs.key == memReadBytes mem pkPtr 32) with
  | none => rfl
  | some cs =>
    have key := List.find?_some found
    have among := List.mem_of_find?_eq_some found
    have := List.find?_eq_none.mp h cs among
    simpa [key] using this

/-- `r` is what a meta naming the key at `pk` resolves to when `info` is the first passed info with that key:
    that info, or for a recorded program account the record's. -/
def cpiTakenFor (mem : UInt64 → UInt8) (slots : List CpiCallerSlot) (pk : UInt64) (info r : CpiAccountInfo) : Prop :=
  r = info ∨ ∃ cs ∈ slots, cs.isExecutable = true ∧ cs.key = memReadBytes mem pk 32 ∧ r = { cs.info with keyPtr := pk }

theorem cpiTakenFor.eq_of_noProgramRecord {mem : UInt64 → UInt8} {slots : List CpiCallerSlot} {pk : UInt64}
    {info r : CpiAccountInfo} (taken : cpiTakenFor mem slots pk info r)
    (none_ : cpiNoProgramRecord mem slots pk) : r = info := by
  rcases taken with same | ⟨cs, among, program, key, -⟩
  · exact same
  · exact absurd (List.find?_eq_none.mp none_ cs among) (by simp [program, key])

/-- What is taken carries the key of the passed info. -/
theorem cpiTakenFor.key {mem : UInt64 → UInt8} {slots : List CpiCallerSlot} {pk : UInt64}
    {info r : CpiAccountInfo} (taken : cpiTakenFor mem slots pk info r)
    (carries : memEq32 mem info.keyPtr pk = true) : memEq32 mem r.keyPtr info.keyPtr = true := by
  rcases taken with rfl | ⟨cs, -, -, -, rfl⟩
  · exact memEq32_self mem _
  · exact memEq32_symm mem info.keyPtr pk carries

/-- A program among the caller's accounts that has this key is this account itself, with the same lengths and flags. -/
def cpiRecordsAgree (mem : UInt64 → UInt8) (slots : List CpiCallerSlot) (info : CpiAccountInfo) : Prop :=
  ∀ cs ∈ slots, cs.isExecutable = true → cs.key = memReadBytes mem info.keyPtr 32 →
    cs.info = { info with infoPtr := cs.info.infoPtr, keyPtr := cs.info.keyPtr }

/-- Where every program recorded under the key of `info` says what `info` says, what is taken for it differs from
`info` only in where the two pointers lead from, not in what they point to. -/
theorem cpiTakenFor.of_records {mem : UInt64 → UInt8} {slots : List CpiCallerSlot} {pk : UInt64}
    {info r : CpiAccountInfo} (taken : cpiTakenFor mem slots pk info r)
    (records : cpiRecordsAgree mem slots info)
    (keys : memReadBytes mem pk 32 = memReadBytes mem info.keyPtr 32) :
    ∃ infoPtr keyPtr, r = { info with infoPtr := infoPtr, keyPtr := keyPtr } ∧
      memReadBytes mem keyPtr 32 = memReadBytes mem info.keyPtr 32 := by
  rcases taken with rfl | ⟨cs, among, program, key, rfl⟩
  · exact ⟨r.infoPtr, r.keyPtr, rfl, rfl⟩
  · exact ⟨cs.info.infoPtr, pk, by rw [records cs among program (key.trans keys)], keys⟩

/-- Expected decoded `CpiAccountInfo` produced by `CPI.writeAccountInfo infoPtr acc` from state `s`. -/
def expectedCpiInfo (s : SvmState) (infoPtr : Ptr) (acc : AccountView) : CpiAccountInfo :=
  { infoPtr     := infoPtr
    keyPtr      := AccountView.keyPtr acc
    lamportsPtr := acc + ABI.accLamportsOffset
    dataLen     := s.readU64 (acc + ABI.accDataLenOffset)
    dataPtr     := AccountView.dataPtr acc
    ownerPtr    := AccountView.ownerPtr acc
    isSigner    := s.mem (acc + ABI.accIsSignerOffset) != 0
    isWritable  := s.mem (acc + ABI.accIsWritableOffset) != 0 }

/-- A program recorded under this account's key is this account: its record has the account's lamports, owner and data
pointers, its length and its flags, and the header says it is a program. True of every account of a transaction. -/
def OwnRecord (s : SvmState) (acc : AccountView) : Prop :=
  ∀ cs ∈ s.callerSlots, cs.isExecutable = true → cs.key = memReadBytes s.mem (AccountView.keyPtr acc) 32 →
    cs.info = expectedCpiInfo s cs.info.infoPtr acc ∧ s.readU8 (acc + ABI.accIsExecutableOffset) ≠ 0

/-- Where no program is recorded under the key there is nothing to agree with. -/
theorem OwnRecord.of_noProgramRecord {s : SvmState} {acc : AccountView}
    (none_ : cpiNoProgramRecord s.mem s.callerSlots (AccountView.keyPtr acc)) : OwnRecord s acc :=
  fun cs among program key => absurd (List.find?_eq_none.mp none_ cs among) (by simp [program, key])

/-- An account whose header says it is no program has no program recorded under its key. -/
theorem OwnRecord.noProgramRecord {s : SvmState} {acc : AccountView} (own : OwnRecord s acc)
    (plain : s.readU8 (acc + ABI.accIsExecutableOffset) = 0) {mem : UInt64 → UInt8} {pk : UInt64}
    (keys : memReadBytes mem pk 32 = memReadBytes s.mem (AccountView.keyPtr acc) 32) :
    cpiNoProgramRecord mem s.callerSlots pk := by
  refine List.find?_eq_none.mpr fun cs among both => ?_
  rw [Bool.and_eq_true, beq_iff_eq] at both
  exact (own cs among both.1 (both.2.trans keys)).2 plain

/-- What is taken for an account with such records has the account's lamports, so its privileges. -/
theorem OwnRecord.takenFor_lamports {s : SvmState} {acc : AccountView} (own : OwnRecord s acc)
    {mem : UInt64 → UInt8} {pk : UInt64} {info r : CpiAccountInfo}
    (keys : memReadBytes mem pk 32 = memReadBytes s.mem (AccountView.keyPtr acc) 32)
    (taken : cpiTakenFor mem s.callerSlots pk info r)
    (lamports : info.lamportsPtr = acc + ABI.accLamportsOffset) : r.lamportsPtr = acc + ABI.accLamportsOffset := by
  rcases taken with rfl | ⟨cs, among, program, key, rfl⟩
  · exact lamports
  · show cs.info.lamportsPtr = acc + ABI.accLamportsOffset
    rw [(own cs among program (key.trans keys)).1]
    rfl

/-- What is taken for an account whose record is its own is again what the account's info says, at some address. -/
theorem expected_of_taken {s0 : SvmState} {acc : AccountView} (own : OwnRecord s0 acc) {mem : Ptr → UInt8}
    {pk ip : Ptr} {r : CpiAccountInfo} (same : pk = acc.keyPtr)
    (keys : memReadBytes mem pk 32 = memReadBytes s0.mem acc.keyPtr 32)
    (taken : cpiTakenFor mem s0.callerSlots pk (expectedCpiInfo s0 ip acc) r) :
    ∃ ip', r = expectedCpiInfo s0 ip' acc := by
  rcases taken with rfl | ⟨cs, among, program, key, rfl⟩
  · exact ⟨ip, rfl⟩
  · refine ⟨cs.info.infoPtr, ?_⟩
    rw [(own cs among program (key.trans keys)).1, same]
    rfl

theorem resolveCpiMetaInfos_cons_taken {mem : UInt64 → UInt8} {infos rest : List CpiAccountInfo}
    {slots : List CpiCallerSlot} {m : CpiAccountMeta} {ms : List CpiAccountMeta} {i : CpiAccountInfo}
    (found : infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) = some i)
    (tail : resolveCpiMetaInfos mem infos ms slots = some rest) :
    ∃ r, cpiTakenFor mem slots m.pubkeyPtr i r ∧ resolveCpiMetaInfos mem infos (m :: ms) slots = some (r :: rest) := by
  cases recorded : slots.find? (fun cs => cs.isExecutable && cs.key == memReadBytes mem m.pubkeyPtr 32) with
  | none => exact ⟨i, .inl rfl, by simp [resolveCpiMetaInfos, recorded, found, tail]⟩
  | some cs =>
    have both := List.find?_some recorded
    rw [Bool.and_eq_true, beq_iff_eq] at both
    exact ⟨_, .inr ⟨cs, List.mem_of_find?_eq_some recorded, both.1, both.2, rfl⟩,
      by simp [resolveCpiMetaInfos, recorded, tail]⟩

private theorem find?_eq_some_of_memEq32_unique (mem : UInt64 → UInt8)
    (a : CpiAccountInfo) (pk : UInt64) :
    ∀ (l : List CpiAccountInfo),
      memEq32 mem a.keyPtr pk = true →
      (∀ x ∈ l, memEq32 mem x.keyPtr a.keyPtr = true → x = a) →
      a ∈ l →
      l.find? (fun info => memEq32 mem info.keyPtr pk) = some a
  | [], _, _, ha => by cases ha
  | x :: xs, hap, hU, ha => by
    rw [List.find?_cons]
    cases hx : memEq32 mem x.keyPtr pk with
    | true =>
      have hxa : memEq32 mem x.keyPtr a.keyPtr = true :=
        memEq32_trans mem x.keyPtr pk a.keyPtr hx (memEq32_symm mem a.keyPtr pk hap)
      rw [hU x List.mem_cons_self hxa]
    | false =>
      have ha' : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl h =>
          subst h
          rw [hap] at hx
          cases hx
        | inr h => exact h
      exact find?_eq_some_of_memEq32_unique mem a pk xs hap
        (fun y hy hya => hU y (List.mem_cons_of_mem x hy) hya) ha'

private theorem pairwise_memEq32_unique (mem : UInt64 → UInt8) :
    ∀ (l : List CpiAccountInfo),
      l.Pairwise (fun x y => memEq32 mem x.keyPtr y.keyPtr = false) →
      ∀ a ∈ l, ∀ x ∈ l, memEq32 mem x.keyPtr a.keyPtr = true → x = a
  | [], _, _, ha, _, _, _ => by cases ha
  | z :: zs, hP, a, ha, x, hx, hxa => by
    rw [List.pairwise_cons] at hP
    cases List.mem_cons.mp ha with
    | inl ha' =>
      subst ha'
      cases List.mem_cons.mp hx with
      | inl hx' => exact hx'
      | inr hx' =>
        have hF := hP.1 x hx'
        have hT := memEq32_symm mem x.keyPtr a.keyPtr hxa
        rw [hT] at hF
        cases hF
    | inr ha' =>
      cases List.mem_cons.mp hx with
      | inl hx' =>
        subst hx'
        have hF := hP.1 a ha'
        rw [hxa] at hF
        cases hF
      | inr hx' => exact pairwise_memEq32_unique mem zs hP.2 a ha' x hx' hxa

/-- Bridge lemma: when `inv.infos` has pairwise distinct pubkeys and `inv`'s decoded metas
    align 1-to-1 with `inv.infos`, `resolveDefaultCpiInfos mem inv = some inv.infos`. -/
theorem resolveDefaultCpiInfos_aligned (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hPtr : inv.metasLen ≠ 0 → inv.metasPtr ≠ 0)
    (hLenBound : inv.metasLen ≤ 255)
    (hPairwise : inv.infos.Pairwise (fun a b => memEq32 mem a.keyPtr b.keyPtr = false))
    (hLen : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = inv.infos.length)
    (hAlign : ∀ (i : Nat) (hi : i < inv.infos.length)
      (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length),
      memEq32 mem inv.infos[i].keyPtr
        (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i].pubkeyPtr = true)
    (hRec : ∀ m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat,
      cpiNoProgramRecord mem inv.callerSlots m.pubkeyPtr) :
    resolveDefaultCpiInfos mem inv = some inv.infos := by
  have hAux : ∀ (sub : List CpiAccountInfo) (ms : List CpiAccountMeta),
      (∀ a ∈ sub, a ∈ inv.infos) →
      ms.length = sub.length →
      (∀ m ∈ ms, cpiNoProgramRecord mem inv.callerSlots m.pubkeyPtr) →
      (∀ (i : Nat) (hi : i < sub.length) (hm : i < ms.length),
        memEq32 mem sub[i].keyPtr ms[i].pubkeyPtr = true) →
      resolveCpiMetaInfos mem inv.infos ms inv.callerSlots = some sub := by
    intro sub
    induction sub with
    | nil =>
      intro ms _ hL _ _
      cases ms with
      | nil => rfl
      | cons _ _ => simp at hL
    | cons a sub' ih =>
      intro ms hSub hL hNo hAl
      cases ms with
      | nil => simp at hL
      | cons m ms' =>
        have haMem := hSub a List.mem_cons_self
        have hHead : memEq32 mem a.keyPtr m.pubkeyPtr = true :=
          hAl 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        have hFind := find?_eq_some_of_memEq32_unique mem a m.pubkeyPtr inv.infos hHead
          (pairwise_memEq32_unique mem inv.infos hPairwise a haMem) haMem
        have hTail := ih ms' (fun x hx => hSub x (List.mem_cons_of_mem a hx))
          (Nat.succ.inj hL) (fun x hx => hNo x (List.mem_cons_of_mem m hx))
          (fun i hi hm => hAl (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hm))
        have hSlot := hNo m List.mem_cons_self
        unfold cpiNoProgramRecord at hSlot
        unfold resolveCpiMetaInfos
        simp only [hSlot, hFind, hTail]
  unfold resolveDefaultCpiInfos
  have hCond : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
    have hNotGt : decide (inv.metasLen > 255) = false := by
      rw [decide_eq_false_iff_not]
      change ¬ (255 < inv.metasLen.toNat)
      have hLe : inv.metasLen.toNat ≤ 255 := hLenBound
      omega
    rw [hNotGt, Bool.or_false]
    cases hL : (inv.metasLen != 0)
    · rfl
    · simp only [Bool.true_and, beq_eq_false_iff_ne]
      exact hPtr (bne_iff_ne.mp hL)
  rw [hCond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact hAux inv.infos (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)
    (fun _ hx => hx) hLen hRec hAlign

/-- Single-account aligned resolution (`metasLen = 1`, `infos = a :: rest`):
    requires no distinctness hypothesis. -/
theorem resolveDefaultCpiInfos_metas1 (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (a : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hInfos : inv.infos = a :: rest)
    (hMLen : inv.metasLen = 1) (hMPtr : inv.metasPtr ≠ 0)
    (hM0 : memEq32 mem a.keyPtr (memReadU64 mem inv.metasPtr) = true)
    (h0 : cpiNoProgramRecord mem inv.callerSlots (memReadU64 mem inv.metasPtr)) :
    resolveDefaultCpiInfos mem inv = some [a] := by
  unfold cpiNoProgramRecord at h0
  unfold resolveDefaultCpiInfos
  have hCond : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
    simp [hMLen, hMPtr]
  rw [hCond, hMLen, hInfos]
  simp [decodeCpiMetas, resolveCpiMetaInfos, h0, hM0]

/-- Two-account aligned resolution without distinctness: what is taken for `m0` is from `a`, and what is taken
    for `m1` is from `a` or `b` (matching `b.keyPtr`). A recorded program account is taken from its record. -/
theorem resolveDefaultCpiInfos_metas2_any (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (a b : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hInfos : inv.infos = a :: b :: rest)
    (hMLen : inv.metasLen = 2) (hMPtr : inv.metasPtr ≠ 0)
    (hM0 : memEq32 mem a.keyPtr (memReadU64 mem inv.metasPtr) = true)
    (hM1 : memEq32 mem b.keyPtr (memReadU64 mem (inv.metasPtr + 16)) = true) :
    ∃ b0 a' b', (b0 = a ∨ b0 = b) ∧ memEq32 mem b0.keyPtr b.keyPtr = true ∧
      cpiTakenFor mem inv.callerSlots (memReadU64 mem inv.metasPtr) a a' ∧
      cpiTakenFor mem inv.callerSlots (memReadU64 mem (inv.metasPtr + 16)) b0 b' ∧
      resolveDefaultCpiInfos mem inv = some [a', b'] := by
  have hCond : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
    simp [hMLen, hMPtr]
  obtain ⟨b0, among, bKey, found1⟩ : ∃ b0, (b0 = a ∨ b0 = b) ∧ memEq32 mem b0.keyPtr b.keyPtr = true ∧
      inv.infos.find? (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16))) = some b0 := by
    rw [hInfos]
    cases ha1 : memEq32 mem a.keyPtr (memReadU64 mem (inv.metasPtr + 16)) with
    | true =>
      exact ⟨a, Or.inl rfl,
        memEq32_trans mem a.keyPtr (memReadU64 mem (inv.metasPtr + 16)) b.keyPtr ha1
          (memEq32_symm mem b.keyPtr _ hM1), by simp [ha1]⟩
    | false => exact ⟨b, Or.inr rfl, memEq32_self mem b.keyPtr, by simp [ha1, hM1]⟩
  have found0 : inv.infos.find? (fun info => memEq32 mem info.keyPtr (memReadU64 mem inv.metasPtr)) = some a := by
    rw [hInfos, List.find?_cons, hM0]
  have metas : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat =
      [{ pubkeyPtr := memReadU64 mem inv.metasPtr, isWritable := mem (inv.metasPtr + 8) != 0,
         isSigner := mem (inv.metasPtr + 9) != 0 },
       { pubkeyPtr := memReadU64 mem (inv.metasPtr + 16), isWritable := mem (inv.metasPtr + 16 + 8) != 0,
         isSigner := mem (inv.metasPtr + 16 + 9) != 0 }] := by
    rw [hMLen]; rfl
  obtain ⟨b', taken1, tail1⟩ := resolveCpiMetaInfos_cons_taken
    (m := { pubkeyPtr := memReadU64 mem (inv.metasPtr + 16), isWritable := mem (inv.metasPtr + 16 + 8) != 0,
            isSigner := mem (inv.metasPtr + 16 + 9) != 0 }) (ms := []) (slots := inv.callerSlots) found1 rfl
  obtain ⟨a', taken0, tail0⟩ := resolveCpiMetaInfos_cons_taken
    (m := { pubkeyPtr := memReadU64 mem inv.metasPtr, isWritable := mem (inv.metasPtr + 8) != 0,
            isSigner := mem (inv.metasPtr + 9) != 0 }) (slots := inv.callerSlots) found0 tail1
  refine ⟨b0, a', b', among, bKey, taken0, taken1, ?_⟩
  unfold resolveDefaultCpiInfos
  rw [hCond, metas]
  exact tail0

/-- Four-account aligned resolution without distinctness: what is taken for `m0` is from `a`, and for `m1..m3`
    from elements of `[a, b, c, d]` matching `b..d`'s pubkeys. A recorded program account is taken from its
    record. -/
theorem resolveDefaultCpiInfos_metas4_any (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (a b c d : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hInfos : inv.infos = a :: b :: c :: d :: rest)
    (hMLen : inv.metasLen = 4) (hMPtr : inv.metasPtr ≠ 0)
    (hM0 : memEq32 mem a.keyPtr (memReadU64 mem inv.metasPtr) = true)
    (hM1 : memEq32 mem b.keyPtr (memReadU64 mem (inv.metasPtr + 16)) = true)
    (hM2 : memEq32 mem c.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16)) = true)
    (hM3 : memEq32 mem d.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16 + 16)) = true) :
    ∃ b0 c0 d0 a' b' c' d',
      (b0 = a ∨ b0 = b) ∧
      (c0 = a ∨ c0 = b ∨ c0 = c) ∧
      (d0 = a ∨ d0 = b ∨ d0 = c ∨ d0 = d) ∧
      memEq32 mem b0.keyPtr b.keyPtr = true ∧
      memEq32 mem c0.keyPtr c.keyPtr = true ∧
      memEq32 mem d0.keyPtr d.keyPtr = true ∧
      inv.infos.find? (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16))) = some b0 ∧
      inv.infos.find? (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16))) = some c0 ∧
      cpiTakenFor mem inv.callerSlots (memReadU64 mem inv.metasPtr) a a' ∧
      cpiTakenFor mem inv.callerSlots (memReadU64 mem (inv.metasPtr + 16)) b0 b' ∧
      cpiTakenFor mem inv.callerSlots (memReadU64 mem (inv.metasPtr + 16 + 16)) c0 c' ∧
      cpiTakenFor mem inv.callerSlots (memReadU64 mem (inv.metasPtr + 16 + 16 + 16)) d0 d' ∧
      resolveDefaultCpiInfos mem inv = some [a', b', c', d'] := by
  have hFind : ∀ (xs : List CpiAccountInfo) (t : CpiAccountInfo) (pk : UInt64),
      t ∈ xs → memEq32 mem t.keyPtr pk = true →
      ∃ r, xs.find? (fun info => memEq32 mem info.keyPtr pk) = some r ∧
        r ∈ xs ∧ memEq32 mem r.keyPtr t.keyPtr = true := by
    intro xs t pk ht htpk
    induction xs with
    | nil => cases ht
    | cons x xs ih =>
      rw [List.find?_cons]
      cases hx : memEq32 mem x.keyPtr pk with
      | true =>
        exact ⟨x, rfl, List.mem_cons_self,
          memEq32_trans mem x.keyPtr pk t.keyPtr hx (memEq32_symm mem t.keyPtr pk htpk)⟩
      | false =>
        have ht' : t ∈ xs := by
          cases List.mem_cons.mp ht with
          | inl h =>
            subst h
            rw [htpk] at hx
            cases hx
          | inr h => exact h
        obtain ⟨r, hrF, hrM, hrEq⟩ := ih ht'
        exact ⟨r, hrF, List.mem_cons_of_mem x hrM, hrEq⟩
  obtain ⟨b0, hbFind, hbMem, hbEq⟩ := hFind [a, b] b (memReadU64 mem (inv.metasPtr + 16))
    (by simp) hM1
  obtain ⟨c0, hcFind, hcMem, hcEq⟩ := hFind [a, b, c] c (memReadU64 mem (inv.metasPtr + 16 + 16))
    (by simp) hM2
  obtain ⟨d0, hdFind, hdMem, hdEq⟩ := hFind [a, b, c, d] d (memReadU64 mem (inv.metasPtr + 16 + 16 + 16))
    (by simp) hM3
  have hFindPrefix : ∀ (p : CpiAccountInfo → Bool) (l1 l2 : List CpiAccountInfo) (r : CpiAccountInfo),
      l1.find? p = some r → (l1 ++ l2).find? p = some r := by
    intro p l1 l2 r h
    induction l1 with
    | nil => cases h
    | cons x xs ih =>
      rw [List.cons_append, List.find?_cons]
      rw [List.find?_cons] at h
      cases hx : p x with
      | true => simpa [hx] using h
      | false =>
        simp only [hx] at h
        exact ih h
  have hbFull : (a :: b :: c :: d :: rest).find?
      (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16))) = some b0 :=
    hFindPrefix _ [a, b] (c :: d :: rest) b0 hbFind
  have hcFull : (a :: b :: c :: d :: rest).find?
      (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16))) = some c0 :=
    hFindPrefix _ [a, b, c] (d :: rest) c0 hcFind
  have hdFull : (a :: b :: c :: d :: rest).find?
      (fun info => memEq32 mem info.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16 + 16))) = some d0 :=
    hFindPrefix _ [a, b, c, d] rest d0 hdFind
  have haFull : (a :: b :: c :: d :: rest).find?
      (fun info => memEq32 mem info.keyPtr (memReadU64 mem inv.metasPtr)) = some a := by
    rw [List.find?_cons, hM0]
  have hCond : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
    simp [hMLen, hMPtr]
  have metas : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat =
      [{ pubkeyPtr := memReadU64 mem inv.metasPtr, isWritable := mem (inv.metasPtr + 8) != 0,
         isSigner := mem (inv.metasPtr + 9) != 0 },
       { pubkeyPtr := memReadU64 mem (inv.metasPtr + 16), isWritable := mem (inv.metasPtr + 16 + 8) != 0,
         isSigner := mem (inv.metasPtr + 16 + 9) != 0 },
       { pubkeyPtr := memReadU64 mem (inv.metasPtr + 16 + 16),
         isWritable := mem (inv.metasPtr + 16 + 16 + 8) != 0, isSigner := mem (inv.metasPtr + 16 + 16 + 9) != 0 },
       { pubkeyPtr := memReadU64 mem (inv.metasPtr + 16 + 16 + 16),
         isWritable := mem (inv.metasPtr + 16 + 16 + 16 + 8) != 0,
         isSigner := mem (inv.metasPtr + 16 + 16 + 16 + 9) != 0 }] := by
    rw [hMLen]; rfl
  rw [← hInfos] at haFull hbFull hcFull hdFull
  obtain ⟨d', taken3, tail3⟩ := resolveCpiMetaInfos_cons_taken
    (m := { pubkeyPtr := memReadU64 mem (inv.metasPtr + 16 + 16 + 16),
            isWritable := mem (inv.metasPtr + 16 + 16 + 16 + 8) != 0,
            isSigner := mem (inv.metasPtr + 16 + 16 + 16 + 9) != 0 }) (ms := []) (slots := inv.callerSlots) hdFull rfl
  obtain ⟨c', taken2, tail2⟩ := resolveCpiMetaInfos_cons_taken
    (m := { pubkeyPtr := memReadU64 mem (inv.metasPtr + 16 + 16),
            isWritable := mem (inv.metasPtr + 16 + 16 + 8) != 0,
            isSigner := mem (inv.metasPtr + 16 + 16 + 9) != 0 }) (slots := inv.callerSlots) hcFull tail3
  obtain ⟨b', taken1, tail1⟩ := resolveCpiMetaInfos_cons_taken
    (m := { pubkeyPtr := memReadU64 mem (inv.metasPtr + 16), isWritable := mem (inv.metasPtr + 16 + 8) != 0,
            isSigner := mem (inv.metasPtr + 16 + 9) != 0 }) (slots := inv.callerSlots) hbFull tail2
  obtain ⟨a', taken0, tail0⟩ := resolveCpiMetaInfos_cons_taken
    (m := { pubkeyPtr := memReadU64 mem inv.metasPtr, isWritable := mem (inv.metasPtr + 8) != 0,
            isSigner := mem (inv.metasPtr + 9) != 0 }) (slots := inv.callerSlots) haFull tail1
  refine ⟨b0, c0, d0, a', b', c', d', by simpa using hbMem, by simpa using hcMem, by simpa using hdMem,
    hbEq, hcEq, hdEq, hbFull, hcFull, taken0, taken1, taken2, taken3, ?_⟩
  unfold resolveDefaultCpiInfos
  rw [hCond, metas]
  exact tail0

/-- **THEOREM (`defaultCpiHandler_splTransferChecked_ok`, A1/C9)**:
    General safety & exact state-transition theorem for SPL Token v1 `TransferChecked` (op 12)
    under `defaultCpiHandler`:
    Whenever `defaultCpiHandler mem inv = (0, mem')` on a `TransferChecked` invocation
    with `infos = [src, mint, dst, auth]` and `dataLen ≥ 10`:
    1. All real SPL Token v1 preconditions hold: callee-writable `src`/`dst`, callee-signer `auth`,
       Token-v1-owned `src`/`mint`/`dst`, `src.dataLen = 165`, `dst.dataLen = 165`, `mint.dataLen = 82`,
       `mint.is_initialized = 1`, `mint.decimals = dec`, `src.state = 1`, `dst.state = 1`,
       `src.mint = mint.key = dst.mint`, `src.isNative = dst.isNative`, authorized owner or delegate,
       and `srcBal ≥ amt`.
    2. For a distinct-account (`src.key ≠ dst.key`), non-native (`is_native = 0`), non-overlapping
       transfer:
       - `dstBal + amt < 2 ^ 64` (no overflow)
       - `memReadU64 mem' (src.dataPtr + 64) = srcBal - amt`
       - `memReadU64 mem' (dst.dataPtr + 64) = dstBal + amt`
       - Every byte outside `src.data[64..129)` and `dst.data[64..72)` is IDENTICAL to `mem`!
    3. For a self-transfer (`src.key = dst.key`): `mem' = mem` (balances & delegate untouched). -/
theorem defaultCpiHandler_splTransferChecked_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 10)
    (hOp : mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos mem inv = some (src :: mint :: dst :: auth :: rest))
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let dec := mem (inv.dataPtr + 9)
    cpiCalleeIsWritable mem inv 0 src = true ∧
    cpiCalleeIsWritable mem inv 2 dst = true ∧
    cpiCalleeIsSigner mem inv 3 auth = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧ mint.dataLen = 82 ∧
    mem (mint.dataPtr + 45) = 1 ∧ mem (mint.dataPtr + 44) = dec ∧
    mem (src.dataPtr + 108) = 1 ∧ mem (dst.dataPtr + 108) = 1 ∧
    memEq32 mem src.dataPtr mint.keyPtr = true ∧
    memEq32 mem src.dataPtr dst.dataPtr = true ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memEq32 mem src.keyPtr dst.keyPtr = true → mem' = mem) ∧
    (memEq32 mem src.keyPtr dst.keyPtr = false →
      memReadU32 mem (src.dataPtr + 109) = 0 →
      spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8 →
      (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64 →
      (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 →
      (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        mem' x = mem x) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
  have hLen10 : ¬ (inv.dataLen < 10) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  -- Unpack mint & execSplTransfer guards without `split` simp blowup
  by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr ||
      !(mint.dataLen == 82) ||
      mem (mint.dataPtr + 45) != 1 ||
      mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
      !memEq32 mem src.dataPtr mint.keyPtr) = true
  · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
  · simp only [hMintBad] at hOk
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hMintBad
    rcases hMintBad with ⟨⟨⟨⟨hMintOwn, hMintSz⟩, hMintInit⟩, hMintDec⟩, hSrcMint⟩
    have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by
      cases b with | false => exact absurd rfl hb | true => rfl
    have hMintOwnT : memEq32 mem mint.ownerPtr inv.progKeyPtr = true := hBoolT _ hMintOwn
    have hMintSzEq : mint.dataLen = 82 := beq_iff_eq.mp (hBoolT _ hMintSz)
    have hMintInitEq : mem (mint.dataPtr + 45) = 1 := Classical.byContradiction hMintInit
    have hMintDecEq : mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9) := Classical.byContradiction hMintDec
    have hSrcMintT : memEq32 mem src.dataPtr mint.keyPtr = true := hBoolT _ hSrcMint
    -- Now unpack execSplTransfer
    by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src &&
          cpiCalleeIsWritable mem inv 2 dst &&
          cpiCalleeIsSigner mem inv 3 auth &&
          memEq32 mem src.ownerPtr inv.progKeyPtr &&
          memEq32 mem dst.ownerPtr inv.progKeyPtr &&
          (src.dataLen == 165) &&
          (dst.dataLen == 165) &&
          (mem (src.dataPtr + 108) == 1) &&
          (mem (dst.dataPtr + 108) == 1) &&
          memEq32 mem src.dataPtr dst.dataPtr)) = true
    · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
    · simp only [hVABad] at hOk
      have hVA : (cpiCalleeIsWritable mem inv 0 src &&
          cpiCalleeIsWritable mem inv 2 dst &&
          cpiCalleeIsSigner mem inv 3 auth &&
          memEq32 mem src.ownerPtr inv.progKeyPtr &&
          memEq32 mem dst.ownerPtr inv.progKeyPtr &&
          (src.dataLen == 165) &&
          (dst.dataLen == 165) &&
          (mem (src.dataPtr + 108) == 1) &&
          (mem (dst.dataPtr + 108) == 1) &&
          memEq32 mem src.dataPtr dst.dataPtr) = true := by
        cases h : (cpiCalleeIsWritable mem inv 0 src &&
            cpiCalleeIsWritable mem inv 2 dst &&
            cpiCalleeIsSigner mem inv 3 auth &&
            memEq32 mem src.ownerPtr inv.progKeyPtr &&
            memEq32 mem dst.ownerPtr inv.progKeyPtr &&
            (src.dataLen == 165) &&
            (dst.dataLen == 165) &&
            (mem (src.dataPtr + 108) == 1) &&
            (mem (dst.dataPtr + 108) == 1) &&
            memEq32 mem src.dataPtr dst.dataPtr)
        · simp [h] at hVABad
        · rfl
      simp only [Bool.and_eq_true, beq_iff_eq] at hVA
      rcases hVA with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hW0, hW2⟩, hS3⟩, hSrcOwn⟩, hDstOwn⟩, hSrcSz⟩, hDstSz⟩, hSrcSt⟩, hDstSt⟩, hSrcDstMint⟩
      by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
      · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
      · simp only [hNatMis] at hOk
        by_cases hNoAuth : (!(if memReadU32 mem (src.dataPtr + 72) == 1 &&
            memEq32 mem (src.dataPtr + 76) auth.keyPtr then
            decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
            else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) = true
        · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
        · simp only [hNoAuth] at hOk
          by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
          · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
          · simp only [hLowBal, ↓reduceIte] at hOk
            have hBalLe : (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat :=
              UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hLowBal)
            refine ⟨hW0, hW2, hS3, hSrcOwn, hMintOwnT, hDstOwn, hSrcSz, hDstSz, hMintSzEq,
              hMintInitEq, hMintDecEq, hSrcSt, hDstSt, hSrcMintT, hSrcDstMint, hBalLe, ?_, ?_⟩
            · intro hSelf
              simp only [hSelf, ↓reduceIte] at hOk
              cases hOk; rfl
            · intro hNotSelf hNonNat hDisj hSrcNW hDstNW
              simp only [hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
              have hNatF : (memReadU32 mem (src.dataPtr + 109) != 0) = false := by
                rw [hNonNat]; rfl
              simp only [hNatF, Bool.false_eq_true, ↓reduceIte] at hOk
              let amt := memReadU64 mem (inv.dataPtr + 1)
              let srcAmt := memReadU64 mem (src.dataPtr + 64)
              let isOwner := memEq32 mem (src.dataPtr + 32) auth.keyPtr
              let delOpt := memReadU32 mem (src.dataPtr + 72)
              let delAmt := memReadU64 mem (src.dataPtr + 121)
              let isDel := delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (delAmt ≥ amt)
              let m0 := if isDel then
                  let newDel := delAmt - amt
                  let md := memWriteU64 mem (src.dataPtr + 121) newDel
                  if newDel == 0 then memWriteU32 md (src.dataPtr + 72) 0 else md
                else mem
              let m1 := memWriteU64 m0 (src.dataPtr + 64) (srcAmt - amt)
              by_cases hOv : memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64)
              · change (if memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64) then (1, mem)
                  else (0, memWriteU64 m1 (dst.dataPtr + 64) (memReadU64 m1 (dst.dataPtr + 64) + amt))) = (0, mem') at hOk
                simp only [hOv, ↓reduceIte] at hOk
                cases hOk
              · change (if memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64) then (1, mem)
                  else (0, memWriteU64 m1 (dst.dataPtr + 64) (memReadU64 m1 (dst.dataPtr + 64) + amt))) = (0, mem') at hOk
                simp only [hOv, ↓reduceIte] at hOk
                cases hOk
                have hNoOv : ¬ (memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64)) := hOv
                have hSrc64NW : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega
                have hSrc72NW : (src.dataPtr + 72).toNat + 4 ≤ 2 ^ 64 := by
                  have h8 : (8 : UInt64).toNat = 8 := rfl
                  have h72 : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by
                    rw [u64_add_assoc]
                    rfl
                  rw [h72, u64_add_toNat_noWrap (by rw [h8]
                                                    omega), h8]
                  omega
                have hSrc121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by
                  have h57 : (57 : UInt64).toNat = 57 := rfl
                  have h121 : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by
                    rw [u64_add_assoc]
                    rfl
                  rw [h121, u64_add_toNat_noWrap (by rw [h57]
                                                     omega), h57]
                  omega
                have hm0_out : ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → m0 x = mem x := by
                  intro x hx
                  dsimp only [m0]
                  split
                  · have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := by
                      intro hin
                      apply hx
                      unfold inSpan at hin ⊢
                      have h57 : (57 : UInt64).toNat = 57 := rfl
                      have h121 : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by
                        rw [u64_add_assoc]
                        rfl
                      rw [h121, u64_add_toNat_noWrap (by rw [h57]
                                                         omega), h57] at hin
                      have h8 : (8 : UInt64).toNat = 8 := rfl
                      have h65 : (65 : UInt64).toNat = 65 := rfl
                      rw [h8] at hin
                      rw [h65]
                      omega
                    have hx72 : ¬ inSpanNat (src.dataPtr + 72) 4 x := by
                      intro hin
                      apply hx
                      unfold inSpanNat at hin
                      unfold inSpan
                      have h8 : (8 : UInt64).toNat = 8 := rfl
                      have h72 : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by
                        rw [u64_add_assoc]
                        rfl
                      rw [h72, u64_add_toNat_noWrap (by rw [h8]
                                                        omega), h8] at hin
                      have h65 : (65 : UInt64).toNat = 65 := rfl
                      rw [h65]
                      omega
                    split
                    · rw [memWriteU32_outside _ _ x 0 hSrc72NW hx72,
                          memWriteU64_outside mem (src.dataPtr + 121) x _ hSrc121NW hx121]
                    · exact memWriteU64_outside mem (src.dataPtr + 121) x _ hSrc121NW hx121
                  · rfl
                have hDstEq : memReadU64 m1 (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) := by
                  have hSubDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 := by
                    unfold spansDisjoint at hDisj ⊢
                    have h8 : (8 : UInt64).toNat = 8 := rfl
                    have h65 : (65 : UInt64).toNat = 65 := rfl
                    rw [h8]; rw [h65, h8] at hDisj
                    rcases hDisj with h12 | h21
                    · left; omega
                    · right; omega
                  rw [memReadU64_writeU64_disjoint m0 (src.dataPtr + 64) (dst.dataPtr + 64) (srcAmt - amt)
                        hSrc64NW hDstNW hSubDisj]
                  let s0 : SvmState := { SvmState.empty with mem := m0 }
                  let sm : SvmState := { SvmState.empty with mem := mem }
                  exact readU64_eq_of_memEqRange (s1 := s0) (s2 := sm) hDstNW
                    (fun x hx => hm0_out x (not_inSpan_of_spansDisjoint hDisj hx))
                have hNoOvNat : (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 := by
                  rw [hDstEq] at hNoOv
                  exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hNoOv)
                have hSubDisj2 : spansDisjoint (dst.dataPtr + 64) 8 (src.dataPtr + 64) 8 := by
                  unfold spansDisjoint at hDisj ⊢
                  have h8 : (8 : UInt64).toNat = 8 := rfl
                  have h65 : (65 : UInt64).toNat = 65 := rfl
                  rw [h8]; rw [h65, h8] at hDisj
                  rcases hDisj with h12 | h21
                  · right; omega
                  · left; omega
                refine ⟨hNoOvNat, ?_, ?_, ?_⟩
                · rw [memReadU64_writeU64_disjoint m1 (dst.dataPtr + 64) (src.dataPtr + 64) _
                        hDstNW hSrc64NW hSubDisj2]
                  exact memReadU64_writeU64_same m0 (src.dataPtr + 64) (srcAmt - amt)
                · rw [memReadU64_writeU64_same m1 (dst.dataPtr + 64) _, hDstEq]
                · intro x hxSrc hxDst
                  have hxSrc8 : ¬ inSpan (src.dataPtr + 64) 8 x := by
                    intro hin; apply hxSrc; unfold inSpan at hin ⊢
                    have h8 : (8 : UInt64).toNat = 8 := rfl
                    have h65 : (65 : UInt64).toNat = 65 := rfl
                    rw [h8] at hin; rw [h65]; omega
                  rw [memWriteU64_outside m1 (dst.dataPtr + 64) x _ hDstNW hxDst]
                  dsimp only [m1]
                  rw [memWriteU64_outside m0 (src.dataPtr + 64) x _ hSrc64NW hxSrc8,
                      hm0_out x hxSrc]

/-- **THEOREM (`defaultCpiHandler_splTransferChecked_succeeds`, A1/C9 — Liveness)**:
    Converse liveness theorem for SPL Token v1 `TransferChecked` (op 12) under `defaultCpiHandler`:
    Whenever all SPL Token v1 checks hold for a non-native, owner-signed distinct-account transfer
    with `srcBal ≥ amt` and `dstBal + amt < 2 ^ 64`, `defaultCpiHandler mem inv` SUCCEEDS (`rc = 0`)
    with exact updated balances (`srcBal - amt`, `dstBal + amt`) and zero writes outside the two
    8-byte balance words! -/
theorem defaultCpiHandler_splTransferChecked_succeeds
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 10)
    (hOp : mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos mem inv = some (src :: mint :: dst :: auth :: rest))
    (hW0 : cpiCalleeIsWritable mem inv 0 src = true)
    (hW2 : cpiCalleeIsWritable mem inv 2 dst = true)
    (hS3 : cpiCalleeIsSigner mem inv 3 auth = true)
    (hSrcOwn : memEq32 mem src.ownerPtr inv.progKeyPtr = true)
    (hMintOwn : memEq32 mem mint.ownerPtr inv.progKeyPtr = true)
    (hDstOwn : memEq32 mem dst.ownerPtr inv.progKeyPtr = true)
    (hSrcSz : src.dataLen = 165) (hDstSz : dst.dataLen = 165) (hMintSz : mint.dataLen = 82)
    (hMintInit : mem (mint.dataPtr + 45) = 1)
    (hMintDec : mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9))
    (hSrcSt : mem (src.dataPtr + 108) = 1) (hDstSt : mem (dst.dataPtr + 108) = 1)
    (hSrcMint : memEq32 mem src.dataPtr mint.keyPtr = true)
    (hSrcDstMint : memEq32 mem src.dataPtr dst.dataPtr = true)
    (hSrcNonNat : memReadU32 mem (src.dataPtr + 109) = 0)
    (hDstNonNat : memReadU32 mem (dst.dataPtr + 109) = 0)
    (hAuthOwner : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true)
    (noMatchingDelegate : (memReadU32 mem (src.dataPtr + 72) == 1 &&
      memEq32 mem (src.dataPtr + 76) auth.keyPtr) = false)
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8)
    (hSrcNW : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hDstNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hBal : (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat)
    (hNoOv : (memReadU64 mem (dst.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let mem' := memWriteU64 (memWriteU64 mem (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt))
                  (dst.dataPtr + 64) (memReadU64 mem (dst.dataPtr + 64) + amt)
    defaultCpiHandler mem inv = (0, mem') ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
  have hLen10 : ¬ (inv.dataLen < 10) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  have hNotLtBal : ¬ (memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)) :=
    fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega
  have hDstRead : memReadU64 (memWriteU64 mem (src.dataPtr + 64)
      (memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1))) (dst.dataPtr + 64) =
      memReadU64 mem (dst.dataPtr + 64) :=
    memReadU64_writeU64_disjoint mem (src.dataPtr + 64) (dst.dataPtr + 64) _ hSrcNW hDstNW hDisj
  have hNotOv : ¬ (memReadU64 mem (dst.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1) <
      memReadU64 mem (dst.dataPtr + 64)) := by
    intro hlt
    have hge := (u64_add_ge_self_iff (memReadU64 mem (dst.dataPtr + 64)) (memReadU64 mem (inv.dataPtr + 1))).mpr hNoOv
    exact UInt64.not_lt.mpr hge hlt
  refine ⟨?_, ?_, ?_⟩
  · unfold defaultCpiHandler
    simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hResolved, hW0, hW2, hS3, hSrcOwn, hMintOwn,
      hDstOwn, hSrcSz, hDstSz, hMintSz, hMintInit, hMintDec, hSrcSt, hDstSt, hSrcMint, hSrcDstMint,
      hSrcNonNat, hDstNonNat, hAuthOwner, noMatchingDelegate, hNotSelf, hNotLtBal, hDstRead, hNotOv,
      Bool.false_eq_true, Bool.not_true, Bool.false_and, Bool.and_true, Bool.false_or,
      bne_self_eq_false, beq_self_eq_true, ↓reduceIte,
      show ((12 : UInt8) == 3) = false by decide]
  · rw [memReadU64_writeU64_disjoint _ (dst.dataPtr + 64) (src.dataPtr + 64) _
          hDstNW hSrcNW (spansDisjoint_symm hDisj),
        memReadU64_writeU64_same]
  · exact memReadU64_writeU64_same _ (dst.dataPtr + 64) _

/-- **THEOREM (`defaultCpiHandler_systemTransfer_ok`, A1/C9)**:
    General safety & lamport-conservation theorem for `SystemProgram::Transfer` (op 2)
    under `defaultCpiHandler`. -/
theorem defaultCpiHandler_systemTransfer_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv)
    (hLen : inv.dataLen ≥ 12)
    (hOp : memReadU32 mem inv.dataPtr = 2)
    (hResolved : resolveDefaultCpiInfos mem inv = some (src :: dst :: rest))
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 4)
    cpiCalleeIsSigner mem inv 0 src = true ∧
    cpiCalleeIsWritable mem inv 0 src = true ∧
    cpiCalleeIsWritable mem inv 1 dst = true ∧
    src.dataLen = 0 ∧
    (amt ≠ 0 → memIsZero32 mem src.ownerPtr = true) ∧
    amt.toNat ≤ (memReadU64 mem src.lamportsPtr).toNat ∧
    (spansDisjoint src.lamportsPtr 8 dst.lamportsPtr 8 →
      src.lamportsPtr.toNat + 8 ≤ 2 ^ 64 →
      dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64 →
      (memReadU64 mem dst.lamportsPtr).toNat + amt.toNat < 2 ^ 64 ∧
      memReadU64 mem' src.lamportsPtr = memReadU64 mem src.lamportsPtr - amt ∧
      memReadU64 mem' dst.lamportsPtr = memReadU64 mem dst.lamportsPtr + amt ∧
      ∀ x : UInt64, ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x →
        mem' x = mem x) := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  have hLen4 : ¬ (inv.dataLen < 4) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (4 : UInt64).toNat = 4 := rfl; have : (12 : UInt64).toNat = 12 := rfl; omega
  have hLen12 : ¬ (inv.dataLen < 12) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hSys, hLen4, hLen12, hOp, hResolved, ↓reduceIte, beq_self_eq_true] at hOk
  split at hOk
  · cases hOk
  · rename_i hPre
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hPre
    rcases hPre with ⟨⟨⟨⟨hS0, hW0⟩, hW1⟩, hDlen⟩, hOwn⟩
    split at hOk
    · cases hOk
    · rename_i hBalGe
      split at hOk
      · cases hOk
      · rename_i hNoOv
        cases hOk
        have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by cases b <;> simp_all
        have owned : memReadU64 mem (inv.dataPtr + 4) ≠ 0 → memIsZero32 mem src.ownerPtr = true := by
          intro ne
          cases h : memIsZero32 mem src.ownerPtr
          · exact absurd (by rw [Bool.and_eq_true, bne_iff_ne, h]; exact ⟨ne, rfl⟩) hOwn
          · rfl
        refine ⟨hBoolT _ hS0, hBoolT _ hW0, hBoolT _ hW1, Classical.byContradiction hDlen,
          owned, UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hBalGe), ?_⟩
        intro hDisj hSrcNW hDstNW
        have hDstEq : memReadU64 (memWriteU64 mem src.lamportsPtr
            (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr =
            memReadU64 mem dst.lamportsPtr :=
          memReadU64_writeU64_disjoint mem src.lamportsPtr dst.lamportsPtr _ hSrcNW hDstNW hDisj
        rw [hDstEq] at hNoOv
        refine ⟨(u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hNoOv), ?_, ?_, ?_⟩
        · rw [memReadU64_writeU64_disjoint _ dst.lamportsPtr src.lamportsPtr _
                hDstNW hSrcNW (spansDisjoint_symm hDisj),
              memReadU64_writeU64_same]
        · rw [memReadU64_writeU64_same, hDstEq]
        · intro x hxS hxD
          rw [memWriteU64_outside _ dst.lamportsPtr x _ hDstNW hxD,
              memWriteU64_outside mem src.lamportsPtr x _ hSrcNW hxS]

/-- **THEOREM (`defaultCpiHandler_systemTransfer_succeeds`, A1/C9 — Liveness)**:
    Converse liveness theorem for `SystemProgram::Transfer` under `defaultCpiHandler`. -/
theorem defaultCpiHandler_systemTransfer_succeeds
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv)
    (hLen : inv.dataLen ≥ 12)
    (hOp : memReadU32 mem inv.dataPtr = 2)
    (hResolved : resolveDefaultCpiInfos mem inv = some (src :: dst :: rest))
    (hS0 : cpiCalleeIsSigner mem inv 0 src = true)
    (hW0 : cpiCalleeIsWritable mem inv 0 src = true)
    (hW1 : cpiCalleeIsWritable mem inv 1 dst = true)
    (hDlen : src.dataLen = 0)
    (hOwn : memIsZero32 mem src.ownerPtr = true)
    (hDisj : spansDisjoint src.lamportsPtr 8 dst.lamportsPtr 8)
    (hSrcNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDstNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hBal : (memReadU64 mem (inv.dataPtr + 4)).toNat ≤ (memReadU64 mem src.lamportsPtr).toNat)
    (hNoOv : (memReadU64 mem dst.lamportsPtr).toNat + (memReadU64 mem (inv.dataPtr + 4)).toNat < 2 ^ 64) :
    let amt := memReadU64 mem (inv.dataPtr + 4)
    let mem' := memWriteU64 (memWriteU64 mem src.lamportsPtr (memReadU64 mem src.lamportsPtr - amt))
                  dst.lamportsPtr (memReadU64 mem dst.lamportsPtr + amt)
    defaultCpiHandler mem inv = (0, mem') := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  have hLen4 : ¬ (inv.dataLen < 4) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (4 : UInt64).toNat = 4 := rfl; have : (12 : UInt64).toNat = 12 := rfl; omega
  have hLen12 : ¬ (inv.dataLen < 12) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  have hNotLtBal : ¬ (memReadU64 mem src.lamportsPtr < memReadU64 mem (inv.dataPtr + 4)) :=
    fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega
  have hDstEq : memReadU64 (memWriteU64 mem src.lamportsPtr
      (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr =
      memReadU64 mem dst.lamportsPtr :=
    memReadU64_writeU64_disjoint mem src.lamportsPtr dst.lamportsPtr _ hSrcNW hDstNW hDisj
  have hNotOv : ¬ (memReadU64 mem dst.lamportsPtr + memReadU64 mem (inv.dataPtr + 4) <
      memReadU64 mem dst.lamportsPtr) := by
    intro hlt
    exact UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr hNoOv) hlt
  unfold defaultCpiHandler
  simp only [hSys, hLen4, hLen12, hOp, hResolved, hS0, hW0, hW1, hDlen, hOwn, hNotLtBal, hDstEq, hNotOv,
    Bool.not_true, Bool.false_or, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true, ↓reduceIte]

/-- **THEOREM (`defaultCpiHandler_systemAllocate_ok`, A1/C9)**:
    General safety & frame theorem for `SystemProgram::Allocate` (op 8) under `defaultCpiHandler`. -/
theorem defaultCpiHandler_systemAllocate_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv)
    (hLen : inv.dataLen ≥ 12)
    (hOp : memReadU32 mem inv.dataPtr = 8)
    (hResolved : resolveDefaultCpiInfos mem inv = some (acc :: rest))
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let space := memReadU64 mem (inv.dataPtr + 4)
    cpiCalleeIsSigner mem inv 0 acc = true ∧
    cpiCalleeIsWritable mem inv 0 acc = true ∧
    acc.dataLen = 0 ∧
    memIsZero32 mem acc.ownerPtr = true ∧
    space ≤ MAX_PERMITTED_DATA_INCREASE ∧
    inv.txDataAllocated.toNat + space.toNat ≤ MAX_TX_DATA_ALLOC.toNat ∧
    (∀ x, inSpanNat acc.dataPtr space.toNat x → mem' x = 0) := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  have hLen4 : ¬ (inv.dataLen < 4) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (4 : UInt64).toNat = 4 := rfl; have : (12 : UInt64).toNat = 12 := rfl; omega
  have hLen12 : ¬ (inv.dataLen < 12) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hSys, hLen4, hLen12, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide] at hOk
  split at hOk
  · cases hOk
  · rename_i hPre
    cases hOk
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq, not_or] at hPre
    rcases hPre with ⟨⟨⟨⟨⟨⟨hS0, hW0⟩, hDlen⟩, hOwn⟩, hSpLe⟩, hNoOv⟩, hTxLe⟩
    have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by cases b <;> simp_all
    have hNoOvNat := (u64_add_ge_self_iff inv.txDataAllocated (memReadU64 mem (inv.dataPtr + 4))).mp
      (UInt64.not_lt.mp hNoOv)
    have hTxNat : (inv.txDataAllocated + memReadU64 mem (inv.dataPtr + 4)).toNat ≤ MAX_TX_DATA_ALLOC.toNat :=
      UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hTxLe)
    rw [u64_add_toNat_noWrap hNoOvNat] at hTxNat
    exact ⟨hBoolT _ hS0, hBoolT _ hW0,
      Classical.byContradiction hDlen, hBoolT _ hOwn,
      UInt64.not_lt.mp hSpLe, hTxNat,
      fun x hx => memZeroBytes_inside _ acc.dataPtr x _ hx⟩

/-- **THEOREM (`defaultCpiHandler_systemAssign_ok`, A1/C9)**:
    General safety & frame theorem for `SystemProgram::Assign` (op 1) under `defaultCpiHandler`:
    either no-op (`acc.owner == newOwner` and `mem' = mem`), or signer+writable+System-owned+zeroed
    and ONLY `[acc.ownerPtr, acc.ownerPtr + 32)` changes! -/
theorem defaultCpiHandler_systemAssign_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv)
    (hLen : inv.dataLen ≥ 36)
    (hOp : memReadU32 mem inv.dataPtr = 1)
    (hResolved : resolveDefaultCpiInfos mem inv = some (acc :: rest))
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = true ∧ mem' = mem) ∨
    (cpiCalleeIsSigner mem inv 0 acc = true ∧
     cpiCalleeIsWritable mem inv 0 acc = true ∧
     memIsZero32 mem acc.ownerPtr = true ∧
     memAllZero mem acc.dataPtr acc.dataLen.toNat = true ∧
     acc.ownerPtr.toNat + 32 ≤ 2 ^ 64 →
     ∀ x, ¬ inSpanNat acc.ownerPtr 32 x → mem' x = mem x) := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  have hLen4 : ¬ (inv.dataLen < 4) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (4 : UInt64).toNat = 4 := rfl; have : (36 : UInt64).toNat = 36 := rfl; omega
  have hLen36 : ¬ (inv.dataLen < 36) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hSys, hLen4, hLen36, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((1 : UInt32) == 2) = false by decide,
    show ((1 : UInt32) == 8) = false by decide,
    show ((1 : UInt32) == 1) = true by decide] at hOk
  split at hOk
  · rename_i hSame; cases hOk; exact Or.inl ⟨hSame, rfl⟩
  · split at hOk
    · cases hOk
    · cases hOk
      exact Or.inr (fun ⟨_, _, _, _, hNW⟩ x hx => memCopyBytes_outside mem acc.ownerPtr (inv.dataPtr + 4) x 32 hNW hx)

private theorem memCopyBytes_inside_offset (mem : UInt64 → UInt8) (dst src : UInt64) (len i : Nat)
    (hi : i < len) (hdst : dst.toNat + len ≤ 2 ^ 64) :
    memCopyBytes mem dst src len (dst + UInt64.ofNat i) = mem (src + UInt64.ofNat i) := by
  unfold memCopyBytes
  have hiLt64 : i < 2 ^ 64 := by omega
  have hAdd : (dst + UInt64.ofNat i).toNat = dst.toNat + i :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hDiff : dst + UInt64.ofNat i - dst = UInt64.ofNat i := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), hAdd, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hiLt64]
    omega
  rw [hDiff]
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hiLt64, hi]

private theorem memReadU32_zero_of_bytes (mem : UInt64 → UInt8) (p : UInt64)
    (h0 : mem p = 0) (h1 : mem (p + 1) = 0) (h2 : mem (p + 2) = 0) (h3 : mem (p + 3) = 0) :
    memReadU32 mem p = 0 := by
  unfold memReadU32
  rw [h0, h1, h2, h3]
  decide

private theorem memReadU32_eq_of_eqRange (m1 m2 : UInt64 → UInt8) (p : UInt64)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (h : ∀ x, inSpanNat p 4 x → m1 x = m2 x) :
    memReadU32 m1 p = memReadU32 m2 p := by
  have hc : ∀ c : UInt64, c.toNat < 4 → m1 (p + c) = m2 (p + c) := fun c hc =>
    h (p + c) (by
      unfold inSpanNat
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  have h0 : m1 p = m2 p := h p (by
    unfold inSpanNat
    omega)
  unfold memReadU32
  rw [h0, hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)]

private theorem memReadU32_writeU32_one_same (mem : UInt64 → UInt8) (p : UInt64)
    (hp : p.toNat + 4 ≤ 2 ^ 64) :
    memReadU32 (memWriteU32 mem p 1) p = 1 := by
  have hne : ∀ a b : UInt64, a.toNat < 4 → b.toNat < 4 → a ≠ b → p + a ≠ p + b := by
    intro a b ha hb hab h
    have h1 := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at h1
    exact hab (UInt64.toNat_inj.mp (by omega))
  have h01 : p ≠ p + 1 := by simp
  have h02 : p ≠ p + 2 := by simp
  have h03 : p ≠ p + 3 := by simp
  have h12 : p + 1 ≠ p + 2 := hne 1 2 (by decide) (by decide) (by decide)
  have h13 : p + 1 ≠ p + 3 := hne 1 3 (by decide) (by decide) (by decide)
  have h23 : p + 2 ≠ p + 3 := hne 2 3 (by decide) (by decide) (by decide)
  unfold memReadU32 memWriteU32 memWriteU8
  simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, h01, h02, h03, h12, h13, h23]
  decide

private theorem memReadU64_eq_of_eqRange (m1 m2 : UInt64 → UInt8) (p : UInt64)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (h : ∀ x, inSpan p 8 x → m1 x = m2 x) :
    memReadU64 m1 p = memReadU64 m2 p := by
  have hc : ∀ c : UInt64, c.toNat < 8 → m1 (p + c) = m2 (p + c) := fun c hc =>
    h (p + c) (by unfold inSpan; have h8 : (8 : UInt64).toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega), h8]; omega)
  have h0 : m1 p = m2 p := h p (by unfold inSpan; have h8 : (8 : UInt64).toNat = 8 := rfl; omega)
  have h41 : p + 4 + 1 = p + 5 := u64_add_assoc p 4 1
  have h42 : p + 4 + 2 = p + 6 := u64_add_assoc p 4 2
  have h43 : p + 4 + 3 = p + 7 := u64_add_assoc p 4 3
  unfold memReadU64 memReadU32
  rw [h41, h42, h43, h0, hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
      hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide)]

/-- **THEOREM (`defaultCpiHandler_splInitializeAccount3_ok`, A1/C9)**:
    General safety, exact initialization, dirty-buffer zeroing, and frame theorem for
    SPL Token v1 `InitializeAccount3` (op 18) under `defaultCpiHandler`:
    Whenever `defaultCpiHandler mem inv = (0, mem')` on an `InitializeAccount3` invocation
    with `infos = [acc, mint]` and `dataLen ≥ 33`:
    1. All real SPL Token v1 preconditions hold: callee-writable `acc`, Token-v1-owned `acc`,
       `acc.dataLen = 165`, `acc.state = 0` (uninitialized), when `mint.key ≠ NATIVE_MINT`
       Token-v1-owned `mint` with `mint.dataLen = 82` and `mint.is_initialized = 1`, and when
       `mint.key = NATIVE_MINT` `acc.lamports ≥ rentExemptMinBalance inv.rent 165`.
    2. `mem' (acc.dataPtr + 108) = 1` (`state := Initialized`).
    3. Assuming `acc.dataPtr + 165 ≤ 2^64`:
       - `amount` at `+64` is `acc.lamports - rentExemptMinBalance inv.rent 165` when `mint.key = NATIVE_MINT`,
         and `0` otherwise,
       - `delegate_option` at `+72` is `0`, when `mint.key = NATIVE_MINT`, `is_native` at `+109..121`
         is `Some(rentExemptMinBalance inv.rent 165)` and bytes `[72..108)` and `[121..165)` are `0`,
         otherwise `is_native` at `+109` is `0` and EVERY byte in `[acc.dataPtr + 72, acc.dataPtr + 165)`
         except `+108` is `0` (zeroing dirty buffers so no stale delegate / native / close_authority survives!),
       - `mint` bytes `[0..32)` equal `mem[mint.keyPtr + i]` (for every `i < 32`),
       - `owner` bytes `[32..64)` equal `mem[inv.dataPtr + 1 + i]` (whenever `acc.data[0..32)` is
         disjoint from `inv.data[1..33)`),
       - EVERY byte outside `[acc.dataPtr, acc.dataPtr + 165)` is IDENTICAL to `mem`! -/
theorem defaultCpiHandler_splInitializeAccount3_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 33)
    (hOp : mem inv.dataPtr = 18)
    (hResolved : resolveDefaultCpiInfos mem inv = some (acc :: mint :: rest))
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    cpiCalleeIsWritable mem inv 0 acc = true ∧
    memEq32 mem acc.ownerPtr inv.progKeyPtr = true ∧
    acc.dataLen = 165 ∧
    mem (acc.dataPtr + 108) = 0 ∧
    (isNativeMintKey mem mint.keyPtr = false →
      memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
      mint.dataLen = 82 ∧
      mem (mint.dataPtr + 45) = 1) ∧
    mem' (acc.dataPtr + 108) = 1 ∧
    (isNativeMintKey mem mint.keyPtr = true →
      rentExemptMinBalance inv.rent 165 ≤ (memReadU64 mem acc.lamportsPtr).toNat) ∧
    (acc.dataPtr.toNat + 165 ≤ 2 ^ 64 →
      let isNative := isNativeMintKey mem mint.keyPtr
      let reserveNat := rentExemptMinBalance inv.rent 165
      let reserveU64 := UInt64.ofNat reserveNat
      let accLam := memReadU64 mem acc.lamportsPtr
      memReadU64 mem' (acc.dataPtr + 64) = (if isNative then accLam - reserveU64 else 0) ∧
      memReadU32 mem' (acc.dataPtr + 72) = 0 ∧
      (isNative = false →
        memReadU32 mem' (acc.dataPtr + 109) = 0 ∧
        ∀ x, inSpanNat (acc.dataPtr + 72) 93 x → x ≠ acc.dataPtr + 108 → mem' x = 0) ∧
      (isNative = true →
        reserveNat ≤ accLam.toNat ∧
        memReadU32 mem' (acc.dataPtr + 109) = 1 ∧
        memReadU64 mem' (acc.dataPtr + 113) = reserveU64 ∧
        ∀ x, inSpanNat (acc.dataPtr + 72) 93 x →
          ¬ inSpanNat (acc.dataPtr + 108) 13 x → mem' x = 0) ∧
      (∀ i : Nat, i < 32 → mem' (acc.dataPtr + UInt64.ofNat i) = mem (mint.keyPtr + UInt64.ofNat i)) ∧
      (spansDisjoint acc.dataPtr 32 (inv.dataPtr + 1) 32 →
        (inv.dataPtr + 1).toNat + 32 ≤ 2 ^ 64 →
        ∀ i : Nat, i < 32 →
          mem' (acc.dataPtr + 32 + UInt64.ofNat i) = mem (inv.dataPtr + 1 + UInt64.ofNat i)) ∧
      (∀ x, ¬ inSpanNat acc.dataPtr 165 x → mem' x = mem x)) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (33 : UInt64).toNat = 33 := rfl; omega
  have hLen33 : ¬ (inv.dataLen < 33) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen33, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((18 : UInt8) == 3) = false by decide,
    show ((18 : UInt8) == 12) = false by decide,
    show ((18 : UInt8) == 7) = false by decide,
    show ((18 : UInt8) == 8) = false by decide,
    show ((18 : UInt8) == 6) = false by decide,
    show ((18 : UInt8) == 18) = true by decide] at hOk
  by_cases hBad : (!cpiCalleeIsWritable mem inv 0 acc ||
      !memEq32 mem acc.ownerPtr inv.progKeyPtr ||
      !(acc.dataLen == 165) ||
      mem (acc.dataPtr + 108) != 0 ||
      (!isNativeMintKey mem mint.keyPtr &&
        (!memEq32 mem mint.ownerPtr inv.progKeyPtr ||
         !(mint.dataLen == 82) ||
         mem (mint.dataPtr + 45) != 1)) ||
      decide ((memReadU64 mem acc.lamportsPtr).toNat < rentExemptMinBalance inv.rent 165) ||
      !memAllZero mem (acc.dataPtr + 64) 101) = true
  · simp only [hBad, ↓reduceIte] at hOk; cases hOk
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      not_or, not_and] at hBad
    rcases hBad with ⟨⟨⟨⟨⟨⟨hW0, hAccOwn⟩, hAccSz⟩, hAccSt⟩, hMintOk⟩, hRentOk⟩, _⟩
    have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by
      cases b with | false => exact absurd rfl hb | true => rfl
    have hW0T : cpiCalleeIsWritable mem inv 0 acc = true := hBoolT _ hW0
    have hAccOwnT : memEq32 mem acc.ownerPtr inv.progKeyPtr = true := hBoolT _ hAccOwn
    have hAccSzEq : acc.dataLen = 165 := beq_iff_eq.mp (hBoolT _ hAccSz)
    have hAccStEq : mem (acc.dataPtr + 108) = 0 := Classical.byContradiction hAccSt
    have hNonNatChecks : isNativeMintKey mem mint.keyPtr = false →
        memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
        mint.dataLen = 82 ∧
        mem (mint.dataPtr + 45) = 1 := by
      intro hF
      have hRest := hMintOk (by simp [hF])
      rcases hRest with ⟨⟨hMO, hMSz⟩, hMI⟩
      exact ⟨hBoolT _ hMO, beq_iff_eq.mp (hBoolT _ hMSz), Classical.byContradiction hMI⟩
    have hRentGe : isNativeMintKey mem mint.keyPtr = true →
        rentExemptMinBalance inv.rent 165 ≤ (memReadU64 mem acc.lamportsPtr).toNat :=
      fun _ => Nat.le_of_not_lt hRentOk
    refine ⟨hW0T, hAccOwnT, hAccSzEq, hAccStEq, hNonNatChecks, ?_, hRentGe, ?_⟩
    · unfold memWriteU8; simp
    · intro hNW
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h64 : (64 : UInt64).toNat = 64 := rfl
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have h108 : (108 : UInt64).toNat = 108 := rfl
      have h109 : (109 : UInt64).toNat = 109 := rfl
      have h113 : (113 : UInt64).toNat = 113 := rfl
      have h32NW : (acc.dataPtr + 32).toNat = acc.dataPtr.toNat + 32 := by rw [u64_add_toNat_noWrap (by omega), h32]
      have h64NW : (acc.dataPtr + 64).toNat = acc.dataPtr.toNat + 64 := by rw [u64_add_toNat_noWrap (by omega), h64]
      have h72NW : (acc.dataPtr + 72).toNat = acc.dataPtr.toNat + 72 := by rw [u64_add_toNat_noWrap (by omega), h72]
      have h108NW : (acc.dataPtr + 108).toNat = acc.dataPtr.toNat + 108 := by rw [u64_add_toNat_noWrap (by omega), h108]
      have h109NW : (acc.dataPtr + 109).toNat = acc.dataPtr.toNat + 109 := by rw [u64_add_toNat_noWrap (by omega), h109]
      have h113NW : (acc.dataPtr + 113).toNat = acc.dataPtr.toNat + 113 := by rw [u64_add_toNat_noWrap (by omega), h113]
      let isNative := isNativeMintKey mem mint.keyPtr
      let reserveNat := rentExemptMinBalance inv.rent 165
      let reserveU64 := UInt64.ofNat reserveNat
      let accLam := memReadU64 mem acc.lamportsPtr
      let initAmt := if isNative then accLam - reserveU64 else 0
      let m1 := memCopyBytes mem acc.dataPtr mint.keyPtr 32
      let m2 := memCopyBytes m1 (acc.dataPtr + 32) (inv.dataPtr + 1) 32
      let m3 := memWriteU64 m2 (acc.dataPtr + 64) initAmt
      let m4 := memZeroBytes m3 (acc.dataPtr + 72) 93
      let m5 :=
        if isNative then
          memWriteU64 (memWriteU32 m4 (acc.dataPtr + 109) 1) (acc.dataPtr + 113) reserveU64
        else m4
      let m6 := memWriteU8 m5 (acc.dataPtr + 108) 1
      have hm5_outside109 : ∀ x, ¬ inSpanNat (acc.dataPtr + 109) 12 x → m5 x = m4 x := by
        intro x hx
        by_cases hN : isNative = true
        · simp only [m5, hN, ↓reduceIte]
          rw [memWriteU64_outside _ (acc.dataPtr + 113) x reserveU64 (by omega)
                (by
                  intro hin
                  apply hx
                  unfold inSpan at hin
                  unfold inSpanNat
                  have : (8 : UInt64).toNat = 8 := rfl
                  omega),
              memWriteU32_outside m4 (acc.dataPtr + 109) x 1 (by omega)
                (by
                  intro hin
                  apply hx
                  unfold inSpanNat at hin ⊢
                  omega)]
        · have hNf : isNative = false := Bool.eq_false_iff.mpr hN
          simp [m5, hNf]
      have hm6_outside108 : ∀ x, ¬ inSpanNat (acc.dataPtr + 108) 13 x → m6 x = m4 x := by
        intro x hx
        have hne108 : x ≠ acc.dataPtr + 108 := fun h => by
          subst h
          apply hx
          unfold inSpanNat
          omega
        unfold m6 memWriteU8
        simp only [beq_iff_eq, hne108, ↓reduceIte]
        exact hm5_outside109 x (by
          intro hin
          apply hx
          unfold inSpanNat at hin ⊢
          omega)
      have hm6_before72 : ∀ x, x.toNat < acc.dataPtr.toNat + 72 → m6 x = m3 x := by
        intro x hx
        rw [hm6_outside108 x (by
          intro hin
          unfold inSpanNat at hin
          omega)]
        exact memZeroBytes_outside m3 (acc.dataPtr + 72) x 93 (by omega)
          (by
            intro hin
            unfold inSpanNat at hin
            omega)
      have hm6_zero_out108 : ∀ x, inSpanNat (acc.dataPtr + 72) 93 x →
          ¬ inSpanNat (acc.dataPtr + 108) 13 x → m6 x = 0 := by
        intro x hx hOut
        rw [hm6_outside108 x hOut]
        exact memZeroBytes_inside m3 (acc.dataPtr + 72) x 93 hx
      have hOff72 : ∀ c : UInt64, c.toNat ≤ 3 →
          inSpanNat (acc.dataPtr + 72) 93 (acc.dataPtr + 72 + c) ∧
          ¬ inSpanNat (acc.dataPtr + 108) 13 (acc.dataPtr + 72 + c) := by
        intro c hc
        have hAdd : (acc.dataPtr + 72 + c).toNat = acc.dataPtr.toNat + 72 + c.toNat := by
          rw [u64_add_toNat_noWrap (by omega), h72NW]
        unfold inSpanNat
        omega
      have hOff109 : ∀ c : UInt64, c.toNat ≤ 3 →
          inSpanNat (acc.dataPtr + 72) 93 (acc.dataPtr + 109 + c) ∧
          acc.dataPtr + 109 + c ≠ acc.dataPtr + 108 := by
        intro c hc
        have hAdd : (acc.dataPtr + 109 + c).toNat = acc.dataPtr.toNat + 109 + c.toNat := by
          rw [u64_add_toNat_noWrap (by omega), h109NW]
        refine ⟨by unfold inSpanNat
                   omega, fun h => ?_⟩
        have := congrArg UInt64.toNat h
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- memReadU64 m6 (acc.dataPtr + 64)
        show memReadU64 m6 (acc.dataPtr + 64) = if isNative then accLam - reserveU64 else 0
        rw [memReadU64_eq_of_eqRange m6 m3 (acc.dataPtr + 64) (by omega) fun x hx =>
              hm6_before72 x (by
                unfold inSpan at hx
                have : (8 : UInt64).toNat = 8 := rfl
                omega)]
        exact memReadU64_writeU64_same m2 (acc.dataPtr + 64) initAmt
      · -- memReadU32 m6 (acc.dataPtr + 72) = 0
        show memReadU32 m6 (acc.dataPtr + 72) = 0
        have h72_0 : acc.dataPtr + 72 = acc.dataPtr + 72 + 0 := (u64_add_0 _).symm
        exact memReadU32_zero_of_bytes m6 (acc.dataPtr + 72)
          (h72_0 ▸ hm6_zero_out108 _ (hOff72 0 (by decide)).1 (hOff72 0 (by decide)).2)
          (hm6_zero_out108 _ (hOff72 1 (by decide)).1 (hOff72 1 (by decide)).2)
          (hm6_zero_out108 _ (hOff72 2 (by decide)).1 (hOff72 2 (by decide)).2)
          (hm6_zero_out108 _ (hOff72 3 (by decide)).1 (hOff72 3 (by decide)).2)
      · -- non-native branch
        intro hNf
        have hm6_nonNative_zero : ∀ x, inSpanNat (acc.dataPtr + 72) 93 x →
            x ≠ acc.dataPtr + 108 → m6 x = 0 := by
          intro x hx hne
          dsimp only [m6, m5, isNative]
          simp only [memWriteU8, beq_iff_eq, hne, ↓reduceIte, hNf, Bool.false_eq_true]
          exact memZeroBytes_inside m3 (acc.dataPtr + 72) x 93 hx
        refine ⟨?_, hm6_nonNative_zero⟩
        show memReadU32 m6 (acc.dataPtr + 109) = 0
        have h109_0 : acc.dataPtr + 109 = acc.dataPtr + 109 + 0 := (u64_add_0 _).symm
        exact memReadU32_zero_of_bytes m6 (acc.dataPtr + 109)
          (h109_0 ▸ hm6_nonNative_zero _ (hOff109 0 (by decide)).1 (hOff109 0 (by decide)).2)
          (hm6_nonNative_zero _ (hOff109 1 (by decide)).1 (hOff109 1 (by decide)).2)
          (hm6_nonNative_zero _ (hOff109 2 (by decide)).1 (hOff109 2 (by decide)).2)
          (hm6_nonNative_zero _ (hOff109 3 (by decide)).1 (hOff109 3 (by decide)).2)
      · -- native branch
        intro hNt
        refine ⟨hRentGe hNt, ?_, ?_, hm6_zero_out108⟩
        · show memReadU32 m6 (acc.dataPtr + 109) = 1
          have hEq109 : memReadU32 m6 (acc.dataPtr + 109) =
              memReadU32 (memWriteU32 m4 (acc.dataPtr + 109) 1) (acc.dataPtr + 109) :=
            memReadU32_eq_of_eqRange m6 _ (acc.dataPtr + 109) (by omega) fun x hx => by
              have hne108 : x ≠ acc.dataPtr + 108 := fun h => by
                subst h
                unfold inSpanNat at hx
                omega
              dsimp only [m6, m5, isNative]
              simp only [memWriteU8, beq_iff_eq, hne108, ↓reduceIte, hNt]
              exact memWriteU64_outside _ (acc.dataPtr + 113) x reserveU64 (by omega)
                (by
                  intro hin
                  unfold inSpan at hin
                  unfold inSpanNat at hx
                  have : (8 : UInt64).toNat = 8 := rfl
                  omega)
          rw [hEq109]
          exact memReadU32_writeU32_one_same m4 (acc.dataPtr + 109) (by omega)
        · show memReadU64 m6 (acc.dataPtr + 113) = reserveU64
          have hEq113 : memReadU64 m6 (acc.dataPtr + 113) =
              memReadU64
                (memWriteU64 (memWriteU32 m4 (acc.dataPtr + 109) 1) (acc.dataPtr + 113) reserveU64)
                (acc.dataPtr + 113) :=
            memReadU64_eq_of_eqRange m6 _ (acc.dataPtr + 113) (by omega) fun x hx => by
              have hne108 : x ≠ acc.dataPtr + 108 := fun h => by
                subst h
                unfold inSpan at hx
                have : (8 : UInt64).toNat = 8 := rfl
                omega
              dsimp only [m6, m5, isNative]
              simp only [memWriteU8, beq_iff_eq, hne108, ↓reduceIte, hNt]
          rw [hEq113]
          exact memReadU64_writeU64_same _ (acc.dataPtr + 113) reserveU64
      · -- mint bytes [0..32)
        intro i hi
        show m6 (acc.dataPtr + UInt64.ofNat i) = mem (mint.keyPtr + UInt64.ofNat i)
        have hxi : (acc.dataPtr + UInt64.ofNat i).toNat = acc.dataPtr.toNat + i :=
          u64_add_ofNat_toNat_noWrap (by omega)
        rw [hm6_before72 _ (by omega)]
        dsimp only [m3]
        rw [memWriteU64_outside m2 (acc.dataPtr + 64) _ initAmt (by omega)
              (by intro hin; unfold inSpan at hin; omega)]
        dsimp only [m2]
        rw [memCopyBytes_outside m1 (acc.dataPtr + 32) (inv.dataPtr + 1) _ 32 (by omega)
              (by intro hin; unfold inSpanNat at hin; omega)]
        exact memCopyBytes_inside_offset mem acc.dataPtr mint.keyPtr 32 i hi (by omega)
      · -- owner bytes [32..64)
        intro hDisj hInvNW i hi
        show m6 (acc.dataPtr + 32 + UInt64.ofNat i) = mem (inv.dataPtr + 1 + UInt64.ofNat i)
        have hxi : (acc.dataPtr + 32 + UInt64.ofNat i).toNat = acc.dataPtr.toNat + 32 + i := by
          rw [u64_add_ofNat_toNat_noWrap (by omega), h32NW]
        rw [hm6_before72 _ (by omega)]
        dsimp only [m3]
        rw [memWriteU64_outside m2 (acc.dataPtr + 64) _ initAmt (by omega)
              (by intro hin; unfold inSpan at hin; omega)]
        dsimp only [m2]
        rw [memCopyBytes_inside_offset m1 (acc.dataPtr + 32) (inv.dataPtr + 1) 32 i hi (by omega)]
        dsimp only [m1]
        have hOut : ¬ inSpanNat acc.dataPtr 32 (inv.dataPtr + 1 + UInt64.ofNat i) := by
          intro hin
          have hInvI : (inv.dataPtr + 1 + UInt64.ofNat i).toNat = (inv.dataPtr + 1).toNat + i :=
            u64_add_ofNat_toNat_noWrap (by omega)
          unfold spansDisjoint at hDisj; rw [h32] at hDisj
          unfold inSpanNat at hin
          omega
        exact memCopyBytes_outside mem acc.dataPtr mint.keyPtr _ 32 (by omega) hOut
      · -- frame outside [acc.dataPtr, acc.dataPtr + 165)
        intro x hx
        show m6 x = mem x
        rw [hm6_outside108 x (by
          intro hin
          apply hx
          unfold inSpanNat at hin ⊢
          omega)]
        dsimp only [m4]
        rw [memZeroBytes_outside m3 (acc.dataPtr + 72) x 93 (by omega)
              (by intro hin; apply hx; unfold inSpanNat at hin ⊢; omega)]
        dsimp only [m3]
        rw [memWriteU64_outside m2 (acc.dataPtr + 64) x initAmt (by omega)
              (by intro hin; apply hx; unfold inSpan at hin; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)]
        dsimp only [m2]
        rw [memCopyBytes_outside m1 (acc.dataPtr + 32) (inv.dataPtr + 1) x 32 (by omega)
              (by intro hin; apply hx; unfold inSpanNat at hin ⊢; omega)]
        exact memCopyBytes_outside mem acc.dataPtr mint.keyPtr x 32 (by omega)
          (by intro hin; apply hx; unfold inSpanNat at hin ⊢; omega)

/-- **THEOREM (`defaultCpiHandler_splInitializeAccount3_succeeds`, A1/C9 — Liveness)**:
    Converse liveness theorem for SPL Token v1 `InitializeAccount3` (op 18) under `defaultCpiHandler`. -/
theorem defaultCpiHandler_splInitializeAccount3_succeeds
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 33)
    (hOp : mem inv.dataPtr = 18)
    (hResolved : resolveDefaultCpiInfos mem inv = some (acc :: mint :: rest))
    (hW0 : cpiCalleeIsWritable mem inv 0 acc = true)
    (hAccOwn : memEq32 mem acc.ownerPtr inv.progKeyPtr = true)
    (hAccSz : acc.dataLen = 165)
    (hAccSt : mem (acc.dataPtr + 108) = 0)
    (hNonNativeMint : isNativeMintKey mem mint.keyPtr = false →
      memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
      mint.dataLen = 82 ∧
      mem (mint.dataPtr + 45) = 1)
    (hRent : rentExemptMinBalance inv.rent 165 ≤ (memReadU64 mem acc.lamportsPtr).toNat)
    (hZero : memAllZero mem (acc.dataPtr + 64) 101 = true) :
    let isNativeMint := isNativeMintKey mem mint.keyPtr
    let reserveU64 := UInt64.ofNat (rentExemptMinBalance inv.rent 165)
    let accLam := memReadU64 mem acc.lamportsPtr
    let initAmt := if isNativeMint then accLam - reserveU64 else 0
    let m1 := memCopyBytes mem acc.dataPtr mint.keyPtr 32
    let m2 := memCopyBytes m1 (acc.dataPtr + 32) (inv.dataPtr + 1) 32
    let m3 := memWriteU64 m2 (acc.dataPtr + 64) initAmt
    let m4 := memZeroBytes m3 (acc.dataPtr + 72) 93
    let m5 :=
      if isNativeMint then
        memWriteU64 (memWriteU32 m4 (acc.dataPtr + 109) 1) (acc.dataPtr + 113) reserveU64
      else m4
    defaultCpiHandler mem inv = (0, memWriteU8 m5 (acc.dataPtr + 108) 1) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (33 : UInt64).toNat = 33 := rfl; omega
  have hLen33 : ¬ (inv.dataLen < 33) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  have hNonNatCond : (!isNativeMintKey mem mint.keyPtr &&
      (!memEq32 mem mint.ownerPtr inv.progKeyPtr ||
       !(mint.dataLen == 82) ||
       mem (mint.dataPtr + 45) != 1)) = false := by
    cases hNat : isNativeMintKey mem mint.keyPtr
    · obtain ⟨hMO, hMS, hMI⟩ := hNonNativeMint hNat
      simp [hMO, hMS, hMI]
    · simp
  have hNotRentLt :
      decide ((memReadU64 mem acc.lamportsPtr).toNat < rentExemptMinBalance inv.rent 165) = false :=
    decide_eq_false (Nat.not_lt.mpr hRent)
  unfold defaultCpiHandler
  simp only [hNotSys, hIsTok, hLen1, hLen33, hOp, hResolved, hW0, hAccOwn,
    hAccSz, hAccSt, hNonNatCond, hNotRentLt, hZero,
    Bool.not_true, Bool.or_false, Bool.false_eq_true, bne_self_eq_false,
    beq_self_eq_true, ↓reduceIte,
    show ((18 : UInt8) == 3) = false by decide,
    show ((18 : UInt8) == 12) = false by decide,
    show ((18 : UInt8) == 7) = false by decide,
    show ((18 : UInt8) == 8) = false by decide,
    show ((18 : UInt8) == 6) = false by decide]

/-! ### 4. Satisfiable PDA Abstractions (A4/C11)

Note: Global SHA-256 injectivity (`∀ s1 p1 s2 p2, pdaDerive s1 p1 = pdaDerive s2 p2 → ...`) is
PROVABLY FALSE by pigeonhole (`List UInt8` is infinite while SHA-256 outputs `2^256` digests),
so any theorem assuming global injectivity would be vacuous!
Instead, we provide three **satisfiable, non-vacuous** PDA abstractions:
1. **`PdaListDistinct`**: decidable pairwise distinctness for a finite deployment table of concrete
   `(seeds, progId)` pairs — provable by `decide`/`rfl` with ZERO cryptographic assumption!
2. **`PdaTargetSeedUnique`**: fixed-target second-preimage uniqueness for ONE concrete deployed PDA
   — satisfiable (NOT refutable by pigeonhole!).
3. **`IsOffCurvePda` / `UserSignersOnCurve`**: Ed25519 off-curve vs on-curve separation proving
   `pda ≠ userSigner` and `pda ∉ signers` with ZERO cryptographic hash assumption! -/

/-- Exact Solana SHA-256 PDA derivation: `SHA256(seeds || programId || "ProgramDerivedAddress")`. -/
def pdaDerive (seeds : List UInt8) (progId : List UInt8) : List UInt8 :=
  LeanSVM.Sha256.hash (seeds ++ progId ++ pdaMarkerBytes)

private def bytesToNat : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * bytesToNat rest

private theorem bytesToNat_lt : ∀ bs : List UInt8, bytesToNat bs < 256 ^ bs.length
  | [] => by simp [bytesToNat]
  | b :: rest => by
    have ih := bytesToNat_lt rest
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [bytesToNat, List.length_cons, Nat.pow_succ]
    omega

private theorem bytesToNat_inj :
    ∀ {bs1 bs2 : List UInt8}, bs1.length = bs2.length → bytesToNat bs1 = bytesToNat bs2 → bs1 = bs2
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | b1 :: r1, b2 :: r2, hlen, hval => by
    simp only [bytesToNat] at hval
    have hb1 : b1.toNat < 256 := b1.toNat_lt
    have hb2 : b2.toNat < 256 := b2.toNat_lt
    have hbEq : b1 = b2 := UInt8.toNat_inj.mp (by omega)
    have hrEq : r1 = r2 := bytesToNat_inj (by simpa using hlen) (by omega)
    rw [hbEq, hrEq]

private theorem nat_pigeonhole :
    ∀ (n : Nat) (f : Nat → Nat),
      (∀ i, i < n + 1 → f i < n) →
      ∃ i j, i < j ∧ j < n + 1 ∧ f i = f j
  | 0, f, hf => by have := hf 0 (by omega); omega
  | n + 1, f, hf => by
    by_cases hHit : ∃ i, i < n + 1 ∧ f i = f (n + 1)
    · rcases hHit with ⟨i, hi, heq⟩
      exact ⟨i, n + 1, hi, by omega, heq⟩
    · have hNe : ∀ i, i < n + 1 → f i ≠ f (n + 1) := fun i hi heq => hHit ⟨i, hi, heq⟩
      let g : Nat → Nat := fun i => if f i < f (n + 1) then f i else f i - 1
      have hg : ∀ i, i < n + 1 → g i < n := by
        intro i hi
        have hfi := hf i (by omega)
        have hfn := hf (n + 1) (by omega)
        have hne := hNe i hi
        dsimp only [g]
        split <;> omega
      rcases nat_pigeonhole n g hg with ⟨i, j, hij, hj, hgeq⟩
      refine ⟨i, j, hij, by omega, ?_⟩
      have hnei := hNe i (by omega)
      have hnej := hNe j (by omega)
      dsimp only [g] at hgeq
      split at hgeq <;> split at hgeq <;> omega

/-- **PDD Refutation (`not_global_pda_injective`, A4/C11)**:
    Proves by pigeonhole (`2^256 + 1` distinct seed lists vs `2^256` possible 32-byte SHA-256
    outputs) that global injectivity of `pdaDerive` over `List UInt8` is **PROVABLY FALSE**!
    Any theorem assuming global SHA-256 injectivity would be vacuous; use `PdaListDistinct`,
    `PdaTargetSeedUnique`, or `IsOffCurvePda` instead. -/
theorem not_global_pda_injective :
    ¬ (∀ (s1 p1 s2 p2 : List UInt8),
        p1.length = 32 → p2.length = 32 →
        pdaDerive s1 p1 = pdaDerive s2 p2 →
        s1 = s2 ∧ p1 = p2) := by
  intro hInj
  let p0 : List UInt8 := List.replicate 32 0
  have hp0 : p0.length = 32 := List.length_replicate
  let f : Nat → Nat := fun i => bytesToNat (pdaDerive (List.replicate i 0) p0)
  have hf : ∀ i, i < 2 ^ 256 + 1 → f i < 2 ^ 256 := by
    intro i _
    have hlen : (pdaDerive (List.replicate i 0) p0).length = 32 := LeanSVM.Sha256.hash_length _
    have hlt := bytesToNat_lt (pdaDerive (List.replicate i 0) p0)
    rw [hlen] at hlt
    have hpow : 256 ^ 32 = 2 ^ 256 := by decide
    omega
  rcases nat_pigeonhole (2 ^ 256) f hf with ⟨i, j, hij, _, hfeq⟩
  have hDerEq : pdaDerive (List.replicate i 0) p0 = pdaDerive (List.replicate j 0) p0 :=
    bytesToNat_inj
      ((LeanSVM.Sha256.hash_length _).trans (LeanSVM.Sha256.hash_length _).symm)
      hfeq
  have hSeedEq : List.replicate i (0 : UInt8) = List.replicate j (0 : UInt8) :=
    (hInj _ _ _ _ hp0 hp0 hDerEq).1
  have hLenEq := congrArg List.length hSeedEq
  simp only [List.length_replicate] at hLenEq
  omega

/-- Decidable pairwise distinctness check for a finite list. -/
def listAllDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: rest => rest.all (fun b => !(a == b)) && listAllDistinct rest

theorem listAllDistinct_sound {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, listAllDistinct xs = true →
      ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
        xs[i]'hi ≠ xs[j]'hj := by
  intro xs
  induction xs with
  | nil => intro _ i _ hi; simp at hi
  | cons a rest ih =>
    intro h i j hi hj hne
    unfold listAllDistinct at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hall, hrest⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hmem := List.all_eq_true.mp hall (rest[j']'hj') (List.getElem_mem hj')
        simpa [Bool.not_eq_true', beq_iff_eq] using hmem
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < rest.length := by simpa using hi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hmem := List.all_eq_true.mp hall (rest[i']'hi') (List.getElem_mem hi')
        have hne' : a ≠ rest[i']'hi' := by simpa [Bool.not_eq_true', beq_iff_eq] using hmem
        exact fun heq => hne' heq.symm
      | succ j' =>
        have hi' : i' < rest.length := by simpa using hi
        have hj' : j' < rest.length := by simpa using hj
        simp only [List.getElem_cons_succ]
        exact ih hrest hi' hj' (fun h => hne (congrArg Nat.succ h))

/-- Decidable pairwise distinctness check over a finite deployment list of `(seeds, progId)` pairs.
    ZERO cryptographic assumption — discharge directly by `decide` / `rfl` on concrete keys! -/
def pdaListDistinct (entries : List (List UInt8 × List UInt8)) : Bool :=
  listAllDistinct (entries.map (fun e => pdaDerive e.1 e.2))

/-- Prop wrapper for finite concrete PDA pairwise distinctness. -/
def PdaListDistinct (entries : List (List UInt8 × List UInt8)) : Prop :=
  pdaListDistinct entries = true

/-- **THEOREM (`pdaListDistinct_sound`, A4/C11)**:
    When `PdaListDistinct entries` holds (checked by computation on a finite deployment list),
    every pair `i ≠ j` in `entries` derives strictly distinct 32-byte PDA addresses! -/
theorem pdaListDistinct_sound {entries : List (List UInt8 × List UInt8)}
    (h : PdaListDistinct entries)
    {i j : Nat} (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j) :
    pdaDerive (entries[i]'hi).1 (entries[i]'hi).2 ≠
    pdaDerive (entries[j]'hj).1 (entries[j]'hj).2 := by
  have hlen : (entries.map (fun e => pdaDerive e.1 e.2)).length = entries.length := List.length_map ..
  have hneMap := listAllDistinct_sound h (i := i) (j := j) (by omega) (by omega) hne
  simpa only [List.getElem_map] using hneMap

/-- Serialize a 32-bit little-endian integer into 4 bytes. -/
def u32ToLeBytes (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

/-- Exact 37-byte seed concatenation used by `CPI.tokenTransferCheckedSigned`,
    `CPI.systemAllocateSigned`, and `CPI.systemAssignSigned`: `[tagU32(4B), keySeed(32B), bump(1B)]`. -/
def pda3SeedsBytes (tagU32 : UInt32) (keySeed : Pubkey) (bump : UInt8) : List UInt8 :=
  u32ToLeBytes tagU32 ++ pubkeyToBytes keySeed ++ [bump]

theorem u32ToLeBytes_injective {a b : UInt32} (h : u32ToLeBytes a = u32ToLeBytes b) : a = b := by
  unfold u32ToLeBytes at h
  injection h with h0 h
  injection h with h1 h
  injection h with h2 h
  injection h with h3 _
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h4 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases h4 with hc | hc | hc | hc
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD i) h0
    simpa [UInt32.toBitVec_toUInt8, BitVec.getLsbD_setWidth, hc] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 8)) h1
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 8 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 8 + (i - 8) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 16)) h2
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 16 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 16 + (i - 16) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 24)) h3
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 24 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 24 + (i - 24) = i by omega] using this

theorem u64ToLeBytes_injective {a b : UInt64} (h : u64ToLeBytes a = u64ToLeBytes b) : a = b := by
  unfold u64ToLeBytes at h
  injection h with h0 h; injection h with h1 h; injection h with h2 h; injection h with h3 h
  injection h with h4 h; injection h with h5 h; injection h with h6 h; injection h with h7 _
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h8 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
            (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases h8 with hc | hc | hc | hc | hc | hc | hc | hc
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD i) h0
    simpa [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, hc] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 8)) h1
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 8 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 8 + (i - 8) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 16)) h2
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 16 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 16 + (i - 16) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 24)) h3
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 24 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 24 + (i - 24) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 32)) h4
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 32 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 32 + (i - 32) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 40)) h5
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 40 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 40 + (i - 40) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 48)) h6
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 48 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 48 + (i - 48) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 56)) h7
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 56 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 56 + (i - 56) = i by omega] using this

theorem pubkeyToBytes_injective {a b : Pubkey} (h : pubkeyToBytes a = pubkeyToBytes b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  unfold pubkeyToBytes at h
  dsimp only at h
  have hlen : ∀ x : UInt64, (u64ToLeBytes x).length = 8 := fun _ => rfl
  have h01 := List.append_inj h (by simp [hlen])
  have h02 := List.append_inj h01.1 (by simp [hlen])
  have h03 := List.append_inj h02.1 (by simp [hlen])
  rw [u64ToLeBytes_injective h03.1, u64ToLeBytes_injective h03.2,
      u64ToLeBytes_injective h02.2, u64ToLeBytes_injective h01.2]

theorem pda3SeedsBytes_injective {t1 t2 : UInt32} {k1 k2 : Pubkey} {b1 b2 : UInt8}
    (h : pda3SeedsBytes t1 k1 b1 = pda3SeedsBytes t2 k2 b2) :
    t1 = t2 ∧ k1 = k2 ∧ b1 = b2 := by
  unfold pda3SeedsBytes at h
  have hlen32 : ∀ k : Pubkey, (pubkeyToBytes k).length = 32 := fun _ => rfl
  have hlen4  : ∀ t : UInt32, (u32ToLeBytes t).length = 4 := fun _ => rfl
  have h1 := List.append_inj h (by simp [hlen32, hlen4])
  have h2 := List.append_inj h1.1 (by simp [hlen4])
  have hb : b1 = b2 := by injection h1.2
  exact ⟨u32ToLeBytes_injective h2.1, pubkeyToBytes_injective h2.2, hb⟩

/-- **Satisfiable Fixed-Target Cryptographic Assumption (`PdaTargetSeedUnique`, A4/C11)**:
    Second-preimage resistance for ONE concrete deployed PDA `targetPda` (e.g., a protocol's
    vault authority PDA) restricted to Solana's actual maximum PDA seed length
    (`seeds.length ≤ 512`, i.e., `≤ 16` seeds × `≤ 32` bytes): any valid seed list deriving
    `targetPda` under `progId` must equal `expectedSeeds`. Unlike global injectivity, this
    fixed-target bounded-seed assumption is NOT refutable by the pigeonhole principle.
    Prefer `IsOffCurvePda` and `PdaListDistinct` wherever they suffice! -/
def PdaTargetSeedUnique (targetPda : Pubkey) (expectedSeeds progId : List UInt8) : Prop :=
  ∀ seeds : List UInt8,
    seeds.length ≤ 512 →
    pdaDerive seeds progId = pubkeyToBytes targetPda →
    seeds = expectedSeeds

/-- **THEOREM (`pda3_target_seed_unique`, A4/C11)**:
    Under fixed-target second-preimage uniqueness for `targetPda` with expected 3-seed tuple
    `(tagExp, keyExp, bumpExp)`, any 3-seed derivation (37 bytes `≤ 512`) hitting `targetPda`
    MUST use the exact same tag, keySeed, and bump! -/
theorem pda3_target_seed_unique
    {targetPda : Pubkey} {tagExp : UInt32} {keyExp : Pubkey} {bumpExp : UInt8}
    {progId : List UInt8}
    (hUniq : PdaTargetSeedUnique targetPda (pda3SeedsBytes tagExp keyExp bumpExp) progId)
    {tag : UInt32} {key : Pubkey} {bump : UInt8}
    (hDer : pdaDerive (pda3SeedsBytes tag key bump) progId = pubkeyToBytes targetPda) :
    tag = tagExp ∧ key = keyExp ∧ bump = bumpExp := by
  have hLen37 : (pda3SeedsBytes tag key bump).length ≤ 512 := by
    have h4 : (u32ToLeBytes tag).length = 4 := rfl
    have h32 : (pubkeyToBytes key).length = 32 := rfl
    unfold pda3SeedsBytes
    simp [h4, h32]
  exact pda3SeedsBytes_injective (hUniq _ hLen37 hDer)

/-- Predicate identifying Ed25519 off-curve public keys (valid Solana PDAs produced by
    `find_program_address`). Real Ed25519 transaction signers are always on-curve (`¬ isOffCurve k`). -/
abbrev IsOffCurvePda := Pubkey → Prop

/-- All transaction signers in `signers` are on-curve Ed25519 keys (none is an off-curve PDA). -/
def UserSignersOnCurve (isOffCurve : IsOffCurvePda) (signers : List Pubkey) : Prop :=
  ∀ k ∈ signers, ¬ isOffCurve k

/-- **THEOREM (`offCurve_ne_onCurve`, A4/C11 — ZERO Cryptographic Hash Assumption!)**:
    An off-curve PDA can NEVER equal an on-curve user public key. -/
theorem offCurve_ne_onCurve {isOffCurve : IsOffCurvePda} {pda user : Pubkey}
    (hOff : isOffCurve pda) (hOn : ¬ isOffCurve user) :
    pda ≠ user :=
  fun h => hOn (h ▸ hOff)

/-- **THEOREM (`offCurve_not_in_signers`, A4/C11 — ZERO Cryptographic Hash Assumption!)**:
    An off-curve PDA can NEVER appear in a valid on-curve transaction signer list. -/
theorem offCurve_not_in_signers {isOffCurve : IsOffCurvePda} {pda : Pubkey}
    {signers : List Pubkey} (hOff : isOffCurve pda)
    (hOn : UserSignersOnCurve isOffCurve signers) :
    pda ∉ signers :=
  fun hmem => hOn pda hmem hOff

/-! ### Memory Byte-Read to Little-Endian Serialization Bridges -/

private theorem cpi_byte_of_u32 (b0 b1 b2 b3 : UInt8) :
    let v : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    v.toUInt8 = b0 ∧ (v >>> 8).toUInt8 = b1 ∧ (v >>> 16).toUInt8 = b2 ∧ (v >>> 24).toUInt8 = b3 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 8 + i < 24 by omega, show 8 + i < 32 by omega, show ¬ (8 + i < 8) by omega]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega, show 16 + i < 32 by omega,
          BitVec.getLsbD_of_ge b0.toBitVec (16 + i) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (16 + i - 8) (by omega)]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega, show 24 + i < 32 by omega,
          BitVec.getLsbD_of_ge b0.toBitVec (24 + i) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (24 + i - 8) (by omega),
          BitVec.getLsbD_of_ge b2.toBitVec (24 + i - 16) (by omega)]

private theorem cpi_u32_of_u64 (lo hi : UInt32) :
    let v : UInt64 := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    v.toUInt32 = lo ∧ (v >>> 32).toUInt32 = hi := by
  dsimp only; refine ⟨?_, ?_⟩
  · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i h; simp [h]
  · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i h
    simp [h, show ¬ (32 + i < 32) by omega, show 32 + i < 64 by omega]

private theorem cpi_u64_toUInt8_shift (v : UInt64) :
    v.toUInt8 = v.toUInt32.toUInt8 ∧ (v >>> 8).toUInt8 = (v.toUInt32 >>> 8).toUInt8 ∧
    (v >>> 16).toUInt8 = (v.toUInt32 >>> 16).toUInt8 ∧ (v >>> 24).toUInt8 = (v.toUInt32 >>> 24).toUInt8 ∧
    (v >>> 32).toUInt8 = (v >>> 32).toUInt32.toUInt8 ∧ (v >>> 40).toUInt8 = ((v >>> 32).toUInt32 >>> 8).toUInt8 ∧
    (v >>> 48).toUInt8 = ((v >>> 32).toUInt32 >>> 16).toUInt8 ∧ (v >>> 56).toUInt8 = ((v >>> 32).toUInt32 >>> 24).toUInt8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
          show 32 + (8 + i) = 40 + i by omega, show 32 + (16 + i) = 48 + i by omega, show 32 + (24 + i) = 56 + i by omega] )

theorem memReadBytes_4_eq_u32ToLeBytes (mem : UInt64 → UInt8) (p : UInt64) :
    memReadBytes mem p 4 = u32ToLeBytes (memReadU32 mem p) := by
  have hb := cpi_byte_of_u32 (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3))
  simp only [memReadBytes, u32ToLeBytes, memReadU32, u64_add_assoc]; rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]; rfl

theorem memReadBytes_8_eq_u64ToLeBytes (mem : UInt64 → UInt8) (p : UInt64) :
    memReadBytes mem p 8 = u64ToLeBytes (memReadU64 mem p) := by
  have h32 := cpi_u32_of_u64 (memReadU32 mem p) (memReadU32 mem (p + 4))
  have hs := cpi_u64_toUInt8_shift (memReadU64 mem p)
  have hbL := cpi_byte_of_u32 (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3))
  have hbH := cpi_byte_of_u32 (mem (p + 4)) (mem (p + 5)) (mem (p + 6)) (mem (p + 7))
  simp only [memReadBytes, u64ToLeBytes, u64_add_assoc]
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2,
      show memReadU64 mem p = (memReadU32 mem p).toUInt64 ||| ((memReadU32 mem (p + 4)).toUInt64 <<< 32) from rfl, h32.1, h32.2]
  simp only [memReadU32, u64_add_assoc, show (4 : UInt64) + 1 = 5 from rfl,
    show (4 : UInt64) + 2 = 6 from rfl, show (4 : UInt64) + 3 = 7 from rfl] at hbL hbH ⊢
  rw [hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, hbH.1, hbH.2.1, hbH.2.2.1, hbH.2.2.2]; rfl

theorem memReadBytes_add (mem : UInt64 → UInt8) (p : UInt64) :
    ∀ n m : Nat, memReadBytes mem p (n + m) = memReadBytes mem p n ++ memReadBytes mem (p + UInt64.ofNat n) m
  | 0, m => by simp [memReadBytes]
  | n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [memReadBytes, List.cons_append, memReadBytes_add mem (p + 1) n m]
    congr 2; rw [u64_add_assoc]; congr 1
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega

theorem memReadBytes_32_eq_pubkeyToBytes_mem (mem : UInt64 → UInt8) (p : UInt64) :
    memReadBytes mem p 32 = pubkeyToBytes (memReadPubkey mem p) := by
  have h1 := memReadBytes_add mem p 8 24; have h2 := memReadBytes_add mem (p + 8) 8 16
  have h3 := memReadBytes_add mem (p + 16) 8 8
  simp only [show (8 : Nat) + 24 = 32 from rfl, show (8 : Nat) + 16 = 24 from rfl, show (8 : Nat) + 8 = 16 from rfl,
    show UInt64.ofNat 8 = 8 from rfl, u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl,
    show (16 : UInt64) + 8 = 24 from rfl] at h1 h2 h3
  rw [h1, h2, h3, memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes,
      memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes]
  simp only [pubkeyToBytes, memReadPubkey, List.append_assoc]

theorem memReadBytes_32_eq_pubkeyToBytes (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 32 = pubkeyToBytes (readPubkey s p) :=
  memReadBytes_32_eq_pubkeyToBytes_mem s.mem p

/-! ### Active CPI Info Membership Bridges (`#68` / `#80`) -/

private theorem mem_zipIdx_of_getElem? {α : Type} :
    ∀ (idx k : Nat) (l : List α) {a : α}, l[idx]? = some a → (a, k + idx) ∈ l.zipIdx k
  | 0, k, [], _, h => by cases h
  | 0, k, _ :: _, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [Nat.add_zero, List.zipIdx_cons, List.mem_cons, true_or]
  | idx + 1, k, [], _, h => by cases h
  | idx + 1, k, _ :: xs, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.zipIdx_cons, List.mem_cons]
    right
    rw [show k + (idx + 1) = (k + 1) + idx by omega]
    exact mem_zipIdx_of_getElem? idx (k + 1) xs h

private theorem find?_eq_some_iff_findIdx?_go {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : Nat) {a : α},
      l.find? p = some a → ∃ idx, List.findIdx?.go p l k = some (k + idx) ∧ l[idx]? = some a
  | [], _, _, h => by cases h
  | x :: xs, k, a, h => by
    simp only [List.find?_cons] at h
    cases hpx : p x with
    | true =>
      simp only [hpx] at h
      cases h
      exact ⟨0, by simp [List.findIdx?.go, hpx], rfl⟩
    | false =>
      simp only [hpx] at h
      obtain ⟨idx, hIdx, hGet⟩ := find?_eq_some_iff_findIdx?_go p xs (k + 1) h
      refine ⟨idx + 1, ?_, hGet⟩
      simp only [List.findIdx?.go, hpx, Bool.false_eq_true, ↓reduceIte]
      rw [show k + (idx + 1) = k + 1 + idx by omega]
      exact hIdx

private theorem find?_eq_some_iff_findIdx? {α : Type} (p : α → Bool) (l : List α) {a : α}
    (h : l.find? p = some a) : ∃ idx, l.findIdx? p = some idx ∧ l[idx]? = some a := by
  simpa [List.findIdx?] using find?_eq_some_iff_findIdx?_go p l 0 h

/-- Any first `SolAccountInfo` matching a non-executable `SolAccountMeta` belongs to `cpiActiveInfos`. -/
theorem mem_cpiActiveInfos_of_findIdx (mem : UInt64 → UInt8) (inv : CpiInvocation)
    {m : CpiAccountMeta} {idx : Nat} {info : CpiAccountInfo}
    (hNonExec : inv.metasLen ≠ 0 ∧ inv.metasPtr ≠ 0 ∧ inv.metasLen ≤ 255)
    (hM : m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)
    (hNotEx : cpiIsExecutableKey mem inv m.pubkeyPtr = false)
    (hIdx : inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m.pubkeyPtr) = some idx)
    (hGet : inv.infos[idx]? = some info) :
    info ∈ cpiActiveInfos mem inv := by
  have hCond : (inv.metasLen == 0 || inv.metasPtr == 0 || inv.metasLen > 255) = false := by
    simp only [Bool.or_eq_false_iff, beq_false_of_ne hNonExec.1, beq_false_of_ne hNonExec.2.1,
      true_and]
    exact decide_eq_false (fun hgt => absurd hgt (UInt64.not_lt.mpr hNonExec.2.2))
  have hMemNonExec : m ∈ cpiNonExecMetas mem inv := by
    unfold cpiNonExecMetas
    simp only [hCond, Bool.false_eq_true, ↓reduceIte, List.mem_filter, hM, hNotEx, Bool.not_false,
      and_self]
  have hZip : (info, idx) ∈ inv.infos.zipIdx := by
    simpa only [Nat.zero_add] using mem_zipIdx_of_getElem? idx 0 inv.infos hGet
  have hAny : (cpiNonExecMetas mem inv).any (fun m' =>
      inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m'.pubkeyPtr) == some idx) = true :=
    List.any_eq_true.mpr ⟨m, hMemNonExec, by simp [hIdx]⟩
  unfold cpiActiveInfos
  exact List.mem_filterMap.mpr ⟨(info, idx), hZip, by simp [hAny]⟩

theorem memReadBytes_eq_of_memEq32 (mem : UInt64 → UInt8) (a b : UInt64) (h : memEq32 mem a b = true) :
    memReadBytes mem a 32 = memReadBytes mem b 32 := by
  have same := (memEq32_iff_readPubkey { SvmState.empty with mem := mem } a b).mp h
  rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem]
  exact congrArg _ same

/-- When `cpiPrivilegesValid` and `cpiMetaAllowsWrite` hold, the first `SolAccountInfo` matching
    `info.keyPtr` in `inv.infos` is guaranteed to belong to `cpiActiveInfos`. -/
theorem mem_cpiActiveInfos_of_writable_find? (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo)
    (hPriv : cpiPrivilegesValid mem inv = true)
    (hWrt : cpiMetaAllowsWrite mem inv info = true)
    (hFind : inv.infos.find? (fun j => memEq32 mem j.keyPtr info.keyPtr) = some info)
    (hRec : cpiNoProgramRecord mem inv.callerSlots info.keyPtr) :
    info ∈ cpiActiveInfos mem inv := by
  have hPriv0 := hPriv
  unfold cpiMetaAllowsWrite at hWrt
  split at hWrt
  · cases hWrt
  · rename_i hMCond
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hMCond
    have hMLenNe : inv.metasLen ≠ 0 := hMCond.1.2
    have hMPtrNe : inv.metasPtr ≠ 0 := hMCond.2
    rcases List.any_eq_true.mp hWrt with ⟨m, hM, hMW⟩
    rcases (Bool.and_eq_true _ _).mp hMW with ⟨hMWrt, hMEq⟩
    have hMLenLe : inv.metasLen ≤ 255 := by
      unfold cpiPrivilegesValid at hPriv0
      split at hPriv0
      · cases hPriv0
      · split at hPriv0
        · cases hPriv0
        · rename_i hBnd
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
            not_or] at hBnd
          exact UInt64.not_lt.mp (by simpa [GT.gt] using hBnd.1)
    have hNotEx : cpiIsExecutableKey mem inv m.pubkeyPtr = false := by
      refine cpiIsExecutableKey_eq_false_of_noProgramRecord ?_
      unfold cpiNoProgramRecord at hRec ⊢
      rw [← memReadBytes_eq_of_memEq32 mem info.keyPtr m.pubkeyPtr hMEq]
      exact hRec
    have hFindM : inv.infos.find? (fun j => memEq32 mem j.keyPtr m.pubkeyPtr) = some info := by
      have hFun : (fun j : CpiAccountInfo => memEq32 mem j.keyPtr m.pubkeyPtr) =
          (fun j : CpiAccountInfo => memEq32 mem j.keyPtr info.keyPtr) := by
        funext j
        exact (memEq32_congr_right mem j.keyPtr info.keyPtr m.pubkeyPtr hMEq).symm
      rw [hFun]
      exact hFind
    obtain ⟨idx, hIdx, hGet⟩ := find?_eq_some_iff_findIdx? _ _ hFindM
    exact mem_cpiActiveInfos_of_findIdx mem inv
      (And.intro hMLenNe (And.intro hMPtrNe hMLenLe)) hM hNotEx hIdx hGet

/-- Head-element specialization of `mem_cpiActiveInfos_of_writable_find?`. -/
theorem mem_cpiActiveInfos_of_writable_head (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hInfos : inv.infos = info :: rest)
    (hPriv : cpiPrivilegesValid mem inv = true)
    (hWrt : cpiMetaAllowsWrite mem inv info = true)
    (hRec : cpiNoProgramRecord mem inv.callerSlots info.keyPtr) :
    info ∈ cpiActiveInfos mem inv :=
  mem_cpiActiveInfos_of_writable_find? mem inv info hPriv hWrt (by
    rw [hInfos, List.find?_cons, memEq32_self mem info.keyPtr]) hRec

/-- `cpiInfoLensValid` from the bound on each info that has a record. -/
theorem cpiInfoLensValid_of {slots : List CpiCallerSlot} {infos : List CpiAccountInfo}
    (recorded : ∀ info ∈ infos, ∀ cs, cpiSlotAt slots info.lamportsPtr = some cs →
      info.dataLen.toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) :
    cpiInfoLensValid slots infos = true := by
  refine List.all_eq_true.mpr fun info member => ?_
  cases found : cpiSlotAt slots info.lamportsPtr with
  | none => rfl
  | some cs => exact decide_eq_true (recorded info member cs found)

/-- Restricting `cpiDataLensValid` from `inv.infos` to `cpiActiveInfos mem inv` preserves validity. -/
theorem cpiDataLensValid_active (origMem propMem : UInt64 → UInt8) (inv : CpiInvocation)
    (h : cpiDataLensValid origMem propMem inv inv.infos = true) :
    cpiDataLensValid origMem propMem inv (cpiActiveInfos origMem inv) = true :=
  List.all_eq_true.mpr fun info hi =>
    List.all_eq_true.mp h info (cpiActiveInfos_mem hi)

/-- An empty signer-seed list satisfies `cpiSignerSeedsValid`. -/
theorem cpiSignerSeedsValid_of_zero (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hz : inv.seedsLen = 0) : cpiSignerSeedsValid mem inv = true := by
  unfold cpiSignerSeedsValid
  simp [hz]

/-- A single-group `cpiSignedBySeeds` witness proves `cpiSignerSeedsValid` when `seedsLen = 1`. -/
theorem cpiSignerSeedsValid_of_signedOne (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (keyPtr : UInt64) (hLen : inv.seedsLen = 1)
    (hSigned : cpiSignedBySeeds mem inv.callerProgramId keyPtr inv.seedsPtr inv.seedsLen = true) :
    cpiSignerSeedsValid mem inv = true := by
  have hMax : ¬ (1 : UInt64) > MAX_CPI_SIGNERS := by decide
  have h10 : ((1 : UInt64) == 0) = false := rfl
  have h1Nat : (1 : UInt64).toNat = 1 := rfl
  unfold cpiSignedBySeeds at hSigned
  simp only [hLen, h10, hMax, decide_false, Bool.or_self] at hSigned
  cases hPtr : inv.seedsPtr == 0 with
  | true =>
    simp [hPtr] at hSigned
  | false =>
    simp only [hPtr, Bool.false_eq_true, ↓reduceIte, h1Nat, cpiSignedBySeedsLoop,
      Bool.or_false] at hSigned
    cases hNum : decide (memReadU64 mem (inv.seedsPtr + 8) > MAX_PDA_SEEDS) ||
        (memReadU64 mem (inv.seedsPtr + 8) != 0 && memReadU64 mem inv.seedsPtr == 0) ||
        inv.callerProgramId.length != 32 with
    | true =>
      simp only [hNum, ↓reduceIte] at hSigned
      cases hSigned
    | false =>
      simp only [hNum, Bool.false_eq_true, ↓reduceIte] at hSigned
      cases hDec : decodeSignerSeedGroup mem (memReadU64 mem inv.seedsPtr)
          (memReadU64 mem (inv.seedsPtr + 8)).toNat with
      | none =>
        rw [hDec] at hSigned
        cases hSigned
      | some bs =>
        rw [hDec] at hSigned
        simp only [Bool.and_eq_true] at hSigned
        unfold cpiSignerSeedsValid
        simp only [hLen, h10, hMax, decide_false, Bool.or_self, hPtr, Bool.false_eq_true, ↓reduceIte, h1Nat]
        unfold cpiSignerSeedsValidLoop
        simp only [hNum, Bool.false_eq_true, ↓reduceIte, hDec, hSigned.2, Bool.true_and]
        rfl

/-- A `writeMeta` that returns did not name a program account writable, and wrote its three fields. -/
theorem writeMeta_ok {metaPtr : Ptr} {acc : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta metaPtr acc w sg s = .ok () s') :
    (w = 0 ∨ s.readU8 (acc + ABI.accIsExecutableOffset) = 0) ∧
    (storeU64 metaPtr 0 (AccountView.keyPtr acc) >>= fun _ =>
      storeU8 metaPtr 8 w >>= fun _ => storeU8 metaPtr 9 sg) s = .ok () s' := by
  unfold CPI.writeMeta CPI.requireNotProgram at h
  by_cases hw : w = 0
  · simp only [hw, beq_self_eq_true, ↓reduceIte] at h
    exact ⟨Or.inl hw, hw ▸ h⟩
  · by_cases hx : s.readU8 (acc + ABI.accIsExecutableOffset) = 0
    · simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, rawLoadU8, hx,
        SolanaM.require, beq_self_eq_true] at h
      exact ⟨Or.inr hx, h⟩
    · simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, rawLoadU8,
        beq_false_of_ne hx, SolanaM.require, SolanaM.fail] at h
      cases h

/-- `writeMeta` is its three stores unless it names a program account writable. -/
theorem writeMeta_of_notProgram {metaPtr : Ptr} {acc : AccountView} {w sg : UInt8} {s : SvmState}
    (h : w = 0 ∨ s.readU8 (acc + ABI.accIsExecutableOffset) = 0) :
    CPI.writeMeta metaPtr acc w sg s = (storeU64 metaPtr 0 (AccountView.keyPtr acc) >>= fun _ =>
      storeU8 metaPtr 8 w >>= fun _ => storeU8 metaPtr 9 sg) s := by
  unfold CPI.writeMeta CPI.requireNotProgram
  by_cases hw : w = 0
  · subst hw
    rfl
  · have hx := h.resolve_left hw
    simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, rawLoadU8, hx,
      SolanaM.require, beq_self_eq_true]
    rfl

/-- A serialized account whose key no other serialized account has agrees with its own record. -/
theorem OwnRecord.of_table {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (table : s.callerSlots = callerSlotsOfSpecs input specs)
    {k : Nat} (hk : k < specs.length) (nd : (specs[k]'hk).isDup = false)
    (unique : ∀ j (hj : j < specs.length), (specs[j]'hj).isDup = false → (specs[j]'hj).key = (specs[k]'hk).key → j =
        k) :
    OwnRecord s (accPtr input specs k) := by
  intro cs among program key
  rw [table, mem_callerSlotsOfSpecs] at among
  obtain ⟨j, hj, ndj, rfl⟩ := among
  have slot := hv.slotsValid k hk
  unfold ValidAccSlot at slot
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at slot
  obtain ⟨-, signer, writable, exe, ownKey, -, -, length, -⟩ := slot
  have same : (specs[j]'hj).key = (specs[k]'hk).key := by
    apply pubkeyToBytes_injective
    rw [memReadBytes_32_eq_pubkeyToBytes_mem] at key
    exact key.trans (congrArg pubkeyToBytes ownKey)
  obtain rfl := unique j hj ndj same
  refine ⟨?_, by
    rw [show s.readU8 (accPtr input specs j + ABI.accIsExecutableOffset) = _ from exe]
    exact bne_iff_ne.mp program⟩
  have signed : s.mem (accPtr input specs j + ABI.accIsSignerOffset) = (specs[j]'hj).isSigner := signer
  have written : s.mem (accPtr input specs j + ABI.accIsWritableOffset) = (specs[j]'hj).isWritable := writable
  simp only [callerSlotOfSpec, expectedCpiInfo, length, signed, written]
  rfl

/-- A state that kept the account's key, flags and length, and the table, keeps the record fact. The owner and the
balance may differ. -/
theorem OwnRecord.of_header {s t : SvmState} {acc : AccountView} (h : OwnRecord s acc)
    (slots : t.callerSlots = s.callerSlots) (fits : acc.toNat + 88 ≤ 2 ^ 64)
    (same : ∀ x : UInt64, acc.toNat ≤ x.toNat → x.toNat < acc.toNat + 88 →
      (x.toNat < acc.toNat + 40 ∨ acc.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x) :
    OwnRecord t acc := by
  have at_ (off : UInt64) (n : Nat) (val : off.toNat = n) (small : n < 88) : (acc + off).toNat = acc.toNat + n :=
    by
      have fit : acc.toNat + off.toNat < 2 ^ 64 := by omega
      rw [u64_add_toNat_noWrap fit, val]
  have byte (off : UInt64) (n : Nat) (val : off.toNat = n) (small : n < 40) : t.mem (acc + off) = s.mem (acc + off) :=
      by
    have := at_ off n val (by omega)
    exact same _ (by omega) (by omega) (by omega)
  have keys : memReadBytes t.mem (AccountView.keyPtr acc) 32 = memReadBytes s.mem (AccountView.keyPtr acc) 32 := by
    have key : (AccountView.keyPtr acc).toNat = acc.toNat + 8 := at_ ABI.accKeyOffset 8 rfl (by omega)
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem,
      memReadPubkey_eq_readPubkey t, memReadPubkey_eq_readPubkey s]
    exact congrArg pubkeyToBytes (readPubkey_eq_of_memEqRange (s1 := t) (s2 := s) (by omega)
      fun x hx => by
        unfold inSpan at hx
        have : (32 : UInt64).toNat = 32 := rfl
        exact same x (by omega) (by omega) (by omega))
  have length : t.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) := by
    have len : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 := at_ _ 80 rfl (by omega)
    exact readU64_eq_of_memEqRange (s1 := t) (s2 := s) (by omega) fun x hx => by
      unfold inSpan at hx
      have : (8 : UInt64).toNat = 8 := rfl
      exact same x (by omega) (by omega) (by omega)
  intro cs among program key
  rw [slots] at among
  obtain ⟨info, exe⟩ := h cs among program (key.trans keys)
  refine ⟨info.trans ?_, fun zero => exe ?_⟩
  · simp only [expectedCpiInfo, length, byte ABI.accIsSignerOffset 1 rfl (by omega),
      byte ABI.accIsWritableOffset 2 rfl (by omega)]
  · exact (byte ABI.accIsExecutableOffset 3 rfl (by omega)).symm.trans zero

/-- Whether the seeds sign for a key depends on the key's bytes, not on where they are. -/
theorem cpiSignedBySeeds_of_same_key {mem : UInt64 → UInt8} {caller : List UInt8} {k k' seeds len : UInt64}
    (same : memReadBytes mem k 32 = memReadBytes mem k' 32) :
    cpiSignedBySeeds mem caller k seeds len = cpiSignedBySeeds mem caller k' seeds len := by
  have loop : ∀ (n : Nat) (at_ : UInt64),
      cpiSignedBySeedsLoop mem caller k at_ n = cpiSignedBySeedsLoop mem caller k' at_ n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro at_
      simp only [cpiSignedBySeedsLoop, same, ih]
  unfold cpiSignedBySeeds
  rw [loop]

/-- An account taken for one whose records agree signs exactly when that one does, and has its key. -/
theorem cpiTakenFor.signs {mem : UInt64 → UInt8} {inv : CpiInvocation} {pk : UInt64} {info r : CpiAccountInfo}
    (taken : cpiTakenFor mem inv.callerSlots pk info r) (records : cpiRecordsAgree mem inv.callerSlots info)
    (keys : memReadBytes mem pk 32 = memReadBytes mem info.keyPtr 32) :
    memReadBytes mem r.keyPtr 32 = memReadBytes mem info.keyPtr 32 ∧
      ∀ i, cpiCalleeIsSigner mem inv i r = cpiCalleeIsSigner mem inv i info := by
  obtain ⟨infoPtr, keyPtr, rfl, same⟩ := taken.of_records records keys
  refine ⟨same, fun i => ?_⟩
  have keys_ : memReadPubkey mem keyPtr = memReadPubkey mem info.keyPtr := pubkeyToBytes_injective (by
    rw [← memReadBytes_32_eq_pubkeyToBytes_mem, ← memReadBytes_32_eq_pubkeyToBytes_mem, same])
  unfold memReadPubkey at keys_
  simp only [Pubkey.mk.injEq] at keys_
  have eq : ∀ p, memEq32 mem keyPtr p = memEq32 mem info.keyPtr p := fun p => by
    unfold memEq32
    rw [keys_.1, keys_.2.1, keys_.2.2.1, keys_.2.2.2]
  have seeds : cpiSignedBySeeds mem inv.callerProgramId keyPtr inv.seedsPtr inv.seedsLen =
      cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen :=
    cpiSignedBySeeds_of_same_key same
  have privileges : cpiCallerPrivileges inv.callerSlotPrivileges mem { info with infoPtr := infoPtr, keyPtr :=
      keyPtr } =
      cpiCallerPrivileges inv.callerSlotPrivileges mem info := rfl
  unfold cpiCalleeIsSigner
  simp only [eq, seeds, privileges]

end LeanSVM.Verify
