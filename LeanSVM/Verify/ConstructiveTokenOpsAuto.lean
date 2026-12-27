/-
  LeanSVM.Verify.ConstructiveTokenOpsAuto
  Constructive forward rules for token supply changes, PDA search and lamport words (no program logic):
    1. `mintTo_handler_succeeds` / `burn_handler_succeeds`: callee-level rules. `defaultCpiHandler` returns `0` on an
       SPL Token `MintTo` / `Burn` invocation whose guards hold as memory facts, with the exact post-memory
       (`twoWords` gives its readbacks and two-word footprint). The `CPI.tokenMintToSigned` wrapper is not covered.
    2. `tryFindProgramAddress_succeeds`: a `CanonicalBump` witness makes the syscall return `0`, writing only the
       address and bump spans (`tryFindPda_of_canonical` is the pure search fact).
-/
import LeanSVM.Verify.ConstructiveChainAutoCore

namespace LeanSVM.Verify.ConstructiveTokenOpsAuto

open MathSpecs TxCommitFrame ConstructiveChainAuto
open LeanSVM.Verify.WireAuto (CleanView)

variable {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
  {sg : List Pubkey} {ix : ByteArray} {t : SvmState} {dirty : List (Fin ms.length)}

/-! ### 1. SPL Token `MintTo` and `Burn` callee rules -/

variable {mem : UInt64 → UInt8} {inv : CpiInvocation} {auth : CpiAccountInfo} {rest : List CpiAccountInfo}

private theorem lens (len : inv.dataLen ≥ 9) : ¬ inv.dataLen < 1 ∧ ¬ inv.dataLen < 9 :=
  ⟨UInt64.not_lt.mpr (UInt64.le_trans (by decide) len), UInt64.not_lt.mpr len⟩

/-- Two disjoint word writes, as returned by both callee rules: both readbacks and the exact two-word footprint. -/
theorem twoWords {p q : Ptr} (v w : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (apart : spansDisjoint p 8 q 8) :
    memReadU64 (memWriteU64 (memWriteU64 mem p v) q w) p = v ∧
      memReadU64 (memWriteU64 (memWriteU64 mem p v) q w) q = w ∧
      ∀ x, ¬ inSpan p 8 x → ¬ inSpan q 8 x → memWriteU64 (memWriteU64 mem p v) q w x = mem x :=
  ⟨(memReadU64_writeU64_disjoint _ q p w hq hp (spansDisjoint_symm apart)).trans (memReadU64_writeU64_same mem p v),
    memReadU64_writeU64_same _ q w,
    fun x hx hy => (memWriteU64_outside _ q x w hq hy).trans (memWriteU64_outside mem p x v hp hx)⟩

/-- **`MintTo` callee rule**: on `[mint(W), dst(W), auth(S)]` whose guards hold as memory facts, `defaultCpiHandler`
    returns `0` and adds the amount to the supply and destination balance words (`twoWords` reads them back). -/
theorem mintTo_handler_succeeds {mint dst : CpiAccountInfo}
    (prog : isSplTokenV1Inv mem inv) (len : inv.dataLen ≥ 9) (op : mem inv.dataPtr = 7)
    (resolved : resolveDefaultCpiInfos mem inv = some (mint :: dst :: auth :: rest))
    (mintWritable : cpiCalleeIsWritable mem inv 0 mint = true) (dstWritable : cpiCalleeIsWritable mem inv 1 dst = true)
    (signed : cpiCalleeIsSigner mem inv 2 auth = true) (mintOwned : memEq32 mem mint.ownerPtr inv.progKeyPtr = true)
    (dstOwned : memEq32 mem dst.ownerPtr inv.progKeyPtr = true) (mintSize : mint.dataLen = 82)
    (dstSize : dst.dataLen = 165) (mintInit : mem (mint.dataPtr + 45) = 1) (authSome : memReadU32 mem mint.dataPtr = 1)
    (authKey : memEq32 mem (mint.dataPtr + 4) auth.keyPtr = true) (dstInit : mem (dst.dataPtr + 108) = 1)
    (dstMint : memEq32 mem dst.dataPtr mint.keyPtr = true)
    (supply : (memReadU64 mem (mint.dataPtr + 36)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64)
    (credit : (memReadU64 mem (dst.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64) :
    defaultCpiHandler mem inv = (0, memWriteU64 (memWriteU64 mem (mint.dataPtr + 36)
      (memReadU64 mem (mint.dataPtr + 36) + memReadU64 mem (inv.dataPtr + 1))) (dst.dataPtr + 64)
      (memReadU64 mem (dst.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1))) := by
  obtain ⟨sys, tok⟩ := isSplTokenV1Inv_flags prog
  obtain ⟨len1, len9⟩ := lens len
  have noWrap := UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr supply)
  have noWrap' := UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr credit)
  unfold defaultCpiHandler
  simp only [sys, tok, len1, len9, op, resolved, mintWritable, dstWritable, signed, mintOwned, dstOwned, mintSize,
    dstSize, mintInit, authSome, authKey, dstInit, dstMint, noWrap, noWrap', Bool.not_true, Bool.or_self,
    Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true, decide_false, ↓reduceIte,
    show ((7 : UInt8) == 3) = false by decide, show ((7 : UInt8) == 12) = false by decide]

/-- **`Burn` callee rule** (owner path, no matching delegate): on `[src(W), mint(W), auth(S)]` whose guards hold as
    memory facts, `defaultCpiHandler` returns `0` and subtracts the amount from the source balance and supply words. -/
theorem burn_handler_succeeds {src mint : CpiAccountInfo}
    (prog : isSplTokenV1Inv mem inv) (len : inv.dataLen ≥ 9) (op : mem inv.dataPtr = 8)
    (resolved : resolveDefaultCpiInfos mem inv = some (src :: mint :: auth :: rest))
    (srcWritable : cpiCalleeIsWritable mem inv 0 src = true) (mintWritable : cpiCalleeIsWritable mem inv 1 mint = true)
    (signed : cpiCalleeIsSigner mem inv 2 auth = true) (srcOwned : memEq32 mem src.ownerPtr inv.progKeyPtr = true)
    (mintOwned : memEq32 mem mint.ownerPtr inv.progKeyPtr = true) (srcSize : src.dataLen = 165)
    (mintSize : mint.dataLen = 82) (mintInit : mem (mint.dataPtr + 45) = 1) (srcInit : mem (src.dataPtr + 108) = 1)
    (nonNative : memReadU32 mem (src.dataPtr + 109) = 0) (srcMint : memEq32 mem src.dataPtr mint.keyPtr = true)
    (owner : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true)
    (noDelegate : (memReadU32 mem (src.dataPtr + 72) == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr) = false)
    (debit : (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat)
    (supply : (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (mint.dataPtr + 36)).toNat) :
    defaultCpiHandler mem inv = (0, memWriteU64 (memWriteU64 mem (src.dataPtr + 64)
      (memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1))) (mint.dataPtr + 36)
      (memReadU64 mem (mint.dataPtr + 36) - memReadU64 mem (inv.dataPtr + 1))) := by
  obtain ⟨sys, tok⟩ := isSplTokenV1Inv_flags prog
  obtain ⟨len1, len9⟩ := lens len
  have covered := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr debit)
  have covered' := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr supply)
  unfold defaultCpiHandler
  simp only [sys, tok, len1, len9, op, resolved, srcWritable, mintWritable, signed, srcOwned, mintOwned, srcSize,
    mintSize, mintInit, srcInit, nonNative, srcMint, owner, noDelegate, covered, covered', Bool.not_true,
    Bool.or_self, Bool.false_eq_true, Bool.false_and, bne_self_eq_false, beq_self_eq_true, decide_false, ↓reduceIte,
    show ((8 : UInt8) == 3) = false by decide, show ((8 : UInt8) == 12) = false by decide,
    show ((8 : UInt8) == 7) = false by decide]

/-! ### 2. `tryFindProgramAddress` -/

/-- A canonical bump witness: `bump` derives the off-curve `digest` and every larger bump derives an on-curve one. -/
structure CanonicalBump (seeds programId digest : List UInt8) (bump : UInt8) : Prop where
  positive : 1 ≤ bump.toNat
  derived : digest = Sha256.hash (seeds ++ [bump] ++ programId ++ pdaMarkerBytes)
  offCurve : Ed25519.isOffCurveBytes digest = true
  highest : ∀ b : Nat, bump.toNat < b → b ≤ 255 →
    Ed25519.isOffCurveBytes (Sha256.hash (seeds ++ [UInt8.ofNat b] ++ programId ++ pdaMarkerBytes)) = false

/-- The downward bump search returns exactly the canonical witness. -/
theorem tryFindPda_of_canonical {seeds programId digest : List UInt8} {bump : UInt8}
    (w : CanonicalBump seeds programId digest bump) : tryFindPda seeds programId = some (digest, bump) := by
  have top : bump.toNat ≤ 255 := Nat.le_of_lt_succ bump.toNat_lt
  have clash {d : List UInt8} {b : UInt8} (e : d = Sha256.hash (seeds ++ [b] ++ programId ++ pdaMarkerBytes))
      (off : Ed25519.isOffCurveBytes d = true) (on : Ed25519.isOffCurveBytes
        (Sha256.hash (seeds ++ [UInt8.ofNat b.toNat] ++ programId ++ pdaMarkerBytes)) = false) : False := by
    rw [UInt8.ofNat_toNat, ← e, off] at on
    cases on
  cases h : tryFindPda seeds programId with
  | none => exact (clash w.derived w.offCurve (tryFindPda_none_spec seeds programId h bump.toNat w.positive top)).elim
  | some r =>
    obtain ⟨d, b⟩ := r
    obtain ⟨_, le, derived, _, off, highest⟩ := tryFindPda_some_spec seeds programId h
    obtain rfl : b = bump := UInt8.toNat_inj.mp (Nat.le_antisymm
      (Nat.le_of_not_lt fun lt => clash derived off (w.highest b.toNat lt le))
      (Nat.le_of_not_lt fun lt => clash w.derived w.offCurve (highest bump.toNat lt top)))
    rw [derived, w.derived]

/-- **`tryFindProgramAddress` forward rule**: from decoded seeds and a canonical bump witness the syscall returns
    `0`, writes the digest to `addressPtr` and the bump to `bumpPtr`, and touches no other byte. -/
theorem tryFindProgramAddress_succeeds {s : SvmState} {seedsPtr seedsLen programIdPtr addressPtr bumpPtr : UInt64}
    {seeds digest : List UInt8} {bump : UInt8} (prog : programIdPtr ≠ 0) (count : seedsLen < MAX_PDA_SEEDS)
    (aligned : seedsLen = 0 ∨ (seedsPtr ≠ 0 ∧ seedsPtr.toNat % 8 = 0))
    (decoded : decodeSignerSeedGroup s.mem seedsPtr seedsLen.toNat = some seeds)
    (canonical : CanonicalBump seeds (s.readBytes programIdPtr 32) digest bump)
    (addr : addressPtr ≠ 0) (out : bumpPtr ≠ 0) (noWrap : addressPtr.toNat + 32 ≤ 2 ^ 64)
    (apart : bumpPtr.toNat < addressPtr.toNat ∨ addressPtr.toNat + 32 ≤ bumpPtr.toNat) :
    TxForward.TxExecution (fun x => inSpan addressPtr 32 x ∨ inSpan bumpPtr 1 x)
      (tryFindProgramAddress seedsPtr seedsLen programIdPtr addressPtr bumpPtr) s fun rc t =>
      rc = 0 ∧ t.readBytes addressPtr 32 = digest ∧ t.readU8 bumpPtr = bump := by
  obtain ⟨t, run, address, bumped, -, -⟩ := ((sysTryFindProgramAddress_spec seedsPtr seedsLen programIdPtr addressPtr
    bumpPtr s).2 seeds prog (UInt64.le_of_lt count) aligned decoded).2 digest bump count addr out apart
    (tryFindPda_of_canonical canonical) noWrap
  exact ⟨0, t, .of_meta run
    (fun x hx => WritesWithin.tryFindProgramAddress _ _ _ _ _ noWrap s 0 t run x fun h => hx (.inr h))
    (Nat.le_of_eq (congrArg UInt64.toNat (tryFindProgramAddress_preservesStackSp _ _ _ _ _ s 0 t run)))
    (tryFindProgramAddress_preservesMeta _ _ _ _ _), rfl, address, bumped⟩

/-! ### 3. Lamport-writing exit steps -/

/-- The lamport words and the data buffers of the dirty slots: the footprint of a lamport-moving transaction. -/
def dirtySlots (S : LocalTxSetup c ms sg ix pid) (dirty : List (Fin ms.length)) (x : Ptr) : Prop :=
  (∃ i ∈ dirty, inSpan (S.slots.slotPtr i.val + ABI.accLamportsOffset) 8 x) ∨ dirtyData S.slots dirty x

/-- A `dirtySlots` byte lies in the padded extent of a dirty slot, in its lamport word or from its data on. -/
private theorem dirtySlots_span (S : LocalTxSetup c ms sg ix pid) {x : Ptr} (h : dirtySlots S dirty x) :
    ∃ j ∈ dirty, (S.slots.slotPtr j.val).toNat + 72 ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr j.val).toNat + 88 +
      (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ∧
      (x.toNat < (S.slots.slotPtr j.val).toNat + 80 ∨ (S.slots.slotPtr j.val).toNat + 88 ≤ x.toNat) := by
  rcases h with ⟨j, hj, lower, upper⟩ | ⟨j, hj, -, lower, upper⟩
  · have info := S.slots.slot_info (S.nonDup j)
    have word : ABI.accLamportsOffset.toNat = 72 ∧ (8 : UInt64).toNat = 8 := ⟨rfl, rfl⟩
    rw [u64_add_toNat_noWrap (show _ + ABI.accLamportsOffset.toNat < _ by omega)] at lower upper
    exact ⟨j, hj, by omega, by omega, by omega⟩
  · obtain ⟨k, hk, e⟩ := List.mem_map.mp hj
    cases Fin.ext e
    have info := S.slots.slot_info (S.nonDup j)
    unfold TxSlotBundle.dataPtr at lower upper
    rw [dataPtr_toNat_of_lt (by omega)] at lower upper
    exact ⟨j, hk, by omega, by omega, by omega⟩

/-- Header bytes `[lo, hi)` of slot `i` survive a `dirtySlots` frame, on a dirty slot outside its lamport word. -/
private theorem header_kept (S : LocalTxSetup c ms sg ix pid) (frame : MemStackOr S.slots.sPre t (dirtySlots S dirty))
    (i : Fin ms.length) {lo hi : Nat} (fit : hi ≤ 88) (apart : i ∈ dirty → hi ≤ 72 ∨ 80 ≤ lo) {x : Ptr}
    (above : (S.slots.slotPtr i.val).toNat + lo ≤ x.toNat) (below : x.toNat < (S.slots.slotPtr i.val).toNat + hi) :
    t.mem x = S.slots.sPre.mem x := by
  have info := S.slots.slot_info (S.nonDup i)
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine frame x fun h => h.elim (fun _ => by omega) fun h => ?_
  obtain ⟨j, hj, lower, upper, gap⟩ := dirtySlots_span S h
  obtain rfl | e := Decidable.em (j = i)
  · exact (apart hj).elim (fun _ => by omega) fun _ => by omega
  · have slots := S.slotDisjoint e
    unfold SlotDisjoint at slots
    omega

/-- Owner and data length survive a `dirtySlots` frame, so every live writable slot is read back exactly. -/
theorem readback_of_dirtySlots (S : LocalTxSetup c ms sg ix pid)
    (frame : MemStackOr S.slots.sPre t (dirtySlots S dirty)) {i : Fin ms.length}
    (hw : metaIsWritable ms (S.slots.key i) = true)
    (live : t.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) ≠ 0) : SlotReadback S.slots t i := by
  have info := S.slots.slot_info (S.nonDup i)
  have owner : (AccountView.ownerPtr (S.slots.slotPtr i.val)).toNat = (S.slots.slotPtr i.val).toNat + 40 :=
    u64_add_toNat_noWrap (show _ + 40 < _ by omega)
  have len : (S.slots.slotPtr i.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr i.val).toNat + 80 :=
    u64_add_toNat_noWrap (show _ + 80 < _ by omega)
  have width : (32 : UInt64).toNat = 32 ∧ (8 : UInt64).toNat = 8 := ⟨rfl, rfl⟩
  refine readback_of_fields (S.writableSlot hw) live ?_ ?_
  · exact (readPubkey_eq_of_memEqRange (by omega) fun x ⟨lower, upper⟩ => header_kept S frame i (lo := 40) (hi := 72)
      (by omega) (fun _ => .inl (Nat.le_refl _)) (by omega) (by omega)).trans info.2.2.2.2.1
  · rw [readU64_eq_of_memEqRange (s2 := S.slots.sPre) (by omega) fun x ⟨lower, upper⟩ => header_kept S frame i
      (lo := 80) (hi := 88) (by omega) (fun _ => .inr (Nat.le_refl _)) (by omega) (by omega)]
    rw [info.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- Every key outside the dirty slots keeps its defaulted view: lamports, data, owner and executable bit. -/
theorem view_of_dirtySlots (S : LocalTxSetup c ms sg ix pid)
    (frame : MemStackOr S.slots.sPre t (dirtySlots S dirty))
    (live : ∀ k ∉ dirty.map fun i => S.slots.key i,
      metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) :
    CleanView S.slots dirty t := by
  intro k clean
  by_cases new : c.accts k = none ∧ metaIsWritable ms k = true
  · obtain ⟨m, hm, hk⟩ := List.any_eq_true.mp new.2
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    obtain rfl : ms[j].key = k := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hk).1
    let jF : Fin ms.length := ⟨j, hj⟩
    have hReap := commitTx_slot_reaped_of_mem_agree c ms sg ix pid t S.bounds new.1 new.2 hj rfl
      (S.slots.hNonDup jF (S.nonDup jF)) fun x lower upper =>
        header_kept S frame jF (lo := 72) (hi := 80) (by decide)
          (fun hd => absurd (show S.slots.key jF ∈ _ from List.mem_map_of_mem hd) clean)
          (by simpa [TxSlotBundle.slotPtr, TxSlotBundle.specs] using lower)
          (by simpa [TxSlotBundle.slotPtr, TxSlotBundle.specs] using upper)
    unfold Chain.acctOrEmpty
    rw [hReap, new.1]
  · have sub : ∀ x, dirtySlots S dirty x → S.slots.inDirtySlots (dirty.map Fin.val) x := fun x h => by
      obtain ⟨j, hj, lower, upper, -⟩ := dirtySlots_span S h
      refine ⟨j, List.mem_map_of_mem hj, S.nonDup j, ?_⟩
      unfold inSlotFull inSpanNat
      omega
    unfold Chain.acctOrEmpty
    rw [S.slots.commitTx_untouched_of_memStackOr rfl (frame.weaken sub) (key := k)
      (fun i _ hk hd => by
        obtain ⟨j, hj, e⟩ := List.mem_map.mp hd
        cases Fin.ext e
        exact clean (hk ▸ List.mem_map_of_mem hj))
      (fun none => Bool.eq_false_iff.mpr fun w => new ⟨none, w⟩)
      (fun hw a ha => live k clean hw a ha)]

/-- The lamport word of a canonical slot: exact address arithmetic, no wrap, and above the stack. -/
theorem lamportsField {n : Nat} {b : TxSlotBundle c ms sg ix pid n} {k : Nat} {hk : k < n} (h : SlotFacts b k hk) :
    (b.slotPtr k + ABI.accLamportsOffset).toNat = (b.slotPtr k).toNat + 72 ∧
      (b.slotPtr k + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (b.slotPtr k + ABI.accLamportsOffset).toNat := by
  have fits := h.fits
  have above := stackHi_le_of_accLo h.above
  have word : ABI.accLamportsOffset.toNat = 72 := rfl
  rw [u64_add_toNat_noWrap (show _ + ABI.accLamportsOffset.toNat < _ by omega)]
  omega

end LeanSVM.Verify.ConstructiveTokenOpsAuto
