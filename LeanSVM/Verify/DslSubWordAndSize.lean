import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslSubWordAndSize

Deliverables for `lean-svm#128` Items `#20`, `#21`, and the `00:18Z` `DslEvent` nit:
1. **Item `#20` — Exact-size account check (`requireExactSize`, `requireMaxSize`,
   `ExactAccountSpec`, `withExactSizes`, `withExactSizesEv`, `withExactSizesCpi2`):**
   rejects oversize AND undersize accounts with the exact declared error code (fixing
   Governance `IAD -> 701` mismatches), with full `bounded` and `eval_ok_iff` support.
2. **Item `#21` — Sub-word `u8` / `u16` / `u32` writes + generic frame lemmas (`patchWordU8`,
   `patchWordU16`, `patchWordU32`, `putU8`, `putU16`, `putU32`):** straight-line read-modify-write
   on `LeanSVM.Writes` (0 heap, compiles via `compileEntrypointCertifiedStrict`) with generic
   self-readback and intra-word / inter-word preservation theorems for `u8`/`u16`/`u32`/`u64`/`Pubkey`.
3. **`DslEvent` nit (`VerifiedHandlerEv.nonTarget_apply_eq`, `VerifiedHandlerEv.nonTarget_unchanged`,
   `VerifiedHandlerEv.protects`):** explicit 1-line frame for `VerifiedHandlerEv`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslEvent

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler

namespace VerifiedHandlerEv
variable {ι α β : Type} {len : UInt64} {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
  {ok : Bool} {result : Pubkey → Option ChainAcct} (h : VerifiedHandlerEv ι len α β)

/-- Foreign-owner protection for `VerifiedHandlerEv` (twin of `VerifiedHandler.protects`). -/
theorem protects {owner : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result := by
  refine step.protects ?_ live
  unfold model UpdateEv.model
  cases h.toUpdateEv.evalWords x slot with
  | error => exact other
  | ok fs =>
    induction fs with
    | nil => exact other
    | cons _ _ ih => exact ⟨other, ih⟩

/-- `VerifiedHandlerEv.model` leaves every non-target key untouched in `AccountDb`. -/
theorem nonTarget_apply_eq (x : Query.Inputs ι) (slot : UInt64) (db : AccountDb) {k : Pubkey}
    (ne : k ≠ x.key h.target) : (h.model x slot).apply db k = db k := by
  unfold model UpdateEv.model
  cases h.toUpdateEv.evalWords x slot with
  | error => rfl
  | ok fs => exact Query.Update2.words_other (x.key h.target) k fs db ne

/-- Explicit 1-line non-target frame for `VerifiedHandlerEv` (twin of `VerifiedHandler.nonTarget_unchanged`). -/
theorem nonTarget_unchanged {k : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (ne : k ≠ x.key h.target)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k :=
  outcome_unchanged_of_apply_eq step (h.nonTarget_apply_eq x slot c.acctOrEmpty ne) live

end VerifiedHandlerEv

end LeanSVM.Verify.DslEvent

namespace LeanSVM.Verify.DslSubWordAndSize

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslEvent

/-! ### Section 1: Item `#20` — Exact-Size & Max-Size Account Checks -/

/-- Check that account slot `i` has exact serialized byte length `exactLen`, failing with `err`
    on BOTH undersize and oversize accounts (one single `==` check in BPF). -/
@[inline] def requireExactSize {ι : Type} {l : Nat} (i : ι) (exactLen : UInt64)
    (err : UInt64 := Err.invalidAccountData) : Query ι l Unit :=
  Query.size i >>= fun s => Query.check (s == exactLen) err

/-- Check that account slot `i` has serialized byte length `≤ maxLen`, failing with `err`
    on oversize accounts. -/
@[inline] def requireMaxSize {ι : Type} {l : Nat} (i : ι) (maxLen : UInt64)
    (err : UInt64 := Err.invalidAccountData) : Query ι l Unit :=
  Query.size i >>= fun s => Query.check (s <= maxLen) err

theorem requireExactSize_bounded {ι : Type} {l : Nat} (i : ι) (exactLen err : UInt64) (x : Query.Inputs ι) :
    (requireExactSize (l := l) i exactLen err).bounded x :=
  ⟨trivial, fun _ _ => trivial⟩

theorem requireMaxSize_bounded {ι : Type} {l : Nat} (i : ι) (maxLen err : UInt64) (x : Query.Inputs ι) :
    (requireMaxSize (l := l) i maxLen err).bounded x :=
  ⟨trivial, fun _ _ => trivial⟩

theorem requireExactSize_eval_ok_iff {ι : Type} {l : Nat} (i : ι) (exactLen err : UInt64) (x : Query.Inputs ι) :
    (requireExactSize (l := l) i exactLen err).eval x = .ok () ↔
      UInt64.ofNat (x.acct i).data.size = exactLen := by
  simp [requireExactSize, Query.size, Query.check, Query.query_bind]

theorem requireExactSize_eval_err_iff {ι : Type} {l : Nat} (i : ι) (exactLen err : UInt64) (x : Query.Inputs ι) :
    (requireExactSize (l := l) i exactLen err).eval x = .error err ↔
      UInt64.ofNat (x.acct i).data.size ≠ exactLen := by
  change (if (UInt64.ofNat (x.acct i).data.size == exactLen) = true then Except.ok ()
    else Except.error err) = Except.error err ↔ _
  cases h : (UInt64.ofNat (x.acct i).data.size == exactLen) with
  | true =>
    have hEq := beq_iff_eq.mp h
    simp [hEq]
  | false =>
    have hNe : UInt64.ofNat (x.acct i).data.size ≠ exactLen := fun hEq => by
      rw [hEq, beq_self_eq_true] at h
      cases h
    simp [hNe]

theorem requireMaxSize_eval_ok_iff {ι : Type} {l : Nat} (i : ι) (maxLen err : UInt64) (x : Query.Inputs ι) :
    (requireMaxSize (l := l) i maxLen err).eval x = .ok () ↔
      UInt64.ofNat (x.acct i).data.size ≤ maxLen := by
  simp [requireMaxSize, Query.size, Query.check, Query.query_bind]

/-- `AccountSpec` extended with an optional upper size bound `maxSize` (and exact-size constructor
    `ExactAccountSpec.exact`) rejecting oversize accounts with `errMaxSize` (default `errSize`). -/
structure ExactAccountSpec (ι : Type) extends AccountSpec ι where
  maxSize    : Option UInt64 := none
  errMaxSize : Option UInt64 := none

namespace ExactAccountSpec

variable {ι : Type} {l : Nat}

/-- Build an exact-size `ExactAccountSpec`: requires `dataLen == sz`, failing with `err` on
    BOTH undersize and oversize accounts. -/
def exact (spec : AccountSpec ι) (sz : UInt64) (err : UInt64 := spec.errSize) : ExactAccountSpec ι :=
  { spec with minSize := sz, errSize := err, maxSize := some sz, errMaxSize := some err }

/-- Effective error code for oversize rejection (`errMaxSize` if provided, else `errSize`). -/
@[inline] def oversizeErr (spec : ExactAccountSpec ι) : UInt64 :=
  spec.errMaxSize.getD spec.errSize

/-- Pure declarative semantics of an `ExactAccountSpec`. -/
structure Sat (x : Query.Inputs ι) (i : ι) (spec : ExactAccountSpec ι) : Prop where
  base    : spec.toAccountSpec.Sat x i
  maxSize : ∀ m, spec.maxSize = some m → UInt64.ofNat (x.acct i).data.size ≤ m

/-- Exact-size equality extracted from `Sat` when `maxSize = some minSize` and `minSize > 0`. -/
theorem Sat.exact_eq {x : Query.Inputs ι} {i : ι} {spec : ExactAccountSpec ι}
    (h : spec.Sat x i) (hPos : spec.minSize > 0) (hMax : spec.maxSize = some spec.minSize) :
    UInt64.ofNat (x.acct i).data.size = spec.minSize :=
  UInt64.le_antisymm (h.maxSize spec.minSize hMax) (h.base.minSize hPos)

/-- Guard-only query enforcing `maxSize` (zero overhead when `maxSize = none`). -/
@[inline] def checkMax (i : ι) (spec : ExactAccountSpec ι) : Query ι l Unit :=
  match spec.maxSize with
  | none => Pure.pure ()
  | some m => requireMaxSize i m spec.oversizeErr

/-- Full `Query` check for an `ExactAccountSpec`: checks `AccountSpec.check` plus `maxSize`. -/
@[inline] def check (i : ι) (spec : ExactAccountSpec ι) : Query ι l Unit :=
  spec.toAccountSpec.check i >>= fun _ => spec.checkMax i

theorem checkMax_bounded (i : ι) (spec : ExactAccountSpec ι) (x : Query.Inputs ι) :
    (spec.checkMax (l := l) i).bounded x := by
  unfold checkMax
  cases spec.maxSize with
  | none => trivial
  | some m => exact requireMaxSize_bounded i m spec.oversizeErr x

theorem check_bounded (i : ι) (spec : ExactAccountSpec ι) (hWf : spec.toAccountSpec.WellFormed)
    (x : Query.Inputs ι) : (spec.check (l := l) i).bounded x :=
  ⟨spec.toAccountSpec.check_bounded i hWf x, fun _ _ => spec.checkMax_bounded i x⟩

theorem check_eval_ok_iff (i : ι) (spec : ExactAccountSpec ι) (x : Query.Inputs ι) :
    (spec.check (l := l) i).eval x = .ok () ↔ spec.Sat x i := by
  unfold check checkMax
  rw [Query.query_bind]
  constructor
  · rintro ⟨_, hBase, hMax⟩
    have hSatB : spec.toAccountSpec.Sat x i := (spec.toAccountSpec.check_eval_ok_iff i x).mp hBase
    refine ⟨hSatB, fun m hm => ?_⟩
    rw [hm] at hMax
    exact (requireMaxSize_eval_ok_iff i m spec.oversizeErr x).mp hMax
  · intro hSat
    refine ⟨(), (spec.toAccountSpec.check_eval_ok_iff i x).mpr hSat.base, ?_⟩
    cases hm : spec.maxSize with
    | none => rfl
    | some m => exact (requireMaxSize_eval_ok_iff i m spec.oversizeErr x).mpr (hSat.maxSize m hm)

/-- If an account satisfies `toAccountSpec` (owner, writable, minSize, magic, tag) but exceeds
    `maxSize = some m`, `ExactAccountSpec.check` rejects with the exact `spec.oversizeErr`! -/
theorem check_rejects_oversize {i : ι} {spec : ExactAccountSpec ι} {x : Query.Inputs ι} {m : UInt64}
    (hBase : spec.toAccountSpec.Sat x i) (hMax : spec.maxSize = some m)
    (hOver : m < UInt64.ofNat (x.acct i).data.size) :
    (spec.check (l := l) i).eval x = .error spec.oversizeErr := by
  have hB : (spec.toAccountSpec.check (l := l) i).eval x = .ok () :=
    (spec.toAccountSpec.check_eval_ok_iff i x).mpr hBase
  change ((spec.toAccountSpec.check (l := l) i).eval x >>= fun _ => (spec.checkMax (l := l) i).eval x) = _
  rw [hB]
  change (spec.checkMax (l := l) i).eval x = .error spec.oversizeErr
  unfold checkMax
  rw [hMax]
  change (if decide (UInt64.ofNat (x.acct i).data.size ≤ m) = true then Except.ok ()
    else Except.error spec.oversizeErr) = Except.error spec.oversizeErr
  have hNotLe : ¬ (UInt64.ofNat (x.acct i).data.size ≤ m) := fun hLe =>
    Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp hLe) (UInt64.lt_iff_toNat_lt.mp hOver)
  simp [hNotLe]

end ExactAccountSpec

/-- Chain a list of `(slot, exactLen, errCode)` exact-size guards into a single `Query`. -/
@[inline] def requireExactSizes {ι : Type} {l : Nat} : List (ι × UInt64 × UInt64) → Query ι l Unit
  | [] => Pure.pure ()
  | (i, sz, err) :: rest => requireExactSize i sz err >>= fun _ => requireExactSizes rest

theorem requireExactSizes_bounded {ι : Type} {l : Nat} (sizes : List (ι × UInt64 × UInt64))
    (x : Query.Inputs ι) : (requireExactSizes (l := l) sizes).bounded x := by
  induction sizes with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨i, sz, err⟩
    exact ⟨requireExactSize_bounded i sz err x, fun _ _ => ih⟩

theorem requireExactSizes_eval_ok_iff {ι : Type} {l : Nat} (sizes : List (ι × UInt64 × UInt64))
    (x : Query.Inputs ι) :
    (requireExactSizes (l := l) sizes).eval x = .ok () ↔
      ∀ p ∈ sizes, UInt64.ofNat (x.acct p.1).data.size = p.2.1 := by
  induction sizes with
  | nil => simp [requireExactSizes, Pure.pure, Query.pure]
  | cons hd tl ih =>
    rcases hd with ⟨i, sz, err⟩
    unfold requireExactSizes
    rw [Query.query_bind]
    constructor
    · rintro ⟨_, h1, hRest⟩ p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hMem
      · exact (requireExactSize_eval_ok_iff i sz err x).mp h1
      · exact (ih.mp hRest) p hMem
    · intro hAll
      exact ⟨(), (requireExactSize_eval_ok_iff i sz err x).mpr (hAll (i, sz, err) List.mem_cons_self),
        ih.mpr fun p hp => hAll p (List.mem_cons_of_mem _ hp)⟩

/-- Attach exact-size account guards `(slot, exactLen, errCode)` directly to a `VerifiedHandler`
    so oversize accounts fail with the exact declared error code (e.g. `701` instead of `IAD`). -/
@[inline] def withExactSizes {ι α β : Type} {len : UInt64}
    (sizes : List (ι × UInt64 × UInt64)) (h : VerifiedHandler ι len α β) :
    VerifiedHandler ι len α β :=
  { h with read := requireExactSizes sizes >>= fun _ => h.read }

theorem withExactSizes_eval_ok_iff {ι α β : Type} {len : UInt64}
    (sizes : List (ι × UInt64 × UInt64)) (h : VerifiedHandler ι len α β)
    (x : Query.Inputs ι) (slot : UInt64) (fs : Contract.Words) :
    (withExactSizes sizes h).toUpdate.eval x slot = .ok fs ↔
      (∀ p ∈ sizes, UInt64.ofNat (x.acct p.1).data.size = p.2.1) ∧ h.toUpdate.eval x slot = .ok fs := by
  simp only [withExactSizes, VerifiedHandler.toUpdate, Query.Update.eval_ok,
    guardedRead_eval_ok_iff, Query.query_bind]
  constructor
  · rintro ⟨hIx, a, ⟨hSat, hDist, _, hS, hR⟩, b, hComp, hFs⟩
    exact ⟨(requireExactSizes_eval_ok_iff sizes x).mp hS, hIx, a, ⟨hSat, hDist, hR⟩, b, hComp, hFs⟩
  · rintro ⟨hSz, hIx, a, ⟨hSat, hDist, hR⟩, b, hComp, hFs⟩
    exact ⟨hIx, a, ⟨hSat, hDist, (), (requireExactSizes_eval_ok_iff sizes x).mpr hSz, hR⟩, b, hComp, hFs⟩

theorem withExactSizes_bounded {ι α β : Type} {len : UInt64}
    (sizes : List (ι × UInt64 × UInt64)) (h : VerifiedHandler ι len α β)
    (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) →
      (∀ p ∈ sizes, UInt64.ofNat (x.acct p.1).data.size = p.2.1) → h.read.bounded x) :
    (withExactSizes sizes h).toUpdate.Bounded :=
  (withExactSizes sizes h).bounded hWf fun x hIx hSat hDist =>
    ⟨requireExactSizes_bounded sizes x, fun _ hOk =>
      hRead x hIx hSat hDist ((requireExactSizes_eval_ok_iff sizes x).mp hOk)⟩

theorem withExactSizes_safe {ι α β : Type} {len : UInt64}
    (sizes : List (ι × UInt64 × UInt64)) (h : VerifiedHandler ι len α β)
    (hSafe : h.toUpdate.Safe) : (withExactSizes sizes h).toUpdate.Safe := by
  intro x slot fs hOk
  exact hSafe x slot fs ((withExactSizes_eval_ok_iff sizes h x slot fs).mp hOk).2

/-- Attach exact-size account guards directly to a `VerifiedHandlerEv`. -/
@[inline] def withExactSizesEv {ι α β : Type} {len : UInt64}
    (sizes : List (ι × UInt64 × UInt64)) (h : VerifiedHandlerEv ι len α β) :
    VerifiedHandlerEv ι len α β :=
  { h with read := requireExactSizes sizes >>= fun _ => h.read }

/-- Attach exact-size account guards directly to a `VerifiedCpiHandler2`. -/
@[inline] def withExactSizesCpi2 {ι α β : Type} {len : UInt64}
    (sizes : List (ι × UInt64 × UInt64)) (h : VerifiedCpiHandler2 ι len α β) :
    VerifiedCpiHandler2 ι len α β :=
  { h with read := requireExactSizes sizes >>= fun _ => h.read }

/-! ### Section 2: Item `#21` — Sub-Word `u8` / `u16` / `u32` Writes + Generic Frame Lemmas -/

/-- Replace byte `lane` (`0 ≤ lane < 8`) of a little-endian 64-bit word `orig` with `v : UInt8`.
    Compiles to straight-line BPF `and` / `shl` / `or` with zero heap allocation. -/
@[inline] def patchWordU8 (orig : UInt64) (lane : UInt64) (v : UInt8) : UInt64 :=
  let sh : UInt64 := lane <<< 3
  (orig &&& ~~~(0xFF <<< sh)) ||| (v.toUInt64 <<< sh)

/-- Replace 2 little-endian bytes starting at `lane` (`lane + 2 ≤ 8`) of `orig` with `v : UInt16`. -/
@[inline] def patchWordU16 (orig : UInt64) (lane : UInt64) (v : UInt16) : UInt64 :=
  let sh : UInt64 := lane <<< 3
  (orig &&& ~~~(0xFFFF <<< sh)) ||| (v.toUInt64 <<< sh)

/-- Replace 4 little-endian bytes starting at `lane` (`lane + 4 ≤ 8`) of `orig` with `v : UInt32`. -/
@[inline] def patchWordU32 (orig : UInt64) (lane : UInt64) (v : UInt32) : UInt64 :=
  let sh : UInt64 := lane <<< 3
  (orig &&& ~~~(0xFFFFFFFF <<< sh)) ||| (v.toUInt64 <<< sh)

/-- Write a single `UInt8` at byte `wordOff + lane` by read-modify-write of the enclosing
    8-byte word at `wordOff`, seamlessly reusing `LeanSVM.Writes` and `compileEntrypointCertifiedStrict`. -/
@[inline] def putU8 (wordOff lane origWord : UInt64) (v : UInt8) (next : LeanSVM.Writes) : LeanSVM.Writes :=
  LeanSVM.Writes.put wordOff (patchWordU8 origWord lane v) next

/-- Write a little-endian `UInt16` at byte `wordOff + lane` (`lane + 2 ≤ 8`) via `LeanSVM.Writes`. -/
@[inline] def putU16 (wordOff lane origWord : UInt64) (v : UInt16) (next : LeanSVM.Writes) : LeanSVM.Writes :=
  LeanSVM.Writes.put wordOff (patchWordU16 origWord lane v) next

/-- Write a little-endian `UInt32` at byte `wordOff + lane` (`lane + 4 ≤ 8`) via `LeanSVM.Writes`. -/
@[inline] def putU32 (wordOff lane origWord : UInt64) (v : UInt32) (next : LeanSVM.Writes) : LeanSVM.Writes :=
  LeanSVM.Writes.put wordOff (patchWordU32 origWord lane v) next

/-! #### Bit-Exact Byte-Lane Foundations (Pure Kernel) -/

private theorem u64ToLeBytes_len (w : UInt64) : (u64ToLeBytes w).length = 8 := rfl

private theorem u64ToLeBytes_getElem (w : UInt64) {k : Nat} (hk : k < 8) :
    (u64ToLeBytes w)[k]'(by
      rw [u64ToLeBytes_len]
      exact hk) = (w >>> UInt64.ofNat (8 * k)).toUInt8 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem u64_byte_getLsbD (w : UInt64) {k : Nat} (hk : k < 8) {b : Nat} (hb : b < 8) :
    ((w >>> UInt64.ofNat (8 * k)).toUInt8.toBitVec).getLsbD b = w.toBitVec.getLsbD (8 * k + b) := by
  have hMod : ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat = 8 * k := by
    simp [BitVec.toNat_umod, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
    hb, decide_true, Bool.true_and]
  change (w.toBitVec >>> ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat).getLsbD b = _
  rw [hMod, BitVec.getLsbD_ushiftRight, Nat.add_comm]

private theorem bv_getLsbD_shl {w : Nat} (a s : BitVec w) (i : Nat) :
    (a <<< s).getLsbD i = (decide (i < w) && !decide (i < s.toNat) && a.getLsbD (i - s.toNat)) := by
  change (a <<< s.toNat).getLsbD i = _
  exact BitVec.getLsbD_shiftLeft a s.toNat

private theorem u32_of_readU32_getLsbD (a : ByteArray) (off : Nat) {idx : Nat} (hIdx : idx < 32) :
    (byteArrayReadU32 a off).toBitVec.getLsbD idx =
      (byteArrayRead a (off + idx / 8)).toBitVec.getLsbD (idx % 8) := by
  unfold byteArrayReadU32
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_ofNat,
    UInt8.toBitVec_toUInt32, BitVec.getLsbD_or, bv_getLsbD_shl, BitVec.getLsbD_setWidth,
    hIdx, decide_true, Bool.true_and,
    show (8#32 % 32).toNat = 8 from rfl, show (16#32 % 32).toNat = 16 from rfl,
    show (24#32 % 32).toNat = 24 from rfl]
  have hC : idx < 8 ∨ (8 ≤ idx ∧ idx < 16) ∨ (16 ≤ idx ∧ idx < 24) ∨ (24 ≤ idx ∧ idx < 32) := by omega
  rcases hC with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
  · have hD : idx / 8 = 0 := by omega
    have hM : idx % 8 = idx := by omega
    rw [hD, hM, Nat.add_zero]
    simp [h0, show idx < 16 by omega, show idx < 24 by omega]
  · have hD : idx / 8 = 1 := by omega
    have hM : idx % 8 = idx - 8 := by omega
    rw [hD, hM, BitVec.getLsbD_of_ge _ idx (by omega)]
    simp [show ¬ (idx < 8) by omega, h1b, show idx < 24 by omega, show idx - 8 < 32 by omega]
  · have hD : idx / 8 = 2 := by omega
    have hM : idx % 8 = idx - 16 := by omega
    rw [hD, hM, BitVec.getLsbD_of_ge _ idx (by omega), BitVec.getLsbD_of_ge _ (idx - 8) (by omega)]
    simp [show ¬ (idx < 8) by omega, show ¬ (idx < 16) by omega, h2b, show idx - 16 < 32 by omega]
  · have hD : idx / 8 = 3 := by omega
    have hM : idx % 8 = idx - 24 := by omega
    rw [hD, hM, BitVec.getLsbD_of_ge _ idx (by omega), BitVec.getLsbD_of_ge _ (idx - 8) (by omega),
      BitVec.getLsbD_of_ge _ (idx - 16) (by omega)]
    simp [show ¬ (idx < 8) by omega, show ¬ (idx < 16) by omega, show ¬ (idx < 24) by omega,
      show idx - 24 < 32 by omega]

private theorem u64_of_readU64_getLsbD (a : ByteArray) (off : Nat) {idx : Nat} (hIdx : idx < 64) :
    (byteArrayReadU64 a off).toBitVec.getLsbD idx =
      (byteArrayRead a (off + idx / 8)).toBitVec.getLsbD (idx % 8) := by
  unfold byteArrayReadU64
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat,
    UInt32.toBitVec_toUInt64, BitVec.getLsbD_or, bv_getLsbD_shl, BitVec.getLsbD_setWidth,
    hIdx, decide_true, Bool.true_and, show (32#64 % 64).toNat = 32 from rfl]
  by_cases h32 : idx < 32
  · simp only [h32, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
    exact u32_of_readU32_getLsbD a off h32
  · have hGe : 32 ≤ idx := Nat.le_of_not_gt h32
    rw [BitVec.getLsbD_of_ge _ idx (by omega)]
    simp only [h32, decide_false, Bool.not_false, Bool.true_and, Bool.false_or,
      show idx - 32 < 64 by omega, decide_true]
    rw [u32_of_readU32_getLsbD a (off + 4) (by omega),
      show off + 4 + (idx - 32) / 8 = off + idx / 8 by omega,
      show (idx - 32) % 8 = idx % 8 by omega]

private theorem patchWord_byte_spec (orig : UInt64) (lane width : Nat) (mask val : UInt64)
    (hLane : lane + width ≤ 8) (hWPos : 0 < width)
    (hMask : ∀ b, b < 64 → mask.toBitVec.getLsbD b = decide (b < 8 * width))
    (hValHi : ∀ b, 8 * width ≤ b → b < 64 → val.toBitVec.getLsbD b = false)
    {k : Nat} (hk : k < 8) :
    let sh : UInt64 := UInt64.ofNat lane <<< 3
    let patched := (orig &&& ~~~(mask <<< sh)) ||| (val <<< sh)
    ((patched >>> UInt64.ofNat (8 * k)).toUInt8) =
      if lane ≤ k ∧ k < lane + width then (val >>> UInt64.ofNat (8 * (k - lane))).toUInt8
      else (orig >>> UInt64.ofNat (8 * k)).toUInt8 := by
  dsimp only
  have hShNat : (UInt64.ofNat lane <<< 3).toNat = 8 * lane := by
    have hL : (UInt64.ofNat lane).toNat = lane := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat = 3 from rfl, hL]
    have hMod : 3 % 64 = 3 := by decide
    rw [hMod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hShMod : (((UInt64.ofNat lane).toBitVec <<< (UInt64.toBitVec 3 % 64)) % 64).toNat = 8 * lane := by
    rw [← UInt64.toBitVec_shiftLeft, BitVec.toNat_umod, UInt64.toNat_toBitVec, hShNat]
    have h64 : (64 : BitVec 64).toNat = 64 := rfl
    rw [h64, Nat.mod_eq_of_lt (by omega)]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [u64_byte_getLsbD _ hk hb]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
    UInt64.toBitVec_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    bv_getLsbD_shl, hShMod,
    show 8 * k + b < 64 by omega, decide_true, Bool.true_and]
  split
  · next hIn =>
    have hLt : ¬ (8 * k + b < 8 * lane) := by omega
    have hSub : 8 * (k - lane) + b < 8 * width := by omega
    rw [u64_byte_getLsbD _ (by omega) hb, hMask _ (by omega)]
    simp only [hLt, decide_false, Bool.not_false, Bool.true_and,
      show 8 * k + b - 8 * lane = 8 * (k - lane) + b by omega,
      hSub, decide_true, Bool.not_true, Bool.and_false, Bool.false_or]
  · next hOut =>
    rw [u64_byte_getLsbD _ hk hb]
    by_cases hLt : 8 * k + b < 8 * lane
    · simp [hLt]
    · have hGeW : 8 * width ≤ 8 * k + b - 8 * lane := by omega
      rw [hMask _ (by omega), hValHi _ hGeW (by omega)]
      simp [hLt, show ¬ (8 * k + b - 8 * lane < 8 * width) by omega]

private theorem patch_word_byte_general (a : ByteArray) (wordOff lane width : Nat)
    (mask val : UInt64) (hFit : wordOff + 8 ≤ a.size) (hLane : lane + width ≤ 8) (hWPos : 0 < width)
    (hMask : ∀ b, b < 64 → mask.toBitVec.getLsbD b = decide (b < 8 * width))
    (hValHi : ∀ b, 8 * width ≤ b → b < 64 → val.toBitVec.getLsbD b = false) (j : Nat) :
    let orig := byteArrayReadU64 a wordOff
    let sh : UInt64 := UInt64.ofNat lane <<< 3
    let patched := (orig &&& ~~~(mask <<< sh)) ||| (val <<< sh)
    byteArrayRead (patch a wordOff (u64ToLeBytes patched)) j =
      if wordOff + lane ≤ j ∧ j < wordOff + lane + width then
        (val >>> UInt64.ofNat (8 * (j - (wordOff + lane)))).toUInt8
      else byteArrayRead a j := by
  dsimp only
  let patched : UInt64 := (byteArrayReadU64 a wordOff &&& ~~~(mask <<< (UInt64.ofNat lane <<< 3))) |||
    (val <<< (UInt64.ofNat lane <<< 3))
  change byteArrayRead (patch a wordOff (u64ToLeBytes patched)) j = _
  by_cases hJ : j < a.size
  · rw [patch_byte hJ]
    by_cases hW : wordOff ≤ j ∧ j < wordOff + 8
    · have hk : j - wordOff < 8 := by omega
      have hLen : j - wordOff < (u64ToLeBytes patched).length := by
        rw [u64ToLeBytes_len]
        exact hk
      simp only [hW.1, ↓reduceIte, List.getElem?_eq_getElem hLen, Option.getD_some]
      rw [u64ToLeBytes_getElem patched hk, patchWord_byte_spec _ lane width mask val hLane hWPos hMask hValHi hk]
      split
      · next hIn =>
        have hIn' : wordOff + lane ≤ j ∧ j < wordOff + lane + width := by omega
        rw [ite_eq_left_iff.mpr fun h => absurd hIn' h,
          show j - wordOff - lane = j - (wordOff + lane) by omega]
      · next hOut =>
        have hOut' : ¬ (wordOff + lane ≤ j ∧ j < wordOff + lane + width) := by omega
        simp only [hOut', ↓reduceIte]
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro b hb
        rw [u64_byte_getLsbD _ hk hb, u64_of_readU64_getLsbD a wordOff (by omega)]
        have hDiv : (8 * (j - wordOff) + b) / 8 = j - wordOff := by omega
        have hMod : (8 * (j - wordOff) + b) % 8 = b := by omega
        rw [hDiv, hMod, show wordOff + (j - wordOff) = j by omega]
    · have hOut' : ¬ (wordOff + lane ≤ j ∧ j < wordOff + lane + width) := by omega
      simp only [hOut', ↓reduceIte]
      by_cases hGe : wordOff ≤ j
      · have hNone : (u64ToLeBytes patched)[j - wordOff]? = none := List.getElem?_eq_none (by
          rw [u64ToLeBytes_len]
          omega)
        simp only [hGe, ↓reduceIte, hNone, Option.getD_none, byteArrayRead, hJ, ↓reduceDIte]
      · simp only [hGe, ↓reduceIte, byteArrayRead, hJ, ↓reduceDIte]
  · have hOut' : ¬ (wordOff + lane ≤ j ∧ j < wordOff + lane + width) := by omega
    simp only [hOut', ↓reduceIte, byteArrayRead, patch_size, hJ, ↓reduceDIte]

/-! #### Public Generic Frame Lemmas for `putU8`, `putU16`, `putU32` -/

/-- **MASTER BYTE LEMMA (`patchU8_byte`)**: Patching `wordOff` with `patchWordU8` sets byte
    `wordOff + lane` to `v` and leaves EVERY other byte `j ≠ wordOff + lane` unchanged! -/
theorem patchU8_byte (a : ByteArray) (wordOff lane : Nat) (v : UInt8)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane < 8) (j : Nat) :
    byteArrayRead (patch a wordOff (u64ToLeBytes (patchWordU8 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) j =
      if j = wordOff + lane then v else byteArrayRead a j := by
  have hM : ∀ b, b < 64 → (0xFF : UInt64).toBitVec.getLsbD b = decide (b < 8 * 1) := by
    intro b hb
    revert b
    decide
  have hV : ∀ b, 8 * 1 ≤ b → b < 64 → v.toUInt64.toBitVec.getLsbD b = false := fun b h1 h2 => by
    simp only [UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth, h2, decide_true, Bool.true_and]
    exact BitVec.getLsbD_of_ge v.toBitVec b (by omega)
  have h := patch_word_byte_general a wordOff lane 1 0xFF v.toUInt64 hFit (by omega) (by decide) hM hV j
  dsimp only [patchWordU8] at h ⊢
  rw [h]
  by_cases hEq : j = wordOff + lane
  · subst hEq
    simp [show wordOff + lane ≤ wordOff + lane ∧ wordOff + lane < wordOff + lane + 1 by omega]
  · simp [hEq, show ¬ (wordOff + lane ≤ j ∧ j < wordOff + lane + 1) by omega]

theorem putU8_read_self (a : ByteArray) (wordOff lane : Nat) (v : UInt8)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane < 8) :
    byteArrayRead (patch a wordOff (u64ToLeBytes (patchWordU8 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) (wordOff + lane) = v := by
  rw [patchU8_byte a wordOff lane v hFit hLane (wordOff + lane), ite_eq_left_iff.mpr fun h => absurd rfl h]

theorem putU8_read_other_byte (a : ByteArray) (wordOff lane : Nat) (v : UInt8)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane < 8) {j : Nat} (hNe : j ≠ wordOff + lane) :
    byteArrayRead (patch a wordOff (u64ToLeBytes (patchWordU8 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) j = byteArrayRead a j := by
  rw [patchU8_byte a wordOff lane v hFit hLane j, ite_eq_right_iff.mpr fun h => absurd h hNe]

/-- **MASTER BYTE LEMMA (`patchU16_byte`)**: Patching `wordOff` with `patchWordU16` sets bytes
    `wordOff + lane .. wordOff + lane + 1` to `v`'s LE bytes and preserves every other byte! -/
theorem patchU16_byte (a : ByteArray) (wordOff lane : Nat) (v : UInt16)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane + 2 ≤ 8) (j : Nat) :
    byteArrayRead (patch a wordOff (u64ToLeBytes (patchWordU16 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) j =
      if wordOff + lane ≤ j ∧ j < wordOff + lane + 2 then
        (v.toUInt64 >>> UInt64.ofNat (8 * (j - (wordOff + lane)))).toUInt8
      else byteArrayRead a j := by
  have hM : ∀ b, b < 64 → (0xFFFF : UInt64).toBitVec.getLsbD b = decide (b < 8 * 2) := by
    intro b hb
    revert b
    decide
  have hV : ∀ b, 8 * 2 ≤ b → b < 64 → v.toUInt64.toBitVec.getLsbD b = false := fun b h1 h2 => by
    simp only [UInt16.toBitVec_toUInt64, BitVec.getLsbD_setWidth, h2, decide_true, Bool.true_and]
    exact BitVec.getLsbD_of_ge v.toBitVec b (by omega)
  exact patch_word_byte_general a wordOff lane 2 0xFFFF v.toUInt64 hFit hLane (by decide) hM hV j

theorem putU16_read_self (a : ByteArray) (wordOff lane : Nat) (v : UInt16)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane + 2 ≤ 8) :
    byteArrayReadU16 (patch a wordOff (u64ToLeBytes (patchWordU16 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) (wordOff + lane) = v := by
  unfold byteArrayReadU16
  rw [patchU16_byte a wordOff lane v hFit hLane (wordOff + lane),
      patchU16_byte a wordOff lane v hFit hLane (wordOff + lane + 1)]
  have hIn0 : wordOff + lane ≤ wordOff + lane ∧ wordOff + lane < wordOff + lane + 2 := by omega
  have hIn1 : wordOff + lane ≤ wordOff + lane + 1 ∧ wordOff + lane + 1 < wordOff + lane + 2 := by omega
  rw [ite_eq_left_iff.mpr fun h => absurd hIn0 h,
      ite_eq_left_iff.mpr fun h => absurd hIn1 h,
      Nat.sub_self, show wordOff + lane + 1 - (wordOff + lane) = 1 by omega]
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
    UInt16.toBitVec_ofNat, BitVec.getLsbD_or, bv_getLsbD_shl, BitVec.getLsbD_setWidth,
    hb, decide_true, Bool.true_and, show (8#16 % 16).toNat = 8 from rfl]
  by_cases h8 : b < 8
  · rw [u64_byte_getLsbD v.toUInt64 (k := 0) (by decide) h8]
    simp [h8, UInt16.toBitVec_toUInt64, BitVec.getLsbD_setWidth, show b < 64 by omega]
  · have h8' : 8 ≤ b := Nat.le_of_not_gt h8
    rw [BitVec.getLsbD_of_ge _ b (by omega), u64_byte_getLsbD v.toUInt64 (k := 1) (by decide) (by omega)]
    simp [h8, show b - 8 < 16 by omega, show 8 * 1 + (b - 8) = b by omega,
      UInt16.toBitVec_toUInt64, show b < 64 by omega]

theorem putU16_read_other_byte (a : ByteArray) (wordOff lane : Nat) (v : UInt16)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane + 2 ≤ 8) {j : Nat}
    (hOut : j < wordOff + lane ∨ wordOff + lane + 2 ≤ j) :
    byteArrayRead (patch a wordOff (u64ToLeBytes (patchWordU16 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) j = byteArrayRead a j := by
  rw [patchU16_byte a wordOff lane v hFit hLane j, ite_eq_right_iff.mpr fun h => by omega]

/-- **MASTER BYTE LEMMA (`patchU32_byte`)**: Patching `wordOff` with `patchWordU32` sets bytes
    `wordOff + lane .. wordOff + lane + 3` to `v`'s LE bytes and preserves every other byte! -/
theorem patchU32_byte (a : ByteArray) (wordOff lane : Nat) (v : UInt32)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane + 4 ≤ 8) (j : Nat) :
    byteArrayRead (patch a wordOff (u64ToLeBytes (patchWordU32 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) j =
      if wordOff + lane ≤ j ∧ j < wordOff + lane + 4 then
        (v.toUInt64 >>> UInt64.ofNat (8 * (j - (wordOff + lane)))).toUInt8
      else byteArrayRead a j := by
  have hM : ∀ b, b < 64 → (0xFFFFFFFF : UInt64).toBitVec.getLsbD b = decide (b < 8 * 4) := by
    intro b hb
    revert b
    decide
  have hV : ∀ b, 8 * 4 ≤ b → b < 64 → v.toUInt64.toBitVec.getLsbD b = false := fun b h1 h2 => by
    simp only [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, h2, decide_true, Bool.true_and]
    exact BitVec.getLsbD_of_ge v.toBitVec b (by omega)
  exact patch_word_byte_general a wordOff lane 4 0xFFFFFFFF v.toUInt64 hFit hLane (by decide) hM hV j

theorem putU32_read_self (a : ByteArray) (wordOff lane : Nat) (v : UInt32)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane + 4 ≤ 8) :
    byteArrayReadU32 (patch a wordOff (u64ToLeBytes (patchWordU32 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) (wordOff + lane) = v := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [u32_of_readU32_getLsbD _ (wordOff + lane) hb,
      patchU32_byte a wordOff lane v hFit hLane (wordOff + lane + b / 8)]
  have hIn : wordOff + lane ≤ wordOff + lane + b / 8 ∧ wordOff + lane + b / 8 < wordOff + lane + 4 := by omega
  rw [ite_eq_left_iff.mpr fun h => absurd hIn h, Nat.add_sub_cancel_left]
  rw [u64_byte_getLsbD v.toUInt64 (k := b / 8) (by omega) (Nat.mod_lt b (by decide))]
  simp only [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
    show 8 * (b / 8) + b % 8 = b by omega, show b < 64 by omega, decide_true, Bool.true_and]

theorem putU32_read_other_byte (a : ByteArray) (wordOff lane : Nat) (v : UInt32)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane + 4 ≤ 8) {j : Nat}
    (hOut : j < wordOff + lane ∨ wordOff + lane + 4 ≤ j) :
    byteArrayRead (patch a wordOff (u64ToLeBytes (patchWordU32 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) j = byteArrayRead a j := by
  rw [patchU32_byte a wordOff lane v hFit hLane j, ite_eq_right_iff.mpr fun h => by omega]

/-! #### Generic Multi-Byte Field Preservation (`u16`, `u32`, `u64`, `Pubkey`) & `Contract.words` -/

theorem byteArrayReadU16_congr {a' a : ByteArray} {off : Nat}
    (h : ∀ k < 2, byteArrayRead a' (off + k) = byteArrayRead a (off + k)) :
    byteArrayReadU16 a' off = byteArrayReadU16 a off := by
  unfold byteArrayReadU16
  rw [show off = off + 0 from rfl, h 0 (by decide), h 1 (by decide)]

theorem byteArrayReadU32_congr {a' a : ByteArray} {off : Nat}
    (h : ∀ k < 4, byteArrayRead a' (off + k) = byteArrayRead a (off + k)) :
    byteArrayReadU32 a' off = byteArrayReadU32 a off := by
  unfold byteArrayReadU32
  rw [show off = off + 0 from rfl, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem byteArrayReadU64_congr {a' a : ByteArray} {off : Nat}
    (h : ∀ k < 8, byteArrayRead a' (off + k) = byteArrayRead a (off + k)) :
    byteArrayReadU64 a' off = byteArrayReadU64 a off := by
  unfold byteArrayReadU64
  rw [byteArrayReadU32_congr (off := off) (fun k hk => h k (by omega)),
      byteArrayReadU32_congr (off := off + 4) (fun k hk => by simpa [Nat.add_assoc] using h (4 + k) (by omega))]

theorem byteArrayReadPubkey_congr {a' a : ByteArray} {off : Nat}
    (h : ∀ k < 32, byteArrayRead a' (off + k) = byteArrayRead a (off + k)) :
    byteArrayReadPubkey a' off = byteArrayReadPubkey a off := by
  unfold byteArrayReadPubkey
  rw [byteArrayReadU64_congr (off := off) (fun k hk => h k (by omega)),
      byteArrayReadU64_congr (off := off + 8) (fun k hk => by simpa [Nat.add_assoc] using h (8 + k) (by omega)),
      byteArrayReadU64_congr (off := off + 16) (fun k hk => by simpa [Nat.add_assoc] using h (16 + k) (by omega)),
      byteArrayReadU64_congr (off := off + 24) (fun k hk => by simpa [Nat.add_assoc] using h (24 + k) (by omega))]

theorem putU8_preserves_other_u16 (a : ByteArray) (wordOff lane otherOff : Nat) (v : UInt8)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane < 8)
    (hDisj : otherOff + 2 ≤ wordOff + lane ∨ wordOff + lane + 1 ≤ otherOff) :
    byteArrayReadU16 (patch a wordOff (u64ToLeBytes (patchWordU8 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) otherOff = byteArrayReadU16 a otherOff :=
  byteArrayReadU16_congr fun k hk => putU8_read_other_byte a wordOff lane v hFit hLane (by omega)

theorem putU8_preserves_other_u32 (a : ByteArray) (wordOff lane otherOff : Nat) (v : UInt8)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane < 8)
    (hDisj : otherOff + 4 ≤ wordOff + lane ∨ wordOff + lane + 1 ≤ otherOff) :
    byteArrayReadU32 (patch a wordOff (u64ToLeBytes (patchWordU8 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) otherOff = byteArrayReadU32 a otherOff :=
  byteArrayReadU32_congr fun k hk => putU8_read_other_byte a wordOff lane v hFit hLane (by omega)

theorem putU8_preserves_other_u64 (a : ByteArray) (wordOff lane otherOff : Nat) (v : UInt8)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane < 8)
    (hDisj : otherOff + 8 ≤ wordOff + lane ∨ wordOff + lane + 1 ≤ otherOff) :
    byteArrayReadU64 (patch a wordOff (u64ToLeBytes (patchWordU8 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) otherOff = byteArrayReadU64 a otherOff :=
  byteArrayReadU64_congr fun k hk => putU8_read_other_byte a wordOff lane v hFit hLane (by omega)

theorem putU8_preserves_other_pubkey (a : ByteArray) (wordOff lane otherOff : Nat) (v : UInt8)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane < 8)
    (hDisj : otherOff + 32 ≤ wordOff + lane ∨ wordOff + lane + 1 ≤ otherOff) :
    byteArrayReadPubkey (patch a wordOff (u64ToLeBytes (patchWordU8 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) otherOff = byteArrayReadPubkey a otherOff :=
  byteArrayReadPubkey_congr fun k hk => putU8_read_other_byte a wordOff lane v hFit hLane (by omega)

theorem putU16_preserves_other_u32 (a : ByteArray) (wordOff lane otherOff : Nat) (v : UInt16)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane + 2 ≤ 8)
    (hDisj : otherOff + 4 ≤ wordOff + lane ∨ wordOff + lane + 2 ≤ otherOff) :
    byteArrayReadU32 (patch a wordOff (u64ToLeBytes (patchWordU16 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) otherOff = byteArrayReadU32 a otherOff :=
  byteArrayReadU32_congr fun k hk => putU16_read_other_byte a wordOff lane v hFit hLane (by omega)

theorem putU16_preserves_other_u64 (a : ByteArray) (wordOff lane otherOff : Nat) (v : UInt16)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane + 2 ≤ 8)
    (hDisj : otherOff + 8 ≤ wordOff + lane ∨ wordOff + lane + 2 ≤ otherOff) :
    byteArrayReadU64 (patch a wordOff (u64ToLeBytes (patchWordU16 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) otherOff = byteArrayReadU64 a otherOff :=
  byteArrayReadU64_congr fun k hk => putU16_read_other_byte a wordOff lane v hFit hLane (by omega)

theorem putU32_preserves_other_u32 (a : ByteArray) (wordOff lane otherOff : Nat) (v : UInt32)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane + 4 ≤ 8)
    (hDisj : otherOff + 4 ≤ wordOff + lane ∨ wordOff + lane + 4 ≤ otherOff) :
    byteArrayReadU32 (patch a wordOff (u64ToLeBytes (patchWordU32 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) otherOff = byteArrayReadU32 a otherOff :=
  byteArrayReadU32_congr fun k hk => putU32_read_other_byte a wordOff lane v hFit hLane (by omega)

theorem putU32_preserves_other_u64 (a : ByteArray) (wordOff lane otherOff : Nat) (v : UInt32)
    (hFit : wordOff + 8 ≤ a.size) (hLane : lane + 4 ≤ 8)
    (hDisj : otherOff + 8 ≤ wordOff + lane ∨ wordOff + lane + 4 ≤ otherOff) :
    byteArrayReadU64 (patch a wordOff (u64ToLeBytes (patchWordU32 (byteArrayReadU64 a wordOff)
      (UInt64.ofNat lane) v))) otherOff = byteArrayReadU64 a otherOff :=
  byteArrayReadU64_congr fun k hk => putU32_read_other_byte a wordOff lane v hFit hLane (by omega)

theorem apply_putU8_byte (db : AccountDb) (k : Pubkey) (wordOff lane : UInt64) (v : UInt8)
    (hFit : wordOff.toNat + 8 ≤ (db k).data.size) (hLane : lane.toNat < 8) (j : Nat) :
    byteArrayRead
      (((Contract.words k (putU8 wordOff lane (byteArrayReadU64 (db k).data wordOff.toNat) v
        LeanSVM.Writes.nil).words).apply db k).data) j =
      if j = wordOff.toNat + lane.toNat then v else byteArrayRead (db k).data j := by
  simp only [putU8, LeanSVM.Writes.put, LeanSVM.Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
  simpa only [UInt64.ofNat_toNat] using patchU8_byte (db k).data wordOff.toNat lane.toNat v hFit hLane j

theorem apply_putU16_read_self (db : AccountDb) (k : Pubkey) (wordOff lane : UInt64) (v : UInt16)
    (hFit : wordOff.toNat + 8 ≤ (db k).data.size) (hLane : lane.toNat + 2 ≤ 8) :
    byteArrayReadU16
      (((Contract.words k (putU16 wordOff lane (byteArrayReadU64 (db k).data wordOff.toNat) v
        LeanSVM.Writes.nil).words).apply db k).data) (wordOff.toNat + lane.toNat) = v := by
  simp only [putU16, LeanSVM.Writes.put, LeanSVM.Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
  simpa only [UInt64.ofNat_toNat] using putU16_read_self (db k).data wordOff.toNat lane.toNat v hFit hLane

theorem apply_putU32_read_self (db : AccountDb) (k : Pubkey) (wordOff lane : UInt64) (v : UInt32)
    (hFit : wordOff.toNat + 8 ≤ (db k).data.size) (hLane : lane.toNat + 4 ≤ 8) :
    byteArrayReadU32
      (((Contract.words k (putU32 wordOff lane (byteArrayReadU64 (db k).data wordOff.toNat) v
        LeanSVM.Writes.nil).words).apply db k).data) (wordOff.toNat + lane.toNat) = v := by
  simp only [putU32, LeanSVM.Writes.put, LeanSVM.Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
  simpa only [UInt64.ofNat_toNat] using putU32_read_self (db k).data wordOff.toNat lane.toNat v hFit hLane

end LeanSVM.Verify.DslSubWordAndSize

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSubWordAndSize."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslEvent.VerifiedHandlerEv.nonTarget"
