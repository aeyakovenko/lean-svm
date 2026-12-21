import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.QueryDecode
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslIxOpt

Deliverable for `lean-svm#128` Item `#28` — Optional Trailing Instruction Fields:
1. **Declarative `Query` combinators** (directly usable inside `VerifiedHandler`,
   `VerifiedHandler2`, `VerifiedHandlerN`, `VerifiedCpiHandler2`, etc., for ANY instruction length
   `≥ 0`, including short slices such as 1-byte `[0x42]` and 9B vs ≥17B Deposit/Withdraw):
   - `ixOptU8 off default` (reads `Query.argByteAt off` iff `off + 1 ≤ ix.len`, else `default`)
   - `ixOptU64 off default` (reads `Query.argAt off` iff `off + 8 ≤ ix.len`, else `default`)
   - `ixOptPubkey off default` (reads `argPubkeyAt off` iff `off + 32 ≤ ix.len`, else `default`)
   All with unconditional `bounded`, exact `eval` equivalence, and `SvmState` frame lemmas.
2. **General `IxReader` combinator** (`IxReader.pure`, `IxReader.bind`, `Monad IxReader`,
   `IxReader.ixLen`, `IxReader.require`, `IxReader.optU8`, `IxReader.optU16`, `IxReader.optU32`,
   `IxReader.optU64`, `IxReader.optPubkey`, `IxReader.run_frame`) backed by `IxSliceMatches`
   (`IxSliceMatches.of_slotBundle`, `IxSliceMatches.of_memStackOr`) for arbitrary `ix.size ≥ 0`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslIxOpt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.TxForward

/-! ### 1. Declarative `Query` Optional Trailing Instruction-Field Combinators -/

section QueryIxOpt
variable {ι : Type} {l : Nat}

/-- Optional trailing `UInt8` instruction field at offset `off` with explicit `default` when
    `ix.len < off + 1` (works for ANY instruction length `≥ 0`, including 1-byte slices!). -/
@[inline] def ixOptU8 (off : UInt64) (default : UInt8) : Query ι l UInt8 :=
  Query.ixLen >>= fun len =>
    Query.branch (off < len)
      (Query.argByteAt off)
      (Pure.pure default)

/-- `ixOptU8` is unconditionally bounded for every instruction buffer length `≥ 0`. -/
theorem ixOptU8_bounded (off : UInt64) (default : UInt8) (x : Query.Inputs ι) :
    (ixOptU8 (l := l) off default).bounded x := by
  refine ⟨trivial, fun len hLen => ?_⟩
  simp only [Query.ixLen, Except.ok.injEq] at hLen
  subst hLen
  dsimp only [Query.branch]
  split
  · rename_i hLt
    have hOffLt : off.toNat < x.ix.size := by
      have h' := UInt64.lt_iff_toNat_lt.mp (decide_eq_true_eq.mp hLt)
      rw [UInt64.toNat_ofNat'] at h'
      exact Nat.lt_of_lt_of_le h' (Nat.mod_le _ _)
    change off.toNat + 1 ≤ x.ix.size
    omega
  · trivial

/-- Exact pure semantics of `ixOptU8` for ANY instruction buffer (`x.ix.size < 2 ^ 64`):
    returns `byteArrayRead x.ix off.toNat` iff `off.toNat + 1 ≤ x.ix.size`, else `default`. -/
theorem ixOptU8_eval (off : UInt64) (default : UInt8) (x : Query.Inputs ι)
    (hSmall : x.ix.size < 2 ^ 64) :
    (ixOptU8 (l := l) off default).eval x =
      .ok (if off.toNat + 1 ≤ x.ix.size then byteArrayRead x.ix off.toNat else default) := by
  have hLenNat : (UInt64.ofNat x.ix.size).toNat = x.ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]
  have hCmp : decide (off < UInt64.ofNat x.ix.size) = decide (off.toNat + 1 ≤ x.ix.size) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hLenNat]
    omega
  dsimp only [ixOptU8, Bind.bind, Query.bind, Query.branch, Query.ixLen, Query.argByteAt,
    Pure.pure, Query.pure, Except.bind]
  rw [hCmp]
  by_cases hIn : off.toNat + 1 ≤ x.ix.size
  · simp [hIn]
  · simp [hIn]

/-- Exact `run` equivalence and `SvmState` frame preservation for `ixOptU8`. -/
theorem ixOptU8_run_eq {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (dec : Query.Decodes l x p s) (off : UInt64) (default : UInt8)
    (hSmall : x.ix.size < 2 ^ 64) :
    (ixOptU8 (l := l) off default).run p s =
      .ok (if off.toNat + 1 ≤ x.ix.size then byteArrayRead x.ix off.toNat else default) s := by
  rw [(ixOptU8 (l := l) off default).valid dec (ixOptU8_bounded off default x),
    ixOptU8_eval off default x hSmall]
  rfl

/-- Optional trailing `UInt64` instruction field at offset `off` with explicit `default` when
    `ix.len < off + 8` (works for ANY minimum length `l`, e.g. 9B vs ≥17B Deposit/Withdraw!). -/
@[inline] def ixOptU64 (off default : UInt64) : Query ι l UInt64 :=
  Query.ixLen >>= fun len =>
    Query.branch (off <= off + 8 && off + 8 <= len)
      (Query.argAt off)
      (Pure.pure default)

/-- `ixOptU64` is unconditionally bounded for every instruction buffer length. -/
theorem ixOptU64_bounded (off default : UInt64) (x : Query.Inputs ι) :
    (ixOptU64 (l := l) off default).bounded x := by
  refine ⟨trivial, fun len hLen => ?_⟩
  simp only [Query.ixLen, Except.ok.injEq] at hLen
  subst hLen
  dsimp only [Query.branch]
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    have hNoWrap : (off + 8).toNat = off.toNat + 8 := by
      have hLe := UInt64.le_iff_toNat_le.mp hCond.1
      have hMax : off.toNat < 2 ^ 64 := off.toNat_lt
      rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl] at hLe ⊢
      by_cases hW : off.toNat + 8 < 2 ^ 64
      · exact Nat.mod_eq_of_lt hW
      · have hMod : (off.toNat + 8) % 2 ^ 64 = off.toNat + 8 - 2 ^ 64 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hSz := UInt64.le_iff_toNat_le.mp hCond.2
    rw [hNoWrap, UInt64.toNat_ofNat'] at hSz
    exact Nat.le_trans hSz (Nat.mod_le _ _)
  · trivial

/-- Exact pure semantics of `ixOptU64`: returns `byteArrayReadU64 x.ix off.toNat` iff
    `off.toNat + 8 ≤ x.ix.size`, otherwise `default`. -/
theorem ixOptU64_eval (off default : UInt64) (x : Query.Inputs ι)
    (hSmall : x.ix.size < 2 ^ 64) (hNoWrap : off.toNat + 8 < 2 ^ 64) :
    (ixOptU64 (l := l) off default).eval x =
      .ok (if off.toNat + 8 ≤ x.ix.size then byteArrayReadU64 x.ix off.toNat else default) := by
  have hAdd : (off + 8).toNat = off.toNat + 8 := by
    rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt hNoWrap]
  have hNoOv : decide (off ≤ off + 8) = true := by
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd]
    omega
  have hLenNat : (UInt64.ofNat x.ix.size).toNat = x.ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]
  have hCmp : decide (off + 8 ≤ UInt64.ofNat x.ix.size) = decide (off.toNat + 8 ≤ x.ix.size) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd, hLenNat]
  dsimp only [ixOptU64, Bind.bind, Query.bind, Query.branch, Query.ixLen, Query.argAt,
    Pure.pure, Query.pure, Except.bind]
  rw [hNoOv, Bool.true_and, hCmp]
  by_cases h : off.toNat + 8 ≤ x.ix.size
  · simp [h]
  · simp [h]

/-- Exact `run` equivalence and `SvmState` frame preservation for `ixOptU64`. -/
theorem ixOptU64_run_eq {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (dec : Query.Decodes l x p s) (off default : UInt64)
    (hSmall : x.ix.size < 2 ^ 64) (hNoWrap : off.toNat + 8 < 2 ^ 64) :
    (ixOptU64 (l := l) off default).run p s =
      .ok (if off.toNat + 8 ≤ x.ix.size then byteArrayReadU64 x.ix off.toNat else default) s := by
  rw [(ixOptU64 (l := l) off default).valid dec (ixOptU64_bounded off default x),
    ixOptU64_eval off default x hSmall hNoWrap]
  rfl

/-- Optional trailing `Pubkey` (32 bytes) instruction field at offset `off` with explicit `default`
    when `ix.len < off + 32`. -/
@[inline] def ixOptPubkey (off : UInt64) (default : Pubkey) : Query ι l Pubkey :=
  Query.ixLen >>= fun len =>
    Query.branch (off <= off + 32 && off + 32 <= len)
      (argPubkeyAt off)
      (Pure.pure default)

theorem ixOptPubkey_bounded (off : UInt64) (default : Pubkey) (x : Query.Inputs ι) :
    (ixOptPubkey (l := l) off default).bounded x := by
  refine ⟨trivial, fun len hLen => ?_⟩
  simp only [Query.ixLen, Except.ok.injEq] at hLen
  subst hLen
  dsimp only [Query.branch]
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    have hMax : off.toNat < 2 ^ 64 := off.toNat_lt
    have hNoWrap : off.toNat + 32 < 2 ^ 64 := by
      have hLe := UInt64.le_iff_toNat_le.mp hCond.1
      rw [UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl] at hLe
      by_cases hW : off.toNat + 32 < 2 ^ 64
      · exact hW
      · have hMod : (off.toNat + 32) % 2 ^ 64 = off.toNat + 32 - 2 ^ 64 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hAdd : (off + 32).toNat = off.toNat + 32 := by
      rw [UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt hNoWrap]
    have hSz := UInt64.le_iff_toNat_le.mp hCond.2
    rw [hAdd, UInt64.toNat_ofNat'] at hSz
    exact ⟨Nat.le_trans hSz (Nat.mod_le _ _), hNoWrap⟩
  · trivial

theorem ixOptPubkey_eval (off : UInt64) (default : Pubkey) (x : Query.Inputs ι)
    (hSmall : x.ix.size < 2 ^ 64) (hNoWrap : off.toNat + 32 < 2 ^ 64) :
    (ixOptPubkey (l := l) off default).eval x =
      .ok (if off.toNat + 32 ≤ x.ix.size then byteArrayReadPubkey x.ix off.toNat else default) := by
  have hAdd : (off + 32).toNat = off.toNat + 32 := by
    rw [UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt hNoWrap]
  have hNoOv : decide (off ≤ off + 32) = true := by
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd]
    omega
  have hLenNat : (UInt64.ofNat x.ix.size).toNat = x.ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]
  have hCmp : decide (off + 32 ≤ UInt64.ofNat x.ix.size) = decide (off.toNat + 32 ≤ x.ix.size) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd, hLenNat]
  dsimp only [ixOptPubkey, Bind.bind, Query.bind, Query.branch, Query.ixLen, argPubkeyAt,
    Pure.pure, Query.pure, Except.bind]
  rw [hNoOv, Bool.true_and, hCmp]
  by_cases h : off.toNat + 32 ≤ x.ix.size
  · simp [h]
  · simp [h]

theorem ixOptPubkey_run_eq {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (dec : Query.Decodes l x p s) (off : UInt64) (default : Pubkey)
    (hSmall : x.ix.size < 2 ^ 64) (hNoWrap : off.toNat + 32 < 2 ^ 64) :
    (ixOptPubkey (l := l) off default).run p s =
      .ok (if off.toNat + 32 ≤ x.ix.size then byteArrayReadPubkey x.ix off.toNat else default) s := by
  rw [(ixOptPubkey (l := l) off default).valid dec (ixOptPubkey_bounded off default x),
    ixOptPubkey_eval off default x hSmall hNoWrap]
  rfl

end QueryIxOpt

/-! ### 2. General `IxReader` Combinator (Works for ALL `ix.size ≥ 0`) -/

/-- Agreement between a serialized `ByteSlice` in `SvmState` and a pure `ByteArray`. -/
structure IxSliceMatches (s : SvmState) (slice : ByteSlice) (ix : ByteArray) : Prop where
  lenEq  : slice.len = UInt64.ofNat ix.size
  sizeLt : ix.size < 2 ^ 64
  span   : SpanValid slice.ptr slice.len
  byteEq : ∀ k, k < ix.size → byteArrayRead ix k = s.mem (slice.ptr + UInt64.ofNat k)

/-- Every `TxSlotBundle` satisfies `IxSliceMatches` for its serialized instruction slice. -/
theorem IxSliceMatches.of_slotBundle {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {k : Nat}
    (b : TxSlotBundle c ms sg ix pid k) :
    IxSliceMatches b.sPre b.ixSlice ix := by
  refine ⟨rfl, b.ixSlice_len_toNat ▸ b.ixSlice.len.toNat_lt, b.ixSpanValid, fun j hj => ?_⟩
  exact (TxBuilderAuto.readIxByte b j hj).symm

/-- `IxSliceMatches` is preserved across any stack-only `MemStackOr` execution. -/
theorem IxSliceMatches.of_memStackOr {s t : SvmState} {slice : ByteSlice} {ix : ByteArray}
    (hm : IxSliceMatches s slice ix) (frame : MemStackOr s t (fun _ => False)) :
    IxSliceMatches t slice ix := by
  refine ⟨hm.lenEq, hm.sizeLt, hm.span, fun k hk => ?_⟩
  have hLenNat : slice.len.toNat = ix.size := by
    rw [hm.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
  have hFit : (UInt64.ofNat k).toNat + 1 ≤ slice.len.toNat := by
    rw [hLenNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk hm.sizeLt)]
    omega
  have hEq := frame.readU8_outside hm.span hFit id
  exact (hm.byteEq k hk).trans hEq.symm

/-- Declarative instruction-slice reader with pure `ByteArray` `eval` and compiled `SolanaM` `run`
    (works for ALL `ix.size ≥ 0`, including `< 8` bytes). -/
structure IxReader (α : Type) where
  run   : ByteSlice → SolanaM α
  eval  : ByteArray → Except UInt64 α
  valid : ∀ {s slice ix}, IxSliceMatches s slice ix → run slice s = Query.result s (eval ix)

namespace IxReader

@[inline] def pure {α : Type} (a : α) : IxReader α :=
  ⟨fun _ => Pure.pure a, fun _ => .ok a, fun _ => rfl⟩

@[inline] def bind {α β : Type} (r : IxReader α) (f : α → IxReader β) : IxReader β :=
  ⟨fun sl => r.run sl >>= fun a => (f a).run sl,
   fun ix => r.eval ix >>= fun a => (f a).eval ix, by
    intro s sl ix hm
    simp only [Bind.bind, SolanaM.bind, r.valid hm]
    cases r.eval ix with
    | error e => rfl
    | ok a => exact (f a).valid hm⟩

instance : Monad IxReader where
  pure := IxReader.pure
  bind := IxReader.bind

/-- State-frame preservation: every `IxReader` leaves `SvmState` untouched on both `ok` and `err`. -/
theorem run_frame {α : Type} (r : IxReader α) {s slice ix} (hm : IxSliceMatches s slice ix) :
    (∀ a s', r.run slice s = .ok a s' → s' = s ∧ r.eval ix = .ok a) ∧
    (∀ e s', r.run slice s = .err e s' → s' = s ∧ r.eval ix = .error e) := by
  rw [r.valid hm]
  cases r.eval ix with
  | ok v =>
    constructor
    · intro a s' h
      cases h
      exact ⟨rfl, rfl⟩
    · intro e s' h
      cases h
  | error e =>
    constructor
    · intro a s' h
      cases h
    · intro e' s' h
      cases h
      exact ⟨rfl, rfl⟩

@[inline] def ixLen : IxReader UInt64 :=
  ⟨fun sl => Pure.pure sl.len, fun ix => .ok (UInt64.ofNat ix.size), fun hm => by
    simp only [Pure.pure, SolanaM.pure, Query.result, hm.lenEq]⟩

@[inline] def require (b : Bool) (err : UInt64) : IxReader Unit :=
  ⟨fun _ => SolanaM.require b err, fun _ => if b then .ok () else .error err, fun _ => by
    cases b
    all_goals rfl⟩

private theorem slice_loadU8 {s : SvmState} {sl : ByteSlice} {ix : ByteArray}
    (hm : IxSliceMatches s sl ix) {off : UInt64} (hFit : off.toNat + 1 ≤ ix.size) :
    loadU8 sl.ptr off s = .ok (byteArrayRead ix off.toNat) s := by
  have hLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
  have hMem : ∀ k, k < (UInt64.ofNat ix.size).toNat →
      byteArrayRead ix k = s.mem (sl.ptr + UInt64.ofNat k) := fun k hk =>
    hm.byteEq k (hLenNat ▸ hk)
  erw [(fwd_loadU8 sl.ptr off s).run]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u8_of_mem hMem (by
    rw [hLenNat]
    exact hFit)).symm

private theorem slice_loadU32 {s : SvmState} {sl : ByteSlice} {ix : ByteArray}
    (hm : IxSliceMatches s sl ix) {off : UInt64} (hFit : off.toNat + 4 ≤ ix.size) :
    loadU32 sl.ptr off s = .ok (byteArrayReadU32 ix off.toNat) s := by
  have hLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
  have hMem : ∀ k, k < (UInt64.ofNat ix.size).toNat →
      byteArrayRead ix k = s.mem (sl.ptr + UInt64.ofNat k) := fun k hk =>
    hm.byteEq k (hLenNat ▸ hk)
  have hSpan : SpanValid sl.ptr (UInt64.ofNat ix.size) := hm.lenEq ▸ hm.span
  erw [(fwd_loadU32 sl.ptr off s).run]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u32_of_mem hMem hSpan (by
    rw [hLenNat]
    exact hFit)).symm

private theorem slice_loadU64 {s : SvmState} {sl : ByteSlice} {ix : ByteArray}
    (hm : IxSliceMatches s sl ix) {off : UInt64} (hFit : off.toNat + 8 ≤ ix.size) :
    loadU64 sl.ptr off s = .ok (byteArrayReadU64 ix off.toNat) s := by
  have hLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
  have hMem : ∀ k, k < (UInt64.ofNat ix.size).toNat →
      byteArrayRead ix k = s.mem (sl.ptr + UInt64.ofNat k) := fun k hk =>
    hm.byteEq k (hLenNat ▸ hk)
  have hSpan : SpanValid sl.ptr (UInt64.ofNat ix.size) := hm.lenEq ▸ hm.span
  erw [(fwd_loadU64 sl.ptr off s).run]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u64_of_mem hMem hSpan (by
    rw [hLenNat]
    exact hFit)).symm

private theorem noWrap_of_guard {off w len : UInt64} {wn : Nat} (hwn : w.toNat = wn)
    (hSmall : wn < 2 ^ 64) (hB : (off <= off + w && off + w <= len) = true) :
    off.toNat + wn ≤ len.toNat ∧ off.toNat + wn < 2 ^ 64 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
  have hMax : off.toNat < 2 ^ 64 := off.toNat_lt
  have hNW : off.toNat + wn < 2 ^ 64 := by
    have hLe := UInt64.le_iff_toNat_le.mp hB.1
    rw [UInt64.toNat_add, hwn] at hLe
    by_cases hW : off.toNat + wn < 2 ^ 64
    · exact hW
    · have hMod : (off.toNat + wn) % 2 ^ 64 = off.toNat + wn - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hAdd : (off + w).toNat = off.toNat + wn := by
    rw [UInt64.toNat_add, hwn, Nat.mod_eq_of_lt hNW]
  have hLe2 := UInt64.le_iff_toNat_le.mp hB.2
  rw [hAdd] at hLe2
  exact ⟨hLe2, hNW⟩

/-- Optional trailing `UInt8` at offset `off` with explicit `default` (works for ANY `ix.size ≥ 0`). -/
@[inline] def optU8 (off : UInt64) (default : UInt8) : IxReader UInt8 :=
  ⟨fun sl => if off < sl.len then loadU8 sl.ptr off else Pure.pure default,
   fun ix => .ok (if off.toNat + 1 ≤ ix.size then byteArrayRead ix off.toNat else default), by
    intro s sl ix hm
    have hLenNat : sl.len.toNat = ix.size := by
      rw [hm.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
    by_cases h : off.toNat + 1 ≤ ix.size
    · have hLt : off < sl.len := by
        rw [UInt64.lt_iff_toNat_lt, hLenNat]
        omega
      simp only [hLt, h, ↓reduceIte, Query.result]
      exact slice_loadU8 hm h
    · have hNot : ¬ off < sl.len := by
        rw [UInt64.lt_iff_toNat_lt, hLenNat]
        omega
      simp only [hNot, h, ↓reduceIte, Pure.pure, SolanaM.pure, Query.result]⟩

/-- Optional trailing little-endian `UInt16` at offset `off` with explicit `default`. -/
@[inline] def optU16 (off : UInt64) (default : UInt16) : IxReader UInt16 :=
  ⟨fun sl =>
      if off <= off + 2 && off + 2 <= sl.len then do
        let b0 ← loadU8 sl.ptr off
        let b1 ← loadU8 sl.ptr (off + 1)
        Pure.pure (b0.toUInt16 ||| (b1.toUInt16 <<< 8))
      else Pure.pure default,
   fun ix => .ok (if off.toNat + 2 ≤ ix.size then
       (byteArrayRead ix off.toNat).toUInt16 ||| ((byteArrayRead ix (off.toNat + 1)).toUInt16 <<< 8)
     else default), by
    intro s sl ix hm
    have hLenNat : sl.len.toNat = ix.size := by
      rw [hm.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
    by_cases h : off.toNat + 2 ≤ ix.size
    · have hNW : off.toNat + 2 < 2 ^ 64 := Nat.lt_of_le_of_lt h hm.sizeLt
      have hAdd2 : (off + 2).toNat = off.toNat + 2 := by
        rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt hNW]
      have hAdd1 : (off + 1).toNat = off.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hC : (off <= off + 2 && off + 2 <= sl.len) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd2, hLenNat]
        omega
      have h0 := slice_loadU8 hm (off := off) (by omega)
      have h1 := slice_loadU8 hm (off := off + 1) (by
        rw [hAdd1]
        omega)
      rw [hAdd1] at h1
      simp only [hC, h, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
        h0, h1, Query.result]
    · have hNot : (off <= off + 2 && off + 2 <= sl.len) = false := by
        cases hB : (off <= off + 2 && off + 2 <= sl.len) with
        | false => rfl
        | true =>
          have hLe := (noWrap_of_guard (w := 2) (wn := 2) rfl (by decide) hB).1
          rw [hLenNat] at hLe
          exact absurd hLe h
      simp only [hNot, Bool.false_eq_true, h, ↓reduceIte, Pure.pure, SolanaM.pure, Query.result]⟩

/-- Optional trailing `UInt32` at offset `off` with explicit `default` (works for ANY `ix.size ≥ 0`). -/
@[inline] def optU32 (off : UInt64) (default : UInt32) : IxReader UInt32 :=
  ⟨fun sl => if off <= off + 4 && off + 4 <= sl.len then loadU32 sl.ptr off else Pure.pure default,
   fun ix => .ok (if off.toNat + 4 ≤ ix.size then byteArrayReadU32 ix off.toNat else default), by
    intro s sl ix hm
    have hLenNat : sl.len.toNat = ix.size := by
      rw [hm.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
    by_cases h : off.toNat + 4 ≤ ix.size
    · have hNW : off.toNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt h hm.sizeLt
      have hAdd : (off + 4).toNat = off.toNat + 4 := by
        rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt hNW]
      have hC : (off <= off + 4 && off + 4 <= sl.len) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd, hLenNat]
        omega
      simp only [hC, h, ↓reduceIte, Query.result]
      exact slice_loadU32 hm h
    · have hNot : (off <= off + 4 && off + 4 <= sl.len) = false := by
        cases hB : (off <= off + 4 && off + 4 <= sl.len) with
        | false => rfl
        | true =>
          have hLe := (noWrap_of_guard (w := 4) (wn := 4) rfl (by decide) hB).1
          rw [hLenNat] at hLe
          exact absurd hLe h
      simp only [hNot, Bool.false_eq_true, h, ↓reduceIte, Pure.pure, SolanaM.pure, Query.result]⟩

/-- Optional trailing `UInt64` at offset `off` with explicit `default` (works for ANY `ix.size ≥ 0`). -/
@[inline] def optU64 (off default : UInt64) : IxReader UInt64 :=
  ⟨fun sl => if off <= off + 8 && off + 8 <= sl.len then loadU64 sl.ptr off else Pure.pure default,
   fun ix => .ok (if off.toNat + 8 ≤ ix.size then byteArrayReadU64 ix off.toNat else default), by
    intro s sl ix hm
    have hLenNat : sl.len.toNat = ix.size := by
      rw [hm.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
    by_cases h : off.toNat + 8 ≤ ix.size
    · have hNW : off.toNat + 8 < 2 ^ 64 := Nat.lt_of_le_of_lt h hm.sizeLt
      have hAdd : (off + 8).toNat = off.toNat + 8 := by
        rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt hNW]
      have hC : (off <= off + 8 && off + 8 <= sl.len) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd, hLenNat]
        omega
      simp only [hC, h, ↓reduceIte, Query.result]
      exact slice_loadU64 hm h
    · have hNot : (off <= off + 8 && off + 8 <= sl.len) = false := by
        cases hB : (off <= off + 8 && off + 8 <= sl.len) with
        | false => rfl
        | true =>
          have hLe := (noWrap_of_guard (w := 8) (wn := 8) rfl (by decide) hB).1
          rw [hLenNat] at hLe
          exact absurd hLe h
      simp only [hNot, Bool.false_eq_true, h, ↓reduceIte, Pure.pure, SolanaM.pure, Query.result]⟩

/-- Optional trailing 32-byte `Pubkey` at offset `off` with explicit `default`. -/
@[inline] def optPubkey (off : UInt64) (default : Pubkey) : IxReader Pubkey :=
  ⟨fun sl =>
      if off <= off + 32 && off + 32 <= sl.len then do
        let w0 ← loadU64 sl.ptr off
        let w1 ← loadU64 sl.ptr (off + 8)
        let w2 ← loadU64 sl.ptr (off + 16)
        let w3 ← loadU64 sl.ptr (off + 24)
        Pure.pure ⟨w0, w1, w2, w3⟩
      else Pure.pure default,
   fun ix => .ok (if off.toNat + 32 ≤ ix.size then byteArrayReadPubkey ix off.toNat else default), by
    intro s sl ix hm
    have hLenNat : sl.len.toNat = ix.size := by
      rw [hm.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
    by_cases h : off.toNat + 32 ≤ ix.size
    · have hNW : off.toNat + 32 < 2 ^ 64 := Nat.lt_of_le_of_lt h hm.sizeLt
      have hA8 : (off + 8).toNat = off.toNat + 8 := by
        rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hA16 : (off + 16).toNat = off.toNat + 16 := by
        rw [UInt64.toNat_add, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hA24 : (off + 24).toNat = off.toNat + 24 := by
        rw [UInt64.toNat_add, show (24 : UInt64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hA32 : (off + 32).toNat = off.toNat + 32 := by
        rw [UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt hNW]
      have hC : (off <= off + 32 && off + 32 <= sl.len) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hA32, hLenNat]
        omega
      have hw0 := slice_loadU64 hm (off := off) (by omega)
      have hw1 := slice_loadU64 hm (off := off + 8) (by
        rw [hA8]
        omega)
      have hw2 := slice_loadU64 hm (off := off + 16) (by
        rw [hA16]
        omega)
      have hw3 := slice_loadU64 hm (off := off + 24) (by
        rw [hA24]
        omega)
      rw [hA8] at hw1
      rw [hA16] at hw2
      rw [hA24] at hw3
      simp only [hC, h, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
        hw0, hw1, hw2, hw3, Query.result, byteArrayReadPubkey]
    · have hNot : (off <= off + 32 && off + 32 <= sl.len) = false := by
        cases hB : (off <= off + 32 && off + 32 <= sl.len) with
        | false => rfl
        | true =>
          have hLe := (noWrap_of_guard (w := 32) (wn := 32) rfl (by decide) hB).1
          rw [hLenNat] at hLe
          exact absurd hLe h
      simp only [hNot, Bool.false_eq_true, h, ↓reduceIte, Pure.pure, SolanaM.pure, Query.result]⟩

end IxReader

end LeanSVM.Verify.DslIxOpt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslIxOpt."
