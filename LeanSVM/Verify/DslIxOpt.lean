import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.QueryDecode
import LeanSVM.Verify.IxWindow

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

/-- Optional trailing field. The width lives in the same word type as the offset.
    Only the specification projects it to a natural number. -/
@[inline] def ixOptRead {α : Type} (off w : UInt64) (read : Query ι l α)
    (default : α) : Query ι l α :=
  Query.ixLen >>= fun len =>
    Query.branch (off <= off + w && off + w <= len) read (Pure.pure default)

theorem ixOptRead_bounded {α : Type} (off w : UInt64) (read : Query ι l α)
    (default : α) (x : Query.Inputs ι)
    (hb : off.toNat + w.toNat ≤ x.ix.size → off.toNat + w.toNat < 2 ^ 64 → read.bounded x) :
    (ixOptRead off w read default).bounded x := by
  refine ⟨trivial, fun len hLen => ?_⟩
  simp only [Query.ixLen, Except.ok.injEq] at hLen
  subst hLen
  dsimp only [Query.branch]
  split
  · rename_i h
    have fit := (IxWindow.fits_iff _ _ _).mp h
    refine hb ?_ (Nat.lt_of_le_of_lt fit (UInt64.ofNat x.ix.size).toNat_lt)
    rw [UInt64.toNat_ofNat'] at fit
    exact Nat.le_trans fit (Nat.mod_le _ _)
  · trivial

/-- The decoder specifies its width in bytes. A representable end offset
    guarantees that converting this width to the executable word loses nothing. -/
theorem ixOptRead_eval {α : Type} (off : UInt64) (w : Nat) (read : Query ι l α)
    (default : α) (decode : ByteArray → Nat → α) (x : Query.Inputs ι)
    (hSmall : x.ix.size < 2 ^ 64) (hNoWrap : off.toNat + w < 2 ^ 64)
    (hr : read.eval x = .ok (decode x.ix off.toNat)) :
    (ixOptRead off (UInt64.ofNat w) read default).eval x =
      .ok (if off.toNat + w ≤ x.ix.size then decode x.ix off.toNat else default) := by
  have width : (UInt64.ofNat w).toNat = w := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega)]
  dsimp only [ixOptRead, Bind.bind, Query.bind, Query.branch, Query.ixLen, Pure.pure,
    Query.pure, Except.bind]
  rw [IxWindow.fits_decide off (UInt64.ofNat w) hSmall, width]
  by_cases h : off.toNat + w ≤ x.ix.size <;> simp [h, hr]

/-- Optional trailing `UInt64` instruction field at offset `off` with explicit `default` when
    `ix.len < off + 8` (works for ANY minimum length `l`, e.g. 9B vs ≥17B Deposit/Withdraw!). -/
@[inline] def ixOptU64 (off default : UInt64) : Query ι l UInt64 :=
  ixOptRead off 8 (Query.argAt off) default

/-- `ixOptU64` is unconditionally bounded for every instruction buffer length. -/
theorem ixOptU64_bounded (off default : UInt64) (x : Query.Inputs ι) :
    (ixOptU64 (l := l) off default).bounded x :=
  ixOptRead_bounded off 8 (Query.argAt off) default x (fun h _ => h)

/-- Exact pure semantics of `ixOptU64`: returns `byteArrayReadU64 x.ix off.toNat` iff
    `off.toNat + 8 ≤ x.ix.size`, otherwise `default`. -/
theorem ixOptU64_eval (off default : UInt64) (x : Query.Inputs ι)
    (hSmall : x.ix.size < 2 ^ 64) (hNoWrap : off.toNat + 8 < 2 ^ 64) :
    (ixOptU64 (l := l) off default).eval x =
      .ok (if off.toNat + 8 ≤ x.ix.size then byteArrayReadU64 x.ix off.toNat else default) :=
  ixOptRead_eval off 8 (Query.argAt off) default byteArrayReadU64 x hSmall hNoWrap rfl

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
  ixOptRead off 32 (argPubkeyAt off) default

theorem ixOptPubkey_bounded (off : UInt64) (default : Pubkey) (x : Query.Inputs ι) :
    (ixOptPubkey (l := l) off default).bounded x :=
  ixOptRead_bounded off 32 (argPubkeyAt off) default x (fun h hw => ⟨h, hw⟩)

theorem ixOptPubkey_eval (off : UInt64) (default : Pubkey) (x : Query.Inputs ι)
    (hSmall : x.ix.size < 2 ^ 64) (hNoWrap : off.toNat + 32 < 2 ^ 64) :
    (ixOptPubkey (l := l) off default).eval x =
      .ok (if off.toNat + 32 ≤ x.ix.size then byteArrayReadPubkey x.ix off.toNat else default) :=
  ixOptRead_eval off 32 (argPubkeyAt off) default byteArrayReadPubkey x hSmall hNoWrap rfl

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

/-- A fixed-width load needs to justify only a fully present field.
    The shared guard returns the default for both short and wrapped ranges. -/
@[inline] def ixOptRead {α : Type} (off w : UInt64) (default : α)
    (decode : ByteArray → Nat → α) (load : ByteSlice → SolanaM α)
    (valid : ∀ {s sl ix}, IxSliceMatches s sl ix → off.toNat + w.toNat ≤ ix.size →
      load sl s = .ok (decode ix off.toNat) s) : IxReader α :=
  ⟨fun sl => if off <= off + w && off + w <= sl.len then load sl else Pure.pure default,
   fun ix => .ok (if off.toNat + w.toNat ≤ ix.size then decode ix off.toNat else default), by
    intro s sl ix hm
    rw [hm.lenEq, IxWindow.fits_decide off w hm.sizeLt]
    by_cases h : off.toNat + w.toNat ≤ ix.size
    · rw [ite_eq_left (decide_eq_true_eq.mpr h), ite_eq_left h]
      exact valid hm h
    · rw [ite_eq_right (mt decide_eq_true_eq.mp h), ite_eq_right h]
      rfl⟩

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
  ixOptRead off 2 default
    (fun ix n => (byteArrayRead ix n).toUInt16 ||| ((byteArrayRead ix (n + 1)).toUInt16 <<< 8))
    (fun sl => do
      let b0 ← loadU8 sl.ptr off
      let b1 ← loadU8 sl.ptr (off + 1)
      Pure.pure (b0.toUInt16 ||| (b1.toUInt16 <<< 8))) (by
      intro s sl ix hm h
      change off.toNat + 2 ≤ ix.size at h
      have hNW : off.toNat + 2 < 2 ^ 64 := Nat.lt_of_le_of_lt h hm.sizeLt
      have hAdd1 : (off + 1).toNat = off.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have h0 := slice_loadU8 hm (off := off) (by omega)
      have h1 := slice_loadU8 hm (off := off + 1) (by rw [hAdd1]; omega)
      rw [hAdd1] at h1
      simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, h0, h1])

/-- Optional trailing `UInt32` at offset `off` with explicit `default` (works for ANY `ix.size ≥ 0`). -/
@[inline] def optU32 (off : UInt64) (default : UInt32) : IxReader UInt32 :=
  ixOptRead off 4 default byteArrayReadU32 (fun sl => loadU32 sl.ptr off)
    (fun hm h => slice_loadU32 hm h)

/-- Optional trailing `UInt64` at offset `off` with explicit `default` (works for ANY `ix.size ≥ 0`). -/
@[inline] def optU64 (off default : UInt64) : IxReader UInt64 :=
  ixOptRead off 8 default byteArrayReadU64 (fun sl => loadU64 sl.ptr off)
    (fun hm h => slice_loadU64 hm h)

/-- Optional trailing 32-byte `Pubkey` at offset `off` with explicit `default`. -/
@[inline] def optPubkey (off : UInt64) (default : Pubkey) : IxReader Pubkey :=
  ixOptRead off 32 default byteArrayReadPubkey (fun sl => do
    let w0 ← loadU64 sl.ptr off
    let w1 ← loadU64 sl.ptr (off + 8)
    let w2 ← loadU64 sl.ptr (off + 16)
    let w3 ← loadU64 sl.ptr (off + 24)
    Pure.pure ⟨w0, w1, w2, w3⟩) (by
    intro s sl ix hm h
    change off.toNat + 32 ≤ ix.size at h
    have hNW : off.toNat + 32 < 2 ^ 64 := Nat.lt_of_le_of_lt h hm.sizeLt
    have hAdd (n : UInt64) (hn : n.toNat ≤ 24) : (off + n).toNat = off.toNat + n.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have h8 : (off + 8).toNat = off.toNat + 8 := hAdd 8 (by decide)
    have h16 : (off + 16).toNat = off.toNat + 16 := hAdd 16 (by decide)
    have h24 : (off + 24).toNat = off.toNat + 24 := hAdd 24 (by decide)
    have hw0 := slice_loadU64 hm (off := off) (by omega)
    have hw1 := slice_loadU64 hm (off := off + 8) (by rw [h8]; omega)
    have hw2 := slice_loadU64 hm (off := off + 16) (by rw [h16]; omega)
    have hw3 := slice_loadU64 hm (off := off + 24) (by rw [h24]; omega)
    rw [h8] at hw1
    rw [h16] at hw2
    rw [h24] at hw3
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      hw0, hw1, hw2, hw3, byteArrayReadPubkey])

end IxReader

end LeanSVM.Verify.DslIxOpt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslIxOpt."
