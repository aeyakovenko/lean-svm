import LeanSVM.Verify.Query
import LeanSVM.Verify.TypedArrayAuto
import LeanSVM.Verify.HandlerStore
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslLoop

Declarative bounded loops over fixed-stride account sub-record tables (`SlotTable`) for
`LeanSVM.Verify.Query` and `LeanSVM.Writes`.

Reuses `TypedArrayAuto.ArrayLayout` for table geometry and `HandlerContract.Contract` for
write bounds and memory framing, eliminating offset-arithmetic duplication.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslLoop

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TypedArrayAuto

/-! ### 1. `SlotTable` Layout and Table-Level Read Bounds -/

/-- A fixed-capacity, fixed-stride sub-record table inside account role `acct`.
    Wraps `TypedArrayAuto.ArrayLayout` so header offset, stride, capacity, and 64-bit
    non-wrap bounds are inherited with zero duplication. -/
structure SlotTable (ι : Type) where
  acct : ι
  layout : ArrayLayout

namespace SlotTable

variable {ι : Type} (t : SlotTable ι)

/-- Convenience constructor with decidable non-zero stride and 64-bit total-size proofs. -/
@[inline] def mk' (acct : ι) (base stride count : Nat)
    (hStride : 0 < stride := by decide)
    (hTotal : base + count * stride < 2 ^ 64 := by decide) : SlotTable ι :=
  ⟨acct, ⟨base, stride, count, hStride, hTotal⟩⟩

@[inline] def base : Nat := t.layout.hdrSize
@[inline] def stride : Nat := t.layout.stride
@[inline] def count : Nat := t.layout.cap
@[inline] def totalSize : Nat := t.layout.totalSize
@[inline] def slotOffNat (i : Nat) : Nat := t.layout.elemOff i
@[inline] def slotOff (i : Nat) : UInt64 := UInt64.ofNat (t.slotOffNat i)
@[inline] def fieldOffNat (i off : Nat) : Nat := t.slotOffNat i + off
@[inline] def fieldOff (i off : Nat) : UInt64 := UInt64.ofNat (t.fieldOffNat i off)

/-- Account-level table fit condition: serialized data covers `[0, base + N * stride)` and
    fits within 64-bit length bounds. Proved once per handler from `AccountSpec`. -/
def FitsTable (x : Query.Inputs ι) : Prop :=
  t.totalSize ≤ (x.acct t.acct).data.size ∧ (x.acct t.acct).data.size < 2 ^ 64

theorem slotOffNat_add_stride_le {i : Nat} (hi : i < t.count) :
    t.slotOffNat i + t.stride ≤ t.totalSize := by
  have h1 : (i + 1) * t.stride ≤ t.count * t.stride := Nat.mul_le_mul_right t.stride hi
  simp only [slotOffNat, totalSize, stride, count, ArrayLayout.elemOff, ArrayLayout.totalSize] at h1 ⊢
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem fieldOffNat_add_le_totalSize {i off width : Nat}
    (hi : i < t.count) (hf : off + width ≤ t.stride) :
    t.fieldOffNat i off + width ≤ t.totalSize := by
  have hs := t.slotOffNat_add_stride_le hi
  unfold fieldOffNat
  omega

theorem fieldOffNat_lt_two_pow_64 {i off width : Nat}
    (hi : i < t.count) (hf : off + width ≤ t.stride) :
    t.fieldOffNat i off + width < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (t.fieldOffNat_add_le_totalSize hi hf) t.layout.hTotal

theorem fieldOff_toNat {i off width : Nat}
    (hi : i < t.count) (hf : off + width ≤ t.stride) :
    (t.fieldOff i off).toNat = t.fieldOffNat i off := by
  have h := t.fieldOffNat_lt_two_pow_64 hi hf
  rw [fieldOff, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem slotOff_toNat {i : Nat} (hi : i < t.count) :
    (t.slotOff i).toNat = t.slotOffNat i := by
  have h := t.fieldOff_toNat (off := 0) (width := t.stride) hi (by omega)
  simpa [slotOff, fieldOff, fieldOffNat] using h

theorem slotOffNat_ge_base (i : Nat) : t.base ≤ t.slotOffNat i :=
  Nat.le_add_right _ _

/-- Distinct slots occupy strictly disjoint byte ranges `[slotOffNat i, slotOffNat i + stride)`. -/
theorem slots_disjoint {i j : Nat} (hne : i ≠ j) :
    t.slotOffNat i + t.stride ≤ t.slotOffNat j ∨ t.slotOffNat j + t.stride ≤ t.slotOffNat i := by
  unfold slotOffNat stride ArrayLayout.elemOff
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hmul := Nat.mul_le_mul_right t.layout.stride hlt
    rw [Nat.succ_mul] at hmul
    omega
  · right
    have hmul := Nat.mul_le_mul_right t.layout.stride hgt
    rw [Nat.succ_mul] at hmul
    omega

/-- Any in-stride field access in any valid slot satisfies `Query.Fits` once `t.FitsTable x`. -/
theorem fits_field {x : Query.Inputs ι} (ht : t.FitsTable x)
    {i : Fin t.count} {off width : Nat} (hf : off + width ≤ t.stride) :
    Query.Fits x t.acct (t.fieldOff i.val off) width := by
  unfold Query.Fits AccountRegion.fits
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ht.2, t.fieldOff_toNat i.isLt hf]
  exact Nat.le_trans (t.fieldOffNat_add_le_totalSize i.isLt hf) ht.1

/-! ### 2. Per-Slot `Query` Field Readers -/

@[inline] def byte {l : Nat} (i : Fin t.count) (off : Nat) : Query ι l UInt8 :=
  Query.byte t.acct (t.fieldOff i.val off)

@[inline] def tag {l : Nat} (i : Fin t.count) (off : Nat) : Query ι l UInt32 :=
  Query.tag t.acct (t.fieldOff i.val off)

@[inline] def word {l : Nat} (i : Fin t.count) (off : Nat) : Query ι l UInt64 :=
  Query.word t.acct (t.fieldOff i.val off)

@[inline] def key (i : Fin t.count) (off : Nat) : Query.Key ι :=
  .field t.acct (t.fieldOff i.val off)

@[inline] def sameKey {l : Nat} (i : Fin t.count) (off : Nat) (other : Query.Key ι) :
    Query ι l Bool :=
  Query.same (t.key i off) other

theorem byte_bounded {l : Nat} {x : Query.Inputs ι} (ht : t.FitsTable x)
    (i : Fin t.count) {off : Nat} (hf : off + 1 ≤ t.stride) :
    (t.byte (l := l) i off).bounded x := t.fits_field ht hf

theorem tag_bounded {l : Nat} {x : Query.Inputs ι} (ht : t.FitsTable x)
    (i : Fin t.count) {off : Nat} (hf : off + 4 ≤ t.stride) :
    (t.tag (l := l) i off).bounded x := t.fits_field ht hf

theorem word_bounded {l : Nat} {x : Query.Inputs ι} (ht : t.FitsTable x)
    (i : Fin t.count) {off : Nat} (hf : off + 8 ≤ t.stride) :
    (t.word (l := l) i off).bounded x := t.fits_field ht hf

theorem key_fits {x : Query.Inputs ι} (ht : t.FitsTable x)
    (i : Fin t.count) {off : Nat} (hf : off + 32 ≤ t.stride) :
    (t.key i off).fits x := t.fits_field ht hf

theorem sameKey_bounded {l : Nat} {x : Query.Inputs ι} (ht : t.FitsTable x)
    (i : Fin t.count) {off : Nat} {other : Query.Key ι}
    (hf : off + 32 ≤ t.stride) (hOther : other.fits x) :
    (t.sameKey (l := l) i off other).bounded x := ⟨t.key_fits ht i hf, hOther⟩

end SlotTable

/-! ### 3. Ascending `Fin n` Slice Helper for Structural Loop Unrolling -/

/-- Ascending list `[⟨idx, _⟩, ..., ⟨idx + rem - 1, _⟩]` of `Fin n`. -/
def finSlice (n : Nat) : (rem idx : Nat) → (idx + rem ≤ n) → List (Fin n)
  | 0, _, _ => []
  | rem + 1, idx, h => ⟨idx, by omega⟩ :: finSlice n rem (idx + 1) (by omega)

theorem finSlice_length (n rem idx : Nat) (h : idx + rem ≤ n) :
    (finSlice n rem idx h).length = rem := by
  induction rem generalizing idx with
  | zero => rfl
  | succ rem ih => simp [finSlice, ih]

theorem finSlice_getElem (n rem idx : Nat) (h : idx + rem ≤ n) (j : Nat)
    (hj : j < (finSlice n rem idx h).length) :
    (finSlice n rem idx h)[j] = ⟨idx + j, by
      rw [finSlice_length] at hj
      omega⟩ := by
  induction rem generalizing idx j with
  | zero =>
    rw [finSlice_length] at hj
    omega
  | succ rem ih =>
    cases j with
    | zero => simp [finSlice]
    | succ j =>
      simp only [finSlice, List.getElem_cons_succ]
      rw [ih]
      ext
      dsimp
      omega

theorem finSlice_full (n : Nat) : finSlice n n 0 (by omega) = List.finRange n := by
  apply List.ext_getElem
  · rw [finSlice_length, List.length_finRange]
  · intro j h1 h2
    rw [finSlice_getElem, List.getElem_finRange]
    ext
    simp

/-! ### 4. Bounded Read Queries (`foldSlots`, `allSlots`, `findSlot`) -/

section BoundedReads

variable {ι : Type} {l : Nat}

/-- Always-failing `Query` returning error `err`. -/
@[inline] def queryFail {α : Type} (err : UInt64) : Query ι l α :=
  ⟨fun _ => SolanaM.fail err, fun _ => .error err, fun _ => True, fun _ _ => rfl⟩

/-- Structural ascending fold over `[idx, idx + rem)` inside `Query`. -/
@[inline] def foldRange {n : Nat} {α : Type}
    (step : Fin n → α → Query ι l α) :
    (rem idx : Nat) → (idx + rem ≤ n) → α → Query ι l α
  | 0, _, _, acc => Query.pure acc
  | rem + 1, idx, h, acc =>
    Query.bind (step ⟨idx, by omega⟩ acc)
      (fun acc' => foldRange step rem (idx + 1) (by omega) acc')

theorem foldRange_eval {n : Nat} {α : Type}
    (step : Fin n → α → Query ι l α)
    (rem idx : Nat) (h : idx + rem ≤ n) (acc : α) (x : Query.Inputs ι) :
    (foldRange step rem idx h acc).eval x =
      (finSlice n rem idx h).foldlM (fun a i => (step i a).eval x) acc := by
  induction rem generalizing idx acc with
  | zero => rfl
  | succ rem ih =>
    simp only [foldRange, finSlice, Query.bind, List.foldlM_cons]
    cases (step ⟨idx, by omega⟩ acc).eval x with
    | error _ => rfl
    | ok acc' => exact ih (idx + 1) (by omega) acc'

theorem foldRange_bounded {n : Nat} {α : Type}
    (step : Fin n → α → Query ι l α)
    (rem idx : Nat) (h : idx + rem ≤ n) (acc : α) (x : Query.Inputs ι)
    (hb : ∀ i : Fin n, idx ≤ i.val → i.val < idx + rem → ∀ a, (step i a).bounded x) :
    (foldRange step rem idx h acc).bounded x := by
  induction rem generalizing idx acc with
  | zero => trivial
  | succ rem ih =>
    refine ⟨hb ⟨idx, by omega⟩ (Nat.le_refl _) (by
      dsimp
      omega) acc, fun acc' _ => ?_⟩
    exact ih (idx + 1) (by omega) acc' (fun i _ _ => hb i (by omega) (by omega))

/-- Fold a pure accumulator across slots `0..t.count - 1` in ascending order. -/
@[inline] def SlotTable.foldSlots (t : SlotTable ι) {α : Type}
    (init : α) (step : Fin t.count → α → Query ι l α) : Query ι l α :=
  foldRange step t.count 0 (by omega) init

theorem SlotTable.foldSlots_bounded (t : SlotTable ι) {α : Type}
    (init : α) (step : Fin t.count → α → Query ι l α) (x : Query.Inputs ι)
    (hb : ∀ (i : Fin t.count) (a : α), (step i a).bounded x) :
    (t.foldSlots init step).bounded x :=
  foldRange_bounded step t.count 0 (by omega) init x (fun i _ _ a => hb i a)

theorem SlotTable.foldSlots_eval (t : SlotTable ι) {α : Type}
    (init : α) (step : Fin t.count → α → Query ι l α) (x : Query.Inputs ι) :
    (t.foldSlots init step).eval x =
      (List.finRange t.count).foldlM (fun a i => (step i a).eval x) init := by
  unfold SlotTable.foldSlots
  rw [foldRange_eval, finSlice_full]

theorem foldlM_ok_eq_foldl {α β : Type} (f : α → β → α) (xs : List β) (init : α) :
    xs.foldlM (m := Except UInt64) (fun a b => Except.ok (f a b)) init =
      Except.ok (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons b bs ih => exact ih (f init b)

theorem SlotTable.foldSlots_eval_pure (t : SlotTable ι) {α : Type}
    (init : α) (step : Fin t.count → α → Query ι l α)
    (f : Fin t.count → α → α) (x : Query.Inputs ι)
    (hp : ∀ (i : Fin t.count) (a : α), (step i a).eval x = .ok (f i a)) :
    (t.foldSlots init step).eval x =
      .ok ((List.finRange t.count).foldl (fun a i => f i a) init) := by
  rw [t.foldSlots_eval]
  have hfn : (fun a i => (step i a).eval x) = (fun a i => Except.ok (f i a)) := by
    funext a i
    exact hp i a
  rw [hfn, foldlM_ok_eq_foldl]

theorem SlotTable.foldSlots_valid (t : SlotTable ι) {α : Type}
    (init : α) (step : Fin t.count → α → Query ι l α)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s)
    (hb : ∀ (i : Fin t.count) (a : α), (step i a).bounded x) :
    (t.foldSlots init step).run p s =
      Query.result s ((List.finRange t.count).foldlM (fun a i => (step i a).eval x) init) := by
  rw [(t.foldSlots init step).valid hDec (t.foldSlots_bounded init step x hb), t.foldSlots_eval]

/-- Walk slots `0..t.count - 1` checking `checkSlot i`, failing on the first error. -/
@[inline] def SlotTable.allSlots (t : SlotTable ι)
    (checkSlot : Fin t.count → Query ι l Unit) : Query ι l Unit :=
  t.foldSlots () (fun i _ => checkSlot i)

theorem SlotTable.allSlots_bounded (t : SlotTable ι)
    (checkSlot : Fin t.count → Query ι l Unit) (x : Query.Inputs ι)
    (hb : ∀ i : Fin t.count, (checkSlot i).bounded x) :
    (t.allSlots checkSlot).bounded x :=
  t.foldSlots_bounded () (fun i _ => checkSlot i) x (fun i _ => hb i)

private theorem foldlM_unit_ok_iff {β : Type} (g : β → Except UInt64 Unit) (xs : List β) :
    xs.foldlM (fun (_ : Unit) b => g b) () = .ok () ↔ ∀ b ∈ xs, g b = .ok () := by
  induction xs with
  | nil => simp [Pure.pure, Except.pure]
  | cons b bs ih =>
    simp only [List.foldlM_cons, List.mem_cons, forall_eq_or_imp]
    cases hg : g b with
    | error _ => simp [Bind.bind, Except.bind]
    | ok u =>
      cases u
      simp only [Bind.bind, Except.bind, true_and]
      exact ih

theorem SlotTable.allSlots_eval_ok_iff (t : SlotTable ι)
    (checkSlot : Fin t.count → Query ι l Unit) (x : Query.Inputs ι) :
    (t.allSlots checkSlot).eval x = .ok () ↔ ∀ i : Fin t.count, (checkSlot i).eval x = .ok () := by
  unfold SlotTable.allSlots
  rw [t.foldSlots_eval, foldlM_unit_ok_iff]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

theorem SlotTable.allSlots_valid (t : SlotTable ι)
    (checkSlot : Fin t.count → Query ι l Unit)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s)
    (hb : ∀ i : Fin t.count, (checkSlot i).bounded x) :
    (t.allSlots checkSlot).run p s = Query.result s ((t.allSlots checkSlot).eval x) :=
  (t.allSlots checkSlot).valid hDec (t.allSlots_bounded checkSlot x hb)

/-- Walk slots `0..t.count - 1`, requiring `pred i = true` and failing with `err` on first false. -/
@[inline] def SlotTable.allSlotsPred (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (err : UInt64) : Query ι l Unit :=
  t.allSlots (fun i => Query.bind (pred i) (fun ok => Query.check ok err))

theorem SlotTable.allSlotsPred_bounded (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (err : UInt64) (x : Query.Inputs ι)
    (hb : ∀ i : Fin t.count, (pred i).bounded x) :
    (t.allSlotsPred pred err).bounded x :=
  t.allSlots_bounded _ x (fun i => ⟨hb i, fun _ _ => trivial⟩)

theorem SlotTable.allSlotsPred_eval_ok_iff (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (err : UInt64)
    (p : Fin t.count → Bool) (x : Query.Inputs ι)
    (hp : ∀ i : Fin t.count, (pred i).eval x = .ok (p i)) :
    (t.allSlotsPred pred err).eval x = .ok () ↔ ∀ i : Fin t.count, p i = true := by
  unfold SlotTable.allSlotsPred
  rw [t.allSlots_eval_ok_iff]
  refine ⟨fun h i => ?_, fun h i => by simp [Query.bind, Query.check, hp i, h i, Bind.bind, Except.bind]⟩
  have hi := h i
  simp only [Query.bind, Query.check, hp i, Bind.bind, Except.bind] at hi
  cases hpi : p i with
  | true => rfl
  | false =>
    rw [hpi] at hi
    cases hi

theorem SlotTable.allSlotsPred_eval_err_iff (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (err : UInt64)
    (p : Fin t.count → Bool) (x : Query.Inputs ι)
    (hp : ∀ i : Fin t.count, (pred i).eval x = .ok (p i)) :
    (t.allSlotsPred pred err).eval x = .error err ↔ ∃ i : Fin t.count, p i = false := by
  have hFold : ∀ (xs : List (Fin t.count)),
      xs.foldlM (fun (_ : Unit) i => (Query.bind (pred i) (fun ok => Query.check ok err)).eval x) () =
        .error err ↔ ∃ i ∈ xs, p i = false := by
    intro xs
    induction xs with
    | nil => simp [Pure.pure, Except.pure]
    | cons i is ih =>
      rw [List.foldlM_cons]
      have hi : (Query.bind (pred i) (fun ok => Query.check ok err)).eval x =
          if p i then .ok () else .error err := by
        simp [Query.bind, Query.check, hp i, Bind.bind, Except.bind]
      rw [hi]
      cases hpi : p i with
      | false => simp [Bind.bind, Except.bind, hpi]
      | true =>
        simp only [↓reduceIte, Bind.bind, Except.bind, List.mem_cons, exists_eq_or_imp]
        rw [ih]
        simp [hpi]
  unfold SlotTable.allSlotsPred SlotTable.allSlots
  rw [t.foldSlots_eval, hFold]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩⟩

/-- Structural short-circuiting search over `[idx, idx + rem)` inside `Query`. -/
@[inline] def findRange {n : Nat}
    (pred : Fin n → Query ι l Bool) :
    (rem idx : Nat) → (idx + rem ≤ n) → Query ι l (Option (Fin n))
  | 0, _, _ => Query.pure none
  | rem + 1, idx, h =>
    Query.bind (pred ⟨idx, by omega⟩) (fun hit =>
      Query.branch hit (Query.pure (some ⟨idx, by omega⟩))
        (findRange pred rem (idx + 1) (by omega)))

theorem findRange_bounded {n : Nat}
    (pred : Fin n → Query ι l Bool)
    (rem idx : Nat) (h : idx + rem ≤ n) (x : Query.Inputs ι)
    (hb : ∀ i : Fin n, idx ≤ i.val → i.val < idx + rem → (pred i).bounded x) :
    (findRange pred rem idx h).bounded x := by
  induction rem generalizing idx with
  | zero => trivial
  | succ rem ih =>
    refine ⟨hb ⟨idx, by omega⟩ (Nat.le_refl _) (by
      dsimp
      omega), fun hit _ => ?_⟩
    cases hit
    · exact ih (idx + 1) (by omega) (fun i _ _ => hb i (by omega) (by omega))
    · trivial

theorem findRange_eval_pure {n : Nat}
    (pred : Fin n → Query ι l Bool) (p : Fin n → Bool)
    (rem idx : Nat) (h : idx + rem ≤ n) (x : Query.Inputs ι)
    (hp : ∀ i : Fin n, idx ≤ i.val → i.val < idx + rem → (pred i).eval x = .ok (p i)) :
    (findRange pred rem idx h).eval x = .ok ((finSlice n rem idx h).find? p) := by
  induction rem generalizing idx with
  | zero => rfl
  | succ rem ih =>
    simp only [findRange, finSlice, Query.bind, Query.branch, Query.pure, List.find?_cons]
    rw [hp ⟨idx, by omega⟩ (Nat.le_refl _) (by
      dsimp
      omega)]
    simp only [Bind.bind, Except.bind]
    cases p ⟨idx, by omega⟩ with
    | true => rfl
    | false => exact ih (idx + 1) (by omega) (fun i _ _ => hp i (by omega) (by omega))

/-- Return the first slot matching `pred`, short-circuiting on the first hit. -/
@[inline] def SlotTable.findSlot (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) : Query ι l (Option (Fin t.count)) :=
  findRange pred t.count 0 (by omega)

theorem SlotTable.findSlot_bounded (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (x : Query.Inputs ι)
    (hb : ∀ i : Fin t.count, (pred i).bounded x) :
    (t.findSlot pred).bounded x :=
  findRange_bounded pred t.count 0 (by omega) x (fun i _ _ => hb i)

theorem SlotTable.findSlot_eval_pure (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (p : Fin t.count → Bool) (x : Query.Inputs ι)
    (hp : ∀ i : Fin t.count, (pred i).eval x = .ok (p i)) :
    (t.findSlot pred).eval x = .ok ((List.finRange t.count).find? p) := by
  unfold SlotTable.findSlot
  rw [findRange_eval_pure pred p t.count 0 (by omega) x (fun i _ _ => hp i), finSlice_full]

theorem SlotTable.findSlot_eval_some_iff (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (p : Fin t.count → Bool)
    (x : Query.Inputs ι) (k : Fin t.count)
    (hp : ∀ i : Fin t.count, (pred i).eval x = .ok (p i)) :
    (t.findSlot pred).eval x = .ok (some k) ↔
      p k = true ∧ ∀ j : Fin t.count, j.val < k.val → p j = false := by
  rw [t.findSlot_eval_pure pred p x hp, Except.ok.injEq, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hpk, i, hi, heq, hprev⟩
    rw [List.getElem_finRange] at heq
    subst heq
    refine ⟨hpk, fun j hj => ?_⟩
    have := hprev j.val hj
    rw [List.getElem_finRange] at this
    cases hpj : p j with
    | false => rfl
    | true => exact absurd hpj (by simpa using this)
  · rintro ⟨hpk, hprev⟩
    refine ⟨hpk, k.val, by simp, by simp, fun j hj => ?_⟩
    simp only [List.getElem_finRange, Fin.cast_mk]
    rw [hprev ⟨j, Nat.lt_trans hj k.isLt⟩ hj]
    decide

theorem SlotTable.findSlot_eval_none_iff (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (p : Fin t.count → Bool)
    (x : Query.Inputs ι)
    (hp : ∀ i : Fin t.count, (pred i).eval x = .ok (p i)) :
    (t.findSlot pred).eval x = .ok none ↔ ∀ i : Fin t.count, p i = false := by
  rw [t.findSlot_eval_pure pred p x hp, Except.ok.injEq, List.find?_eq_none]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · cases hpi : p i with
    | false => rfl
    | true => exact absurd hpi (h i (List.mem_finRange i))
  · rw [h i]
    decide

theorem SlotTable.findSlot_valid (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (p : Fin t.count → Bool)
    {x : Query.Inputs ι} {c : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x c s)
    (hb : ∀ i : Fin t.count, (pred i).bounded x)
    (hp : ∀ i : Fin t.count, (pred i).eval x = .ok (p i)) :
    (t.findSlot pred).run c s = .ok ((List.finRange t.count).find? p) s := by
  rw [(t.findSlot pred).valid hDec (t.findSlot_bounded pred x hb),
    t.findSlot_eval_pure pred p x hp]
  rfl

/-- Return the first slot matching `pred`, or reject with `err` if none matches. -/
@[inline] def SlotTable.findSlotOrFail (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (err : UInt64) : Query ι l (Fin t.count) :=
  Query.bind (t.findSlot pred) (fun res =>
    match res with
    | some k => Query.pure k
    | none => queryFail err)

theorem SlotTable.findSlotOrFail_bounded (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (err : UInt64) (x : Query.Inputs ι)
    (hb : ∀ i : Fin t.count, (pred i).bounded x) :
    (t.findSlotOrFail pred err).bounded x := by
  refine ⟨t.findSlot_bounded pred x hb, fun res _ => ?_⟩
  cases res with
  | none => trivial
  | some _ => trivial

theorem SlotTable.findSlotOrFail_eval_ok_iff (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (err : UInt64)
    (p : Fin t.count → Bool) (x : Query.Inputs ι) (k : Fin t.count)
    (hp : ∀ i : Fin t.count, (pred i).eval x = .ok (p i)) :
    (t.findSlotOrFail pred err).eval x = .ok k ↔
      p k = true ∧ ∀ j : Fin t.count, j.val < k.val → p j = false := by
  rw [← t.findSlot_eval_some_iff pred p x k hp]
  unfold SlotTable.findSlotOrFail
  simp only [Query.bind]
  rw [t.findSlot_eval_pure pred p x hp]
  simp only [Bind.bind, Except.bind, Except.ok.injEq]
  cases (List.finRange t.count).find? p with
  | none => simp [queryFail]
  | some m => simp [Query.pure, eq_comm]

theorem SlotTable.findSlotOrFail_eval_err_iff (t : SlotTable ι)
    (pred : Fin t.count → Query ι l Bool) (err : UInt64)
    (p : Fin t.count → Bool) (x : Query.Inputs ι)
    (hp : ∀ i : Fin t.count, (pred i).eval x = .ok (p i)) :
    (t.findSlotOrFail pred err).eval x = .error err ↔ ∀ i : Fin t.count, p i = false := by
  rw [← t.findSlot_eval_none_iff pred p x hp]
  unfold SlotTable.findSlotOrFail
  simp only [Query.bind]
  rw [t.findSlot_eval_pure pred p x hp]
  simp only [Bind.bind, Except.bind, Except.ok.injEq]
  cases (List.finRange t.count).find? p with
  | none => simp [queryFail]
  | some _ => simp [Query.pure]

end BoundedReads

end LeanSVM.Verify.DslLoop

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLoop."
