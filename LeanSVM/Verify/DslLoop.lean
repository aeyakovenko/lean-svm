import LeanSVM.Verify.Query
import LeanSVM.Verify.TypedArrayAuto
import LeanSVM.Verify.HandlerStore
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslLoop

Declarative bounded loops over fixed-stride account sub-record tables (`SlotTable`) for
`LeanSVM.Verify.Query` and `LeanSVM.Writes`. Reuses `TypedArrayAuto.ArrayLayout` for table
geometry and `HandlerContract.Contract` for write bounds and memory framing.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslLoop

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TypedArrayAuto LeanSVM.Verify.HandlerContract

/-! ### 1. `SlotTable` Layout, Read Bounds, and Per-Slot `Query` Readers -/

/-- Fixed-capacity, fixed-stride sub-record table inside account role `acct`.
    Wraps `TypedArrayAuto.ArrayLayout` directly with zero offset-arithmetic duplication. -/
structure SlotTable (ι : Type) where
  acct : ι
  layout : ArrayLayout

namespace SlotTable
variable {ι : Type} (t : SlotTable ι)

/-- Smart constructor with decidable non-zero stride and 64-bit total-size proofs. -/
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

/-- Table-level read bound: serialized data covers `[0, base + N * stride)` without wrap. -/
def FitsTable (x : Query.Inputs ι) : Prop :=
  t.totalSize ≤ (x.acct t.acct).data.size ∧ (x.acct t.acct).data.size < 2 ^ 64

theorem slotOffNat_add_stride_le {i : Nat} (hi : i < t.count) :
    t.slotOffNat i + t.stride ≤ t.totalSize := by
  have h1 : (i + 1) * t.stride ≤ t.count * t.stride := Nat.mul_le_mul_right t.stride hi
  simp only [slotOffNat, totalSize, stride, count, ArrayLayout.elemOff, ArrayLayout.totalSize] at h1 ⊢
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega
theorem fieldOffNat_add_le_totalSize {i off width : Nat} (hi : i < t.count)
    (hf : off + width ≤ t.stride) : t.fieldOffNat i off + width ≤ t.totalSize := by
  have hs := t.slotOffNat_add_stride_le hi
  unfold fieldOffNat
  omega
theorem fieldOff_toNat {i off width : Nat} (hi : i < t.count) (hf : off + width ≤ t.stride) :
    (t.fieldOff i off).toNat = t.fieldOffNat i off := by
  have hlt := Nat.lt_of_le_of_lt (t.fieldOffNat_add_le_totalSize hi hf) t.layout.hTotal
  rw [fieldOff, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem slotOffNat_ge_base (i : Nat) : t.base ≤ t.slotOffNat i := Nat.le_add_right _ _
theorem ptr_fieldOff_toNat {p : Ptr} (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64)
    (i : Fin t.count) (off width : Nat) (hw : 0 < width) (hf : off + width ≤ t.stride) :
    (p + t.fieldOff i.val off).toNat = p.toNat + t.slotOffNat i.val + off := by
  have hoff := t.fieldOff_toNat i.isLt hf
  have hend := t.fieldOffNat_add_le_totalSize i.isLt hf
  unfold fieldOffNat at hoff hend
  rw [u64_add_toNat_noWrap (by omega), hoff]
  omega
/-- Distinct slots occupy strictly disjoint byte ranges `[slotOffNat i, slotOffNat i + stride)`. -/
theorem slots_disjoint {i j : Nat} (hne : i ≠ j) :
    t.slotOffNat i + t.stride ≤ t.slotOffNat j ∨ t.slotOffNat j + t.stride ≤ t.slotOffNat i := by
  unfold slotOffNat stride ArrayLayout.elemOff
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hmul := Nat.mul_le_mul_right t.layout.stride hlt
    rw [Nat.succ_mul] at hmul
    exact Or.inl (by omega)
  · have hmul := Nat.mul_le_mul_right t.layout.stride hgt
    rw [Nat.succ_mul] at hmul
    exact Or.inr (by omega)
/-- Any in-stride field access in any valid slot satisfies `Query.Fits` once `t.FitsTable x`. -/
theorem fits_field {x : Query.Inputs ι} (ht : t.FitsTable x)
    {i : Fin t.count} {off width : Nat} (hf : off + width ≤ t.stride) :
    Query.Fits x t.acct (t.fieldOff i.val off) width := by
  unfold Query.Fits AccountRegion.fits
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ht.2, t.fieldOff_toNat i.isLt hf]
  exact Nat.le_trans (t.fieldOffNat_add_le_totalSize i.isLt hf) ht.1

@[inline] def byte {l : Nat} (i : Fin t.count) (off : Nat) : Query ι l UInt8 :=
  Query.byte t.acct (t.fieldOff i.val off)
@[inline] def tag {l : Nat} (i : Fin t.count) (off : Nat) : Query ι l UInt32 :=
  Query.tag t.acct (t.fieldOff i.val off)
@[inline] def word {l : Nat} (i : Fin t.count) (off : Nat) : Query ι l UInt64 :=
  Query.word t.acct (t.fieldOff i.val off)
@[inline] def key (i : Fin t.count) (off : Nat) : Query.Key ι :=
  .field t.acct (t.fieldOff i.val off)
@[inline] def sameKey {l : Nat} (i : Fin t.count) (off : Nat) (other : Query.Key ι) :
    Query ι l Bool := Query.same (t.key i off) other

theorem byte_bounded {l : Nat} {x : Query.Inputs ι} (ht : t.FitsTable x) (i : Fin t.count)
    {off : Nat} (hf : off + 1 ≤ t.stride) : (t.byte (l := l) i off).bounded x := t.fits_field ht hf
theorem tag_bounded {l : Nat} {x : Query.Inputs ι} (ht : t.FitsTable x) (i : Fin t.count)
    {off : Nat} (hf : off + 4 ≤ t.stride) : (t.tag (l := l) i off).bounded x := t.fits_field ht hf
theorem word_bounded {l : Nat} {x : Query.Inputs ι} (ht : t.FitsTable x) (i : Fin t.count)
    {off : Nat} (hf : off + 8 ≤ t.stride) : (t.word (l := l) i off).bounded x := t.fits_field ht hf
theorem sameKey_bounded {l : Nat} {x : Query.Inputs ι} (ht : t.FitsTable x) (i : Fin t.count)
    {off : Nat} {other : Query.Key ι} (hf : off + 32 ≤ t.stride) (hOther : other.fits x) :
    (t.sameKey (l := l) i off other).bounded x := ⟨t.fits_field ht hf, hOther⟩

end SlotTable

/-! ### 2. Bounded Read Queries (`foldSlots`, `allSlots`, `findSlot`) -/

section BoundedReads
variable {ι : Type} {l : Nat}

@[inline] def queryFail {α : Type} (err : UInt64) : Query ι l α :=
  ⟨fun _ => SolanaM.fail err, fun _ => .error err, fun _ => True, fun _ _ => rfl⟩
/-- Structural fold over an index list inside `Query` (unrolls at compile time on `List.finRange N`). -/
@[inline] def foldList {β α : Type} (step : β → α → Query ι l α) : List β → α → Query ι l α
  | [], acc => Query.pure acc
  | i :: rest, acc => Query.bind (step i acc) (fun acc' => foldList step rest acc')
theorem foldList_eval {β α : Type} (step : β → α → Query ι l α) (xs : List β) (acc : α)
    (x : Query.Inputs ι) :
    (foldList step xs acc).eval x = xs.foldlM (fun a i => (step i a).eval x) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons i rest ih =>
    simp only [foldList, Query.bind, List.foldlM_cons]
    cases (step i acc).eval x with
    | error _ => rfl
    | ok acc' => exact ih acc'
theorem foldList_bounded {β α : Type} (step : β → α → Query ι l α) (xs : List β) (acc : α)
    (x : Query.Inputs ι) (hb : ∀ i ∈ xs, ∀ a, (step i a).bounded x) :
    (foldList step xs acc).bounded x := by
  induction xs generalizing acc with
  | nil => trivial
  | cons i _ ih =>
    exact ⟨hb i List.mem_cons_self acc, fun acc' _ => ih acc' (fun j hj => hb j (List.mem_cons_of_mem _ hj))⟩
/-- Structural short-circuiting search over an index list inside `Query`. -/
@[inline] def findList {β : Type} (pred : β → Query ι l Bool) : List β → Query ι l (Option β)
  | [] => Query.pure none
  | i :: rest =>
    Query.bind (pred i) (fun hit => Query.branch hit (Query.pure (some i)) (findList pred rest))
theorem findList_bounded {β : Type} (pred : β → Query ι l Bool) (xs : List β) (x : Query.Inputs ι)
    (hb : ∀ i ∈ xs, (pred i).bounded x) : (findList pred xs).bounded x := by
  induction xs with
  | nil => trivial
  | cons i _ ih =>
    refine ⟨hb i List.mem_cons_self, fun hit _ => ?_⟩
    cases hit
    · exact ih (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    · trivial
theorem findList_eval_pure {β : Type} (pred : β → Query ι l Bool) (p : β → Bool) (xs : List β)
    (x : Query.Inputs ι) (hp : ∀ i ∈ xs, (pred i).eval x = .ok (p i)) :
    (findList pred xs).eval x = .ok (xs.find? p) := by
  induction xs with
  | nil => rfl
  | cons i _ ih =>
    simp only [findList, Query.bind, Query.branch, Query.pure, List.find?_cons,
      hp i List.mem_cons_self, Bind.bind, Except.bind]
    cases p i with
    | true => rfl
    | false => exact ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))
private theorem foldlM_ok_eq_foldl {α β : Type} (f : α → β → α) (xs : List β) (init : α) :
    xs.foldlM (m := Except UInt64) (fun a b => Except.ok (f a b)) init = Except.ok (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons b _ ih => exact ih (f init b)
private theorem foldlM_unit_ok_iff {β : Type} (g : β → Except UInt64 Unit) (xs : List β) :
    xs.foldlM (fun (_ : Unit) b => g b) () = .ok () ↔ ∀ b ∈ xs, g b = .ok () := by
  induction xs with
  | nil => simp [Pure.pure, Except.pure]
  | cons b _ ih =>
    simp only [List.foldlM_cons, List.mem_cons, forall_eq_or_imp]
    cases g b with
    | error _ => simp [Bind.bind, Except.bind]
    | ok u =>
      cases u
      simp only [Bind.bind, Except.bind, true_and]
      exact ih

namespace SlotTable
variable (t : SlotTable ι)

/-- Fold a pure accumulator across slots `0..t.count - 1` in ascending order. -/
@[inline] def foldSlots {α : Type} (init : α) (step : Fin t.count → α → Query ι l α) : Query ι l α :=
  foldList step (List.finRange t.count) init
theorem foldSlots_bounded {α : Type} (init : α) (step : Fin t.count → α → Query ι l α)
    (x : Query.Inputs ι) (hb : ∀ (i : Fin t.count) (a : α), (step i a).bounded x) :
    (t.foldSlots init step).bounded x :=
  foldList_bounded step (List.finRange t.count) init x (fun i _ a => hb i a)
theorem foldSlots_eval {α : Type} (init : α) (step : Fin t.count → α → Query ι l α) (x : Query.Inputs ι) :
    (t.foldSlots init step).eval x = (List.finRange t.count).foldlM (fun a i => (step i a).eval x) init :=
  foldList_eval step (List.finRange t.count) init x
theorem foldSlots_eval_pure {α : Type} (init : α) (step : Fin t.count → α → Query ι l α)
    (f : Fin t.count → α → α) (x : Query.Inputs ι)
    (hp : ∀ (i : Fin t.count) (a : α), (step i a).eval x = .ok (f i a)) :
    (t.foldSlots init step).eval x = .ok ((List.finRange t.count).foldl (fun a i => f i a) init) := by
  rw [t.foldSlots_eval, show (fun a i => (step i a).eval x) = (fun a i => Except.ok (f i a)) from
    funext fun a => funext fun i => hp i a, foldlM_ok_eq_foldl]
theorem foldSlots_valid {α : Type} (init : α) (step : Fin t.count → α → Query ι l α)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hb : ∀ (i : Fin t.count) (a : α), (step i a).bounded x) :
    (t.foldSlots init step).run p s =
      Query.result s ((List.finRange t.count).foldlM (fun a i => (step i a).eval x) init) := by
  rw [(t.foldSlots init step).valid hDec (t.foldSlots_bounded init step x hb), t.foldSlots_eval]

/-- Walk slots `0..t.count - 1` checking `checkSlot i`, failing on the first violation. -/
@[inline] def allSlots (checkSlot : Fin t.count → Query ι l Unit) : Query ι l Unit :=
  t.foldSlots () (fun i _ => checkSlot i)
theorem allSlots_bounded (checkSlot : Fin t.count → Query ι l Unit) (x : Query.Inputs ι)
    (hb : ∀ i : Fin t.count, (checkSlot i).bounded x) : (t.allSlots checkSlot).bounded x :=
  t.foldSlots_bounded () (fun i _ => checkSlot i) x (fun i _ => hb i)
theorem allSlots_eval_ok_iff (checkSlot : Fin t.count → Query ι l Unit) (x : Query.Inputs ι) :
    (t.allSlots checkSlot).eval x = .ok () ↔ ∀ i : Fin t.count, (checkSlot i).eval x = .ok () := by
  unfold allSlots
  rw [t.foldSlots_eval, foldlM_unit_ok_iff]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩
theorem allSlots_valid (checkSlot : Fin t.count → Query ι l Unit)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hb : ∀ i : Fin t.count, (checkSlot i).bounded x) :
    (t.allSlots checkSlot).run p s = Query.result s ((t.allSlots checkSlot).eval x) :=
  (t.allSlots checkSlot).valid hDec (t.allSlots_bounded checkSlot x hb)

/-- Walk slots `0..t.count - 1`, requiring `pred i = true` and failing with `err` on first false. -/
@[inline] def allSlotsPred (pred : Fin t.count → Query ι l Bool) (err : UInt64) : Query ι l Unit :=
  t.allSlots (fun i => Query.bind (pred i) (fun ok => Query.check ok err))
theorem allSlotsPred_bounded (pred : Fin t.count → Query ι l Bool) (err : UInt64)
    (x : Query.Inputs ι) (hb : ∀ i : Fin t.count, (pred i).bounded x) :
    (t.allSlotsPred pred err).bounded x :=
  t.allSlots_bounded _ x (fun i => ⟨hb i, fun _ _ => trivial⟩)
theorem allSlotsPred_eval_ok_iff (pred : Fin t.count → Query ι l Bool) (err : UInt64)
    (p : Fin t.count → Bool) (x : Query.Inputs ι) (hp : ∀ i, (pred i).eval x = .ok (p i)) :
    (t.allSlotsPred pred err).eval x = .ok () ↔ ∀ i : Fin t.count, p i = true := by
  unfold allSlotsPred
  rw [t.allSlots_eval_ok_iff]
  refine ⟨fun h i => ?_, fun h i => by simp [Query.bind, Query.check, hp i, h i, Bind.bind, Except.bind]⟩
  have hi := h i
  simp only [Query.bind, Query.check, hp i, Bind.bind, Except.bind] at hi
  cases hpi : p i with
  | true => rfl
  | false =>
    rw [hpi] at hi
    cases hi
theorem allSlotsPred_eval_err_iff (pred : Fin t.count → Query ι l Bool) (err : UInt64)
    (p : Fin t.count → Bool) (x : Query.Inputs ι) (hp : ∀ i, (pred i).eval x = .ok (p i)) :
    (t.allSlotsPred pred err).eval x = .error err ↔ ∃ i : Fin t.count, p i = false := by
  have hFold : ∀ xs : List (Fin t.count),
      xs.foldlM (fun (_ : Unit) i => (Query.bind (pred i) (fun ok => Query.check ok err)).eval x) () =
        .error err ↔ ∃ i ∈ xs, p i = false := by
    intro xs
    induction xs with
    | nil => simp [Pure.pure, Except.pure]
    | cons i _ ih =>
      rw [List.foldlM_cons, show (Query.bind (pred i) (fun ok => Query.check ok err)).eval x =
        if p i then .ok () else .error err by simp [Query.bind, Query.check, hp i, Bind.bind, Except.bind]]
      cases hpi : p i with
      | false => simp [Bind.bind, Except.bind, hpi]
      | true =>
        simp only [↓reduceIte, Bind.bind, Except.bind, List.mem_cons, exists_eq_or_imp]
        rw [ih]
        simp [hpi]
  unfold allSlotsPred allSlots
  rw [t.foldSlots_eval, hFold]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩⟩

/-- Return the first slot matching `pred`, short-circuiting on match. -/
@[inline] def findSlot (pred : Fin t.count → Query ι l Bool) : Query ι l (Option (Fin t.count)) :=
  findList pred (List.finRange t.count)
theorem findSlot_bounded (pred : Fin t.count → Query ι l Bool) (x : Query.Inputs ι)
    (hb : ∀ i : Fin t.count, (pred i).bounded x) : (t.findSlot pred).bounded x :=
  findList_bounded pred (List.finRange t.count) x (fun i _ => hb i)
theorem findSlot_eval_pure (pred : Fin t.count → Query ι l Bool) (p : Fin t.count → Bool)
    (x : Query.Inputs ι) (hp : ∀ i, (pred i).eval x = .ok (p i)) :
    (t.findSlot pred).eval x = .ok ((List.finRange t.count).find? p) :=
  findList_eval_pure pred p (List.finRange t.count) x (fun i _ => hp i)
theorem findSlot_eval_some_iff (pred : Fin t.count → Query ι l Bool) (p : Fin t.count → Bool)
    (x : Query.Inputs ι) (k : Fin t.count) (hp : ∀ i, (pred i).eval x = .ok (p i)) :
    (t.findSlot pred).eval x = .ok (some k) ↔
      p k = true ∧ ∀ j : Fin t.count, j.val < k.val → p j = false := by
  rw [t.findSlot_eval_pure pred p x hp, Except.ok.injEq, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hpk, i, _, heq, hprev⟩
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
theorem findSlot_eval_none_iff (pred : Fin t.count → Query ι l Bool) (p : Fin t.count → Bool)
    (x : Query.Inputs ι) (hp : ∀ i, (pred i).eval x = .ok (p i)) :
    (t.findSlot pred).eval x = .ok none ↔ ∀ i : Fin t.count, p i = false := by
  rw [t.findSlot_eval_pure pred p x hp, Except.ok.injEq, List.find?_eq_none]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · cases hpi : p i with
    | false => rfl
    | true => exact absurd hpi (h i (List.mem_finRange i))
  · rw [h i]
    decide
theorem findSlot_valid (pred : Fin t.count → Query ι l Bool) (p : Fin t.count → Bool)
    {x : Query.Inputs ι} {c : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x c s) (hb : ∀ i, (pred i).bounded x) (hp : ∀ i, (pred i).eval x = .ok (p i)) :
    (t.findSlot pred).run c s = .ok ((List.finRange t.count).find? p) s := by
  rw [(t.findSlot pred).valid hDec (t.findSlot_bounded pred x hb), t.findSlot_eval_pure pred p x hp]
  rfl

/-- Return the first slot matching `pred`, or reject with `err` if none matches. -/
@[inline] def findSlotOrFail (pred : Fin t.count → Query ι l Bool) (err : UInt64) : Query ι l (Fin t.count) :=
  Query.bind (t.findSlot pred) (fun r => match r with | some k => Query.pure k | none => queryFail err)
theorem findSlotOrFail_bounded (pred : Fin t.count → Query ι l Bool) (err : UInt64)
    (x : Query.Inputs ι) (hb : ∀ i, (pred i).bounded x) : (t.findSlotOrFail pred err).bounded x := by
  refine ⟨t.findSlot_bounded pred x hb, fun res _ => ?_⟩
  cases res with
  | none => trivial
  | some _ => trivial
theorem findSlotOrFail_eval_ok_iff (pred : Fin t.count → Query ι l Bool) (err : UInt64)
    (p : Fin t.count → Bool) (x : Query.Inputs ι) (k : Fin t.count)
    (hp : ∀ i, (pred i).eval x = .ok (p i)) :
    (t.findSlotOrFail pred err).eval x = .ok k ↔
      p k = true ∧ ∀ j : Fin t.count, j.val < k.val → p j = false := by
  rw [← t.findSlot_eval_some_iff pred p x k hp]
  unfold findSlotOrFail
  simp only [Query.bind, t.findSlot_eval_pure pred p x hp, Bind.bind, Except.bind, Except.ok.injEq]
  cases (List.finRange t.count).find? p with
  | none => simp [queryFail]
  | some _ => simp [Query.pure, eq_comm]
theorem findSlotOrFail_eval_err_iff (pred : Fin t.count → Query ι l Bool) (err : UInt64)
    (p : Fin t.count → Bool) (x : Query.Inputs ι) (hp : ∀ i, (pred i).eval x = .ok (p i)) :
    (t.findSlotOrFail pred err).eval x = .error err ↔ ∀ i : Fin t.count, p i = false := by
  rw [← t.findSlot_eval_none_iff pred p x hp]
  unfold findSlotOrFail
  simp only [Query.bind, t.findSlot_eval_pure pred p x hp, Bind.bind, Except.bind, Except.ok.injEq]
  cases (List.finRange t.count).find? p with
  | none => simp [queryFail]
  | some _ => simp [Query.pure]

end SlotTable
end BoundedReads

/-! ### 3. Bounded Word & Byte Write Combinators (`writeSlot`, `mapSlots`) -/

theorem wordStores_append (p : Ptr) (ws1 ws2 : List (UInt64 × UInt64)) (done : SolanaM Unit) :
    wordStores p (ws1 ++ ws2) done = wordStores p ws1 (wordStores p ws2 done) := by
  induction ws1 with
  | nil => rfl
  | cons _ _ ih => simp [wordStores, ih]
@[inline] def writesAppend (w1 w2 : LeanSVM.Writes) : LeanSVM.Writes :=
  ⟨w1.words ++ w2.words, fun p done => w1.emit p (w2.emit p done), fun p done => by
    rw [w1.valid, w2.valid, wordStores_append]⟩
def byteStores (p : Ptr) : List (UInt64 × UInt8) → SolanaM Unit → SolanaM Unit
  | [], done => done
  | (off, val) :: rest, done => storeU8 p off val >>= fun _ => byteStores p rest done
/-- Straight-line byte-store batch parallel to `LeanSVM.Writes` (e.g., 1-byte active/status flags). -/
structure ByteWrites where
  bytes : List (UInt64 × UInt8)
  emit : Ptr → SolanaM Unit → SolanaM Unit
  valid : ∀ p done, emit p done = byteStores p bytes done
@[inline] def ByteWrites.nil : ByteWrites := ⟨[], fun _ done => done, fun _ _ => rfl⟩
@[inline] def ByteWrites.put (off : UInt64) (val : UInt8) (next : ByteWrites) : ByteWrites :=
  ⟨(off, val) :: next.bytes, fun p done => storeU8 p off val >>= fun _ => next.emit p done,
    fun p done => by rw [byteStores, next.valid]⟩
def writeBytes (p : Ptr) (st : SvmState) : List (UInt64 × UInt8) → SvmState
  | [] => st
  | (off, v) :: rest => writeBytes p (st.writeU8 (p + off) v) rest
def ByteWrites.Fits (size : Nat) (bs : List (UInt64 × UInt8)) : Prop := ∀ f ∈ bs, f.1.toNat + 1 ≤ size
def SlotFieldsFit (stride : Nat) (fields : List (Nat × UInt64)) : Prop := ∀ f ∈ fields, f.1 + 8 ≤ stride
def SlotByteFieldsFit (stride : Nat) (fields : List (Nat × UInt8)) : Prop := ∀ f ∈ fields, f.1 + 1 ≤ stride

namespace SlotTable
@[inline] def writeWord {ι : Type} (t : SlotTable ι) (i : Fin t.count) (off : Nat) (val : UInt64)
    (next : LeanSVM.Writes := .nil) : LeanSVM.Writes := .put (t.fieldOff i.val off) val next
/-- Emit ordered `(fieldOff, val)` word writes inside slot `i` (alloc / free / update one leg). -/
@[inline] def writeSlot {ι : Type} (t : SlotTable ι) (i : Fin t.count) :
    List (Nat × UInt64) → LeanSVM.Writes
  | [] => .nil
  | (off, val) :: rest => .put (t.fieldOff i.val off) val (writeSlot t i rest)
theorem writeSlot_words {ι : Type} (t : SlotTable ι) (i : Fin t.count) (fields : List (Nat × UInt64)) :
    (t.writeSlot i fields).words = fields.map (fun f => (t.fieldOff i.val f.1, f.2)) := by
  induction fields with
  | nil => rfl
  | cons _ _ ih => simp [writeSlot, LeanSVM.Writes.put, ih]
@[inline] def mapSlotsList {ι : Type} (t : SlotTable ι) (perSlot : Fin t.count → List (Nat × UInt64)) :
    List (Fin t.count) → LeanSVM.Writes
  | [] => .nil
  | i :: rest => writesAppend (t.writeSlot i (perSlot i)) (mapSlotsList t perSlot rest)
theorem mapSlotsList_words {ι : Type} (t : SlotTable ι) (perSlot : Fin t.count → List (Nat × UInt64))
    (xs : List (Fin t.count)) :
    (t.mapSlotsList perSlot xs).words =
      xs.flatMap (fun i => (perSlot i).map (fun f => (t.fieldOff i.val f.1, f.2))) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [mapSlotsList, writesAppend, t.writeSlot_words, ih]
/-- Emit per-slot word writes across `0..t.count - 1` (unrolls structurally on `List.finRange N`). -/
@[inline] def mapSlots {ι : Type} (t : SlotTable ι)
    (perSlot : Fin t.count → List (Nat × UInt64)) : LeanSVM.Writes :=
  t.mapSlotsList perSlot (List.finRange t.count)
theorem mapSlots_words {ι : Type} (t : SlotTable ι) (perSlot : Fin t.count → List (Nat × UInt64)) :
    (t.mapSlots perSlot).words =
      (List.finRange t.count).flatMap
        (fun i => (perSlot i).map (fun f => (t.fieldOff i.val f.1, f.2))) :=
  t.mapSlotsList_words perSlot (List.finRange t.count)
/-- Emit conditional per-slot word writes across `0..t.count - 1` (per-leg settle / sync). -/
@[inline] def mapSlotsWhen {ι : Type} (t : SlotTable ι) (cond : Fin t.count → Bool)
    (perSlot : Fin t.count → List (Nat × UInt64)) : LeanSVM.Writes :=
  t.mapSlots (fun i => if cond i then perSlot i else [])
/-- Emit ordered `(fieldOff, val)` byte writes inside slot `i`. -/
@[inline] def writeSlotBytes {ι : Type} (t : SlotTable ι) (i : Fin t.count) :
    List (Nat × UInt8) → ByteWrites
  | [] => .nil
  | (off, val) :: rest => .put (t.fieldOff i.val off) val (writeSlotBytes t i rest)
theorem writeSlotBytes_bytes {ι : Type} (t : SlotTable ι) (i : Fin t.count) (fields : List (Nat × UInt8)) :
    (t.writeSlotBytes i fields).bytes = fields.map (fun f => (t.fieldOff i.val f.1, f.2)) := by
  induction fields with
  | nil => rfl
  | cons _ _ ih => simp [writeSlotBytes, ByteWrites.put, ih]
end SlotTable

/-! ### 4. Generic Write Bounds (`fits`) and Memory Framing (`slot_frame`) -/

theorem writeWords_mem_of_each {p a : Ptr} {st : SvmState} {ws : Contract.Words}
    (hEach : ∀ w ∈ ws, (p + w.1).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (p + w.1) 8 a) :
    (Contract.writeWords p st ws).mem a = st.mem a := by
  induction ws generalizing st with
  | nil => rfl
  | cons w _ ih =>
    have hw := hEach w List.mem_cons_self
    rw [Contract.writeWords, ih (fun g hg => hEach g (List.mem_cons_of_mem _ hg)),
      mem_writeU64_outside_span st (p + w.1) a w.2 hw.1 hw.2]

theorem writeBytes_mem_of_each {p a : Ptr} {st : SvmState} {bs : List (UInt64 × UInt8)}
    (hEach : ∀ w ∈ bs, ¬ inSpan (p + w.1) 1 a) :
    (writeBytes p st bs).mem a = st.mem a := by
  induction bs generalizing st with
  | nil => rfl
  | cons w _ ih =>
    rw [writeBytes, ih (fun g hg => hEach g (List.mem_cons_of_mem _ hg)),
      mem_writeU8_outside st (p + w.1) a w.2 (hEach w List.mem_cons_self)]

namespace SlotTable
variable {ι : Type} (t : SlotTable ι)

private theorem fieldOff_fits_dataSize {dataSize : Nat} (hSz : t.totalSize ≤ dataSize)
    (i : Fin t.count) {off width : Nat} (hf : off + width ≤ t.stride) :
    (t.fieldOff i.val off).toNat + width ≤ dataSize := by
  rw [t.fieldOff_toNat i.isLt hf]
  exact Nat.le_trans (t.fieldOffNat_add_le_totalSize i.isLt hf) hSz

theorem writeSlot_fits {dataSize : Nat} (hSz : t.totalSize ≤ dataSize) (i : Fin t.count)
    {fields : List (Nat × UInt64)} (hf : SlotFieldsFit t.stride fields) :
    Contract.Fits dataSize (t.writeSlot i fields).words := by
  intro w hw
  rw [t.writeSlot_words, List.mem_map] at hw
  obtain ⟨f, hmem, rfl⟩ := hw
  exact t.fieldOff_fits_dataSize hSz i (hf f hmem)
theorem mapSlots_fits {dataSize : Nat} (hSz : t.totalSize ≤ dataSize)
    {perSlot : Fin t.count → List (Nat × UInt64)}
    (hf : ∀ i : Fin t.count, SlotFieldsFit t.stride (perSlot i)) :
    Contract.Fits dataSize (t.mapSlots perSlot).words := by
  intro w hw
  rw [t.mapSlots_words, List.mem_flatMap] at hw
  obtain ⟨i, _, hmem⟩ := hw
  rw [List.mem_map] at hmem
  obtain ⟨f, hfmem, rfl⟩ := hmem
  exact t.fieldOff_fits_dataSize hSz i (hf i f hfmem)
theorem mapSlotsWhen_fits {dataSize : Nat} (hSz : t.totalSize ≤ dataSize)
    {cond : Fin t.count → Bool} {perSlot : Fin t.count → List (Nat × UInt64)}
    (hf : ∀ i : Fin t.count, cond i = true → SlotFieldsFit t.stride (perSlot i)) :
    Contract.Fits dataSize (t.mapSlotsWhen cond perSlot).words := by
  apply t.mapSlots_fits hSz
  intro i f hmem
  cases hc : cond i with
  | false => simp [hc] at hmem
  | true =>
    simp only [hc, ↓reduceIte] at hmem
    exact hf i hc f hmem
theorem writeSlotBytes_fits {dataSize : Nat} (hSz : t.totalSize ≤ dataSize) (i : Fin t.count)
    {fields : List (Nat × UInt8)} (hf : SlotByteFieldsFit t.stride fields) :
    ByteWrites.Fits dataSize (t.writeSlotBytes i fields).bytes := by
  intro w hw
  rw [t.writeSlotBytes_bytes, List.mem_map] at hw
  obtain ⟨f, hmem, rfl⟩ := hw
  exact t.fieldOff_fits_dataSize hSz i (hf f hmem)
private theorem field_word_span_avoids {p a : Ptr} (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64)
    {i : Fin t.count} {off : Nat} (hf : off + 8 ≤ t.stride)
    (hOut : a.toNat < p.toNat + t.slotOffNat i.val ∨ p.toNat + t.slotOffNat i.val + t.stride ≤ a.toNat) :
    (p + t.fieldOff i.val off).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (p + t.fieldOff i.val off) 8 a := by
  have hp := t.ptr_fieldOff_toNat hNoWrap i off 8 (by omega) hf
  have hend := t.slotOffNat_add_stride_le i.isLt
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨by omega, fun hin => ?_⟩
  unfold inSpan at hin
  omega
private theorem writeSlot_mem_outside_slot {p a : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64) (i : Fin t.count)
    {fields : List (Nat × UInt64)} (hf : SlotFieldsFit t.stride fields)
    (hOut : a.toNat < p.toNat + t.slotOffNat i.val ∨ p.toNat + t.slotOffNat i.val + t.stride ≤ a.toNat) :
    (Contract.writeWords p st (t.writeSlot i fields).words).mem a = st.mem a := by
  apply writeWords_mem_of_each
  intro w hw
  rw [t.writeSlot_words, List.mem_map] at hw
  obtain ⟨f, hmem, rfl⟩ := hw
  exact t.field_word_span_avoids hNoWrap (hf f hmem) hOut
private theorem writeSlotBytes_mem_outside_slot {p a : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64) (i : Fin t.count)
    {fields : List (Nat × UInt8)} (hf : SlotByteFieldsFit t.stride fields)
    (hOut : a.toNat < p.toNat + t.slotOffNat i.val ∨ p.toNat + t.slotOffNat i.val + t.stride ≤ a.toNat) :
    (writeBytes p st (t.writeSlotBytes i fields).bytes).mem a = st.mem a := by
  apply writeBytes_mem_of_each
  intro w hw
  rw [t.writeSlotBytes_bytes, List.mem_map] at hw
  obtain ⟨f, hmem, rfl⟩ := hw
  have hfit := hf f hmem
  have hend := t.slotOffNat_add_stride_le i.isLt
  have hp := t.ptr_fieldOff_toNat hNoWrap i f.1 1 (by omega) hfit
  intro hin
  unfold inSpan at hin
  dsimp only at hin
  have h1 : (1 : UInt64).toNat = 1 := rfl
  omega
/-- **Slot Framing (`slot_frame`):** writing slot `i` preserves every byte of every other slot `j ≠ i`. -/
theorem slot_frame {p : Ptr} {st : SvmState} (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64)
    {i j : Fin t.count} (hne : j ≠ i) {fields : List (Nat × UInt64)} (hf : SlotFieldsFit t.stride fields)
    {off : Nat} (hoff : off < t.stride) :
    (Contract.writeWords p st (t.writeSlot i fields).words).mem (p + t.fieldOff j.val off) =
      st.mem (p + t.fieldOff j.val off) := by
  have hj := t.ptr_fieldOff_toNat hNoWrap j off 1 (by omega) (by omega)
  have hdisj := t.slots_disjoint (fun h => hne (Fin.ext h))
  exact t.writeSlot_mem_outside_slot hNoWrap i hf (by omega)
/-- Writing slot `i` preserves every byte outside `[p + base, p + totalSize)`. -/
theorem writeSlot_frame_outside_table {p a : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64) (i : Fin t.count)
    {fields : List (Nat × UInt64)} (hf : SlotFieldsFit t.stride fields)
    (hOut : a.toNat < p.toNat + t.base ∨ p.toNat + t.totalSize ≤ a.toNat) :
    (Contract.writeWords p st (t.writeSlot i fields).words).mem a = st.mem a := by
  have hbase := t.slotOffNat_ge_base i.val
  have hend := t.slotOffNat_add_stride_le i.isLt
  exact t.writeSlot_mem_outside_slot hNoWrap i hf (by omega)
/-- Writing slot `i` preserves every header byte `off < t.base`. -/
theorem writeSlot_frame_header {p : Ptr} {st : SvmState} (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64)
    (i : Fin t.count) {fields : List (Nat × UInt64)} (hf : SlotFieldsFit t.stride fields)
    {off : Nat} (hoff : off < t.base) :
    (Contract.writeWords p st (t.writeSlot i fields).words).mem (p + UInt64.ofNat off) =
      st.mem (p + UInt64.ofNat off) := by
  have hbase : t.base ≤ t.totalSize := Nat.le_add_right _ _
  have hoffToNat : (UInt64.ofNat off).toNat = off := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hoff hbase)
      (Nat.le_of_lt t.layout.hTotal))]
  apply t.writeSlot_frame_outside_table hNoWrap i hf
  left
  rw [u64_add_toNat_noWrap (by omega), hoffToNat]
  omega
/-- `mapSlots` preserves every byte outside `[p + base, p + totalSize)`. -/
theorem mapSlots_frame_outside_table {p a : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64) {perSlot : Fin t.count → List (Nat × UInt64)}
    (hf : ∀ i : Fin t.count, SlotFieldsFit t.stride (perSlot i))
    (hOut : a.toNat < p.toNat + t.base ∨ p.toNat + t.totalSize ≤ a.toNat) :
    (Contract.writeWords p st (t.mapSlots perSlot).words).mem a = st.mem a := by
  apply writeWords_mem_of_each
  intro w hw
  rw [t.mapSlots_words, List.mem_flatMap] at hw
  obtain ⟨i, _, hmem⟩ := hw
  rw [List.mem_map] at hmem
  obtain ⟨f, hfmem, rfl⟩ := hmem
  have hbase := t.slotOffNat_ge_base i.val
  have hend := t.slotOffNat_add_stride_le i.isLt
  exact t.field_word_span_avoids hNoWrap (hf i f hfmem) (by omega)
/-- `mapSlotsWhen` preserves every byte of any inactive slot `j` where `cond j = false`. -/
theorem mapSlotsWhen_frame_inactive {p : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64) {cond : Fin t.count → Bool}
    {perSlot : Fin t.count → List (Nat × UInt64)}
    (hf : ∀ i : Fin t.count, cond i = true → SlotFieldsFit t.stride (perSlot i))
    {j : Fin t.count} (hOff : cond j = false) {off : Nat} (hoff : off < t.stride) :
    (Contract.writeWords p st (t.mapSlotsWhen cond perSlot).words).mem (p + t.fieldOff j.val off) =
      st.mem (p + t.fieldOff j.val off) := by
  have hj := t.ptr_fieldOff_toNat hNoWrap j off 1 (by omega) (by omega)
  apply writeWords_mem_of_each
  intro w hw
  unfold mapSlotsWhen at hw
  rw [t.mapSlots_words, List.mem_flatMap] at hw
  obtain ⟨i, _, hmem⟩ := hw
  cases hci : cond i with
  | false => simp [hci] at hmem
  | true =>
    simp only [hci, ↓reduceIte, List.mem_map] at hmem
    obtain ⟨f, hfmem, rfl⟩ := hmem
    have hne : i.val ≠ j.val := fun h => by
      have hij : i = j := Fin.ext h
      subst hij
      rw [hOff] at hci
      cases hci
    have hdisj := t.slots_disjoint hne
    exact t.field_word_span_avoids hNoWrap (hf i hci f hfmem) (by omega)
/-- Word-level corollary: writing slot `i` preserves `readU64` on every other slot `j ≠ i`. -/
theorem writeSlot_readU64_other_slot {p : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64) {i j : Fin t.count} (hne : j ≠ i)
    {fields : List (Nat × UInt64)} (hf : SlotFieldsFit t.stride fields)
    {off : Nat} (hoff : off + 8 ≤ t.stride) :
    (Contract.writeWords p st (t.writeSlot i fields).words).readU64 (p + t.fieldOff j.val off) =
      st.readU64 (p + t.fieldOff j.val off) := by
  have hj := t.ptr_fieldOff_toNat hNoWrap j off 8 (by omega) hoff
  have hjEnd := t.slotOffNat_add_stride_le j.isLt
  have hdisj := t.slots_disjoint (fun h => hne (Fin.ext h))
  apply readU64_eq_of_memEqRange (by omega)
  intro a ha
  unfold inSpan at ha
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact t.writeSlot_mem_outside_slot hNoWrap i hf (by omega)
/-- Byte-write slot framing: `writeSlotBytes i` preserves every byte of every other slot `j ≠ i`. -/
theorem writeSlotBytes_frame_other_slot {p : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64) {i j : Fin t.count} (hne : j ≠ i)
    {fields : List (Nat × UInt8)} (hf : SlotByteFieldsFit t.stride fields)
    {off : Nat} (hoff : off < t.stride) :
    (writeBytes p st (t.writeSlotBytes i fields).bytes).mem (p + t.fieldOff j.val off) =
      st.mem (p + t.fieldOff j.val off) := by
  have hj := t.ptr_fieldOff_toNat hNoWrap j off 1 (by omega) (by omega)
  have hdisj := t.slots_disjoint (fun h => hne (Fin.ext h))
  exact t.writeSlotBytes_mem_outside_slot hNoWrap i hf (by omega)
/-- Byte-write table framing: `writeSlotBytes i` preserves every byte outside `[p + base, p + totalSize)`. -/
theorem writeSlotBytes_frame_outside_table {p a : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64) (i : Fin t.count)
    {fields : List (Nat × UInt8)} (hf : SlotByteFieldsFit t.stride fields)
    (hOut : a.toNat < p.toNat + t.base ∨ p.toNat + t.totalSize ≤ a.toNat) :
    (writeBytes p st (t.writeSlotBytes i fields).bytes).mem a = st.mem a := by
  have hbase := t.slotOffNat_ge_base i.val
  have hend := t.slotOffNat_add_stride_le i.isLt
  exact t.writeSlotBytes_mem_outside_slot hNoWrap i hf (by omega)

end SlotTable
end LeanSVM.Verify.DslLoop

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLoop."
