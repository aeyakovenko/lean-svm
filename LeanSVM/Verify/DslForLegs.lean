import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslStageCheckKit
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslForLegs

Deliverable for `lean-svm#139` (`lean-svm#128` items `#1`, `#11`, `#15`) — Declarative Leg Loops
with Per-Leg Trailing Accounts and Read-After-Write Semantics:
1. **`TrailRole`**:
   - Per-leg trailing-account binding (`.none`, `.fixed`, `.trailMarket keyOff slotOf spec`)
     verifying `key (slotOf j) == leg.market` plus `AccountSpec` (`owner`, `minSize`, `magic`).
   - `TrailRole.Sat`, `TrailRole.WellFormed`, `TrailRole.check_bounded`,
     `TrailRole.check_eval_ok_iff`.
2. **`Query.forLegs` (Read-Only Fold over `SlotTable`)**:
   - `forLegs`, `forLegsAll`, `forLegsSum` (Core Op 7 freshness pre-stage & Vault NAV fold).
   - `forLegs_bounded`, `forLegs_eval_foldlM`, `forLegs_eval` (`List.foldl` over
     `List.range t.count`), `forLegsAll_eval_ok_iff`, `forLegs_run_iff`.
3. **`Writes.forLegs`, Sequential Read-After-Write (`runForLegsWrite`) & State-Dependent
   Mutating Loops (`runForLegsMut`)**:
   - `writesForLegs`, `writesForLegs_fits`, `writesForLegs_readAfterWrite`,
     `writesForLegs_memStackOr` (for any active slot `k`, reading back a field written to slot
     `k` returns the written value even after all subsequent slots `j > k` execute).
   - `runForLegsWrite`, `runForLegsWrite_eq_writeWords`, `forLegsWrite_step_preserves_other_slot`.
   - `runForLegsMutList`, `runForLegsMut`, `runForLegsMut_inv_frame`,
     `runForLegsMutList_err_of_step_err`, `runForLegsMutList_slot_preserves_other` (state-dependent
     sequential leg mutation where step `j` reads intermediate state and shared accumulators to
     decide writes or early rejection, preserving both loop invariants and `MemStackOr` frames).
4. **Zero-Heap sBPF Unrolling (`unroll_forLegs`)**:
   - Flattens `forLegs` / `TrailRole.check` / `writesForLegs` / `runForLegsWrite` /
     `runForLegsMut` into straight-line 0-heap `SolanaM` anchored to the declarative spec.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslForLegs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslLoop LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.DslStageCheckKit
open LeanSVM.Verify.TxCommitFrame

/-! ### 1. Per-Leg Trailing Account Role (`TrailRole`) -/

/-- Per-leg trailing-account binding for a `count`-entry leg table. -/
inductive TrailRole (ι : Type) (count : Nat) where
  /-- No per-leg trailing account (table-only scan). -/
  | none
  /-- Fixed indexed role per leg `j`, validated by `spec j`. -/
  | fixed (slotOf : Fin count → ι) (spec : Fin count → AccountSpec ι)
  /-- Per-leg market trailing account: `key (slotOf j)` must equal the 32-byte pubkey stored at
      `t.fieldOff j keyOff`, and `slotOf j` must satisfy `spec` (`owner`, `minSize`, `magic`). -/
  | trailMarket (keyOff : Nat) (slotOf : Fin count → ι) (spec : AccountSpec ι)
      (errKey : UInt64 := Err.invalidAccountData)

namespace TrailRole

variable {ι : Type} {count l : Nat}

/-- Static well-formedness of a `TrailRole` relative to table stride `stride`. -/
def WellFormed (stride : Nat) : TrailRole ι count → Prop
  | .none => True
  | .fixed _ spec => ∀ j, (spec j).WellFormed
  | .trailMarket keyOff _ spec _ => keyOff + 32 ≤ stride ∧ spec.WellFormed

/-- Pure declarative satisfaction of a `TrailRole` for leg `j` on `x : Query.Inputs ι`. -/
def Sat (t : SlotTable ι) (x : Query.Inputs ι) (j : Fin t.count) : TrailRole ι t.count → Prop
  | .none => True
  | .fixed slotOf spec => (spec j).Sat x (slotOf j)
  | .trailMarket keyOff slotOf spec _ =>
      byteArrayReadPubkey (x.acct t.acct).data (t.fieldOff j.val keyOff).toNat = x.key (slotOf j) ∧
      spec.Sat x (slotOf j)

/-- The resolved optional account role for leg `j`. -/
@[inline] def roleOf (j : Fin count) : TrailRole ι count → Option ι
  | .none => Option.none
  | .fixed slotOf _ => some (slotOf j)
  | .trailMarket _ slotOf _ _ => some (slotOf j)

/-- Compiled check for leg `j`'s trailing account, returning its resolved `Option ι`. -/
@[inline] def check (t : SlotTable ι) (r : TrailRole ι t.count) (j : Fin t.count) :
    Query ι l (Option ι) :=
  match r with
  | .none => Query.pure Option.none
  | .fixed slotOf spec => do
      (spec j).check (slotOf j)
      return some (slotOf j)
  | .trailMarket keyOff slotOf spec errKey => do
      let eq ← t.sameKey j keyOff (.account (slotOf j))
      Query.check eq errKey
      spec.check (slotOf j)
      return some (slotOf j)

theorem check_bounded (t : SlotTable ι) (r : TrailRole ι t.count) (j : Fin t.count)
    {x : Query.Inputs ι} (ht : t.FitsTable x) (hwf : r.WellFormed t.stride) :
    (r.check (l := l) t j).bounded x := by
  cases r with
  | none => trivial
  | fixed slotOf spec =>
    exact ⟨AccountSpec.check_bounded (slotOf j) (spec j) (hwf j) x, fun _ _ => trivial⟩
  | trailMarket keyOff slotOf spec errKey =>
    refine ⟨t.sameKey_bounded ht j hwf.1 trivial, fun _ _ => ?_⟩
    refine ⟨trivial, fun _ _ => ?_⟩
    exact ⟨AccountSpec.check_bounded (slotOf j) spec hwf.2 x, fun _ _ => trivial⟩

theorem check_eval_ok_iff (t : SlotTable ι) (r : TrailRole ι t.count) (j : Fin t.count)
    (x : Query.Inputs ι) (m : Option ι) :
    (r.check (l := l) t j).eval x = .ok m ↔ m = r.roleOf j ∧ r.Sat t x j := by
  cases r with
  | none =>
    simp only [check, roleOf, Sat, Query.pure, Except.ok.injEq, and_true]
    exact eq_comm
  | fixed slotOf spec =>
    simp only [check, roleOf, Sat, query_bind, exists_unit, AccountSpec.check_eval_ok_iff,
      Pure.pure, Query.pure, Except.ok.injEq]
    exact ⟨fun ⟨hSat, hEq⟩ => ⟨hEq.symm, hSat⟩, fun ⟨hEq, hSat⟩ => ⟨hSat, hEq.symm⟩⟩
  | trailMarket keyOff slotOf spec errKey =>
    simp only [check, roleOf, Sat, SlotTable.sameKey, SlotTable.key, query_bind, exists_unit,
      Query.same, Query.Key.get, Query.check, AccountSpec.check_eval_ok_iff, Pure.pure,
      Query.pure, Except.ok.injEq, succeeds_test, exists_eq_left', and_true]
    exact ⟨fun ⟨hKey, hSat, hEq⟩ => ⟨hEq.symm, of_decide_eq_true hKey, hSat⟩,
      fun ⟨hEq, hKey, hSat⟩ => ⟨decide_eq_true hKey, hSat, hEq.symm⟩⟩

end TrailRole

/-! ### 2. `Query.forLegs` (Read-Only Fold over `SlotTable`) -/

section ForLegsRead

variable {ι γ δ : Type} {l : Nat}

/-- Single-leg step of `forLegs`: if `active j` is `true`, validate `role` and fold `body j`
    into `acc` via `comb`, and if `active j` is `false`, preserve `acc`. -/
@[inline] def forLegStep (t : SlotTable ι) (active : Fin t.count → Query ι l Bool)
    (role : TrailRole ι t.count) (body : Fin t.count → Option ι → Query ι l γ)
    (comb : δ → γ → δ) (j : Fin t.count) (acc : δ) : Query ι l δ :=
  Query.bind (active j) fun isAct =>
    Query.branch isAct
      (Query.bind (role.check t j) fun mRole =>
        Query.bind (body j mRole) fun g => Query.pure (comb acc g))
      (Query.pure acc)

/-- Declarative read-only fold over every leg `j ∈ 0 .. t.count - 1`:
    for each active leg `j`, verifies its per-leg trailing account `role`, evaluates `body j`,
    and folds the result into `acc` using `comb`. -/
@[inline] def forLegs (t : SlotTable ι) (active : Fin t.count → Query ι l Bool)
    (role : TrailRole ι t.count) (body : Fin t.count → Option ι → Query ι l γ)
    (init : δ) (comb : δ → γ → δ) : Query ι l δ :=
  t.foldSlots init (forLegStep t active role body comb)

/-- Specialized `forLegs` for all-legs validation checks (e.g., Core Op 7 `withdrawClock`
    freshness pre-stage `freshCheck`). -/
@[inline] def forLegsAll (t : SlotTable ι) (active : Fin t.count → Query ι l Bool)
    (role : TrailRole ι t.count) (checkBody : Fin t.count → Option ι → Query ι l Unit) :
    Query ι l Unit :=
  forLegs t active role checkBody () (fun _ _ => ())

/-- Specialized `forLegs` for additive accumulation across active legs (e.g., Vault NAV
    `posPnlOfLeg` sum). -/
@[inline] def forLegsSum (t : SlotTable ι) (active : Fin t.count → Query ι l Bool)
    (role : TrailRole ι t.count) (valBody : Fin t.count → Option ι → Query ι l UInt64)
    (init : UInt64 := 0) : Query ι l UInt64 :=
  forLegs t active role valBody init (fun acc v => acc + v)

theorem forLegs_bounded (t : SlotTable ι) (active : Fin t.count → Query ι l Bool)
    (role : TrailRole ι t.count) (body : Fin t.count → Option ι → Query ι l γ)
    (init : δ) (comb : δ → γ → δ) {x : Query.Inputs ι}
    (ht : t.FitsTable x) (hwf : role.WellFormed t.stride)
    (hAct : ∀ j, (active j).bounded x)
    (hBody : ∀ j, (active j).eval x = .ok true → role.Sat t x j →
      (body j (role.roleOf j)).bounded x) :
    (forLegs t active role body init comb).bounded x := by
  apply t.foldSlots_bounded
  intro j acc
  refine ⟨hAct j, fun isAct hEvAct => ?_⟩
  cases isAct with
  | false => trivial
  | true =>
    refine ⟨role.check_bounded t j ht hwf, fun mRole hEvRole => ?_⟩
    obtain ⟨rfl, hSat⟩ := (role.check_eval_ok_iff t j x mRole).mp hEvRole
    exact ⟨hBody j hEvAct hSat, fun _ _ => trivial⟩

theorem forLegs_eval_foldlM (t : SlotTable ι) (active : Fin t.count → Query ι l Bool)
    (role : TrailRole ι t.count) (body : Fin t.count → Option ι → Query ι l γ)
    (init : δ) (comb : δ → γ → δ) (x : Query.Inputs ι) :
    (forLegs t active role body init comb).eval x =
      (List.finRange t.count).foldlM (fun acc j => (forLegStep t active role body comb j acc).eval x)
        init :=
  t.foldSlots_eval init (forLegStep t active role body comb) x

private theorem foldl_finRange_eq_range {n : Nat} {α : Type}
    (f : α → Fin n → α) (g : α → Nat → α)
    (hEq : ∀ (a : α) (j : Fin n), f a j = g a j.val) (init : α) :
    (List.finRange n).foldl f init = (List.range n).foldl g init := by
  have hMap : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rw [← hMap, List.foldl_map]
  induction (List.finRange n) generalizing init with
  | nil => rfl
  | cons j rest ih => exact (by simp only [List.foldl_cons, hEq init j] : _ = _).trans (ih _)

/-- **`forLegs_eval` as a `List.foldl` over `List.range t.count`**:
    When `active j` evaluates to `act j` and every active leg satisfies `role.Sat` and evaluates
    `body j` to `val j`, `(forLegs ...).eval x` equals `.ok` of the exact `List.foldl` over
    `List.range t.count`. -/
theorem forLegs_eval (t : SlotTable ι) (active : Fin t.count → Query ι l Bool)
    (role : TrailRole ι t.count) (body : Fin t.count → Option ι → Query ι l γ)
    (init : δ) (comb : δ → γ → δ) (x : Query.Inputs ι)
    (act : Nat → Bool) (val : Nat → γ)
    (hAct : ∀ j : Fin t.count, (active j).eval x = .ok (act j.val))
    (hRole : ∀ j : Fin t.count, act j.val = true → role.Sat t x j)
    (hBody : ∀ j : Fin t.count, act j.val = true →
      (body j (role.roleOf j)).eval x = .ok (val j.val)) :
    (forLegs t active role body init comb).eval x =
      .ok ((List.range t.count).foldl (fun acc j => if act j then comb acc (val j) else acc) init) := by
  unfold forLegs
  rw [t.foldSlots_eval_pure init (forLegStep t active role body comb)
    (fun j acc => if act j.val then comb acc (val j.val) else acc) x]
  · congr 1
    exact foldl_finRange_eq_range
      (fun acc j => if act j.val then comb acc (val j.val) else acc)
      (fun acc j => if act j then comb acc (val j) else acc)
      (fun _ _ => rfl) init
  · intro j acc
    unfold forLegStep
    simp only [Query.bind, Bind.bind, Except.bind, hAct j]
    cases hAj : act j.val with
    | false => rfl
    | true =>
      have hRC : (role.check (l := l) t j).eval x = .ok (role.roleOf j) :=
        (role.check_eval_ok_iff t j x (role.roleOf j)).mpr ⟨rfl, hRole j hAj⟩
      simp only [Query.branch, ↓reduceIte, hRC, hBody j hAj, Query.pure]

/-- Exact `iff` characterization for `forLegsAll`: succeeds iff every active leg `j` satisfies
    its trailing-account spec `role.Sat` AND `checkBody j` succeeds. -/
theorem forLegsAll_eval_ok_iff (t : SlotTable ι) (active : Fin t.count → Query ι l Bool)
    (role : TrailRole ι t.count) (checkBody : Fin t.count → Option ι → Query ι l Unit)
    (act : Fin t.count → Bool) (x : Query.Inputs ι)
    (hAct : ∀ j, (active j).eval x = .ok (act j)) :
    (forLegsAll t active role checkBody).eval x = .ok () ↔
      ∀ j : Fin t.count, act j = true →
        role.Sat t x j ∧ (checkBody j (role.roleOf j)).eval x = .ok () := by
  have hStep : ∀ j : Fin t.count,
      (forLegStep t active role checkBody (fun _ _ => ()) j ()).eval x = .ok () ↔
        (act j = true → role.Sat t x j ∧ (checkBody j (role.roleOf j)).eval x = .ok ()) := by
    intro j
    unfold forLegStep
    simp only [Query.bind, Bind.bind, Except.bind, hAct j]
    cases hAj : act j with
    | false => simp [Query.branch, Query.pure]
    | true =>
      simp only [Query.branch, ↓reduceIte, true_implies]
      cases hR : (role.check (l := l) t j).eval x with
      | error e =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨hSat, _⟩
        have hOk : (role.check (l := l) t j).eval x = .ok (role.roleOf j) :=
          (role.check_eval_ok_iff t j x (role.roleOf j)).mpr ⟨rfl, hSat⟩
        rw [hR] at hOk
        cases hOk
      | ok m =>
        obtain ⟨rfl, hSat⟩ := (role.check_eval_ok_iff t j x m).mp hR
        dsimp only
        cases hB : (checkBody j (role.roleOf j)).eval x with
        | error _ => simp [hSat]
        | ok _ => simp [Query.pure, hSat]
  have hFold : ∀ xs : List (Fin t.count),
      xs.foldlM (fun (_ : Unit) j => (forLegStep t active role checkBody (fun _ _ => ()) j ()).eval x) () =
        .ok () ↔ ∀ j ∈ xs, (forLegStep t active role checkBody (fun _ _ => ()) j ()).eval x = .ok () := by
    intro xs
    induction xs with
    | nil => simp [Pure.pure, Except.pure]
    | cons j rest ih =>
      simp only [List.foldlM_cons, List.mem_cons, forall_eq_or_imp]
      cases (forLegStep t active role checkBody (fun _ _ => ()) j ()).eval x with
      | error _ => simp [Bind.bind, Except.bind]
      | ok _ => exact by simp only [Bind.bind, Except.bind, true_and, ih]
  unfold forLegsAll
  rw [forLegs_eval_foldlM, hFold]
  exact ⟨fun h j => (hStep j).mp (h j (List.mem_finRange j)), fun h j _ => (hStep j).mpr (h j)⟩

/-- Run-level `iff` for `forLegs` at any decoded state (works at `serializeTx` and mid-pipeline
    states via `decodeSlots_dirty`). -/
theorem forLegs_run_iff (t : SlotTable ι) (active : Fin t.count → Query ι l Bool)
    (role : TrailRole ι t.count) (body : Fin t.count → Option ι → Query ι l γ)
    (init : δ) (comb : δ → γ → δ) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s u : SvmState} {res : δ} (hDec : Query.Decodes l x cur s)
    (ht : t.FitsTable x) (hwf : role.WellFormed t.stride)
    (hAct : ∀ j, (active j).bounded x)
    (hBody : ∀ j, (active j).eval x = .ok true → role.Sat t x j →
      (body j (role.roleOf j)).bounded x) :
    (forLegs t active role body init comb).run cur s = .ok res u ↔
      u = s ∧ (forLegs t active role body init comb).eval x = .ok res :=
  Query.run_ok_iff_eval _ hDec (forLegs_bounded t active role body init comb ht hwf hAct hBody)

/-- Specialization of `forLegs_eval` to `forLegsSum` (Vault NAV sum over active legs). -/
theorem forLegsSum_eval (t : SlotTable ι) (active : Fin t.count → Query ι l Bool)
    (role : TrailRole ι t.count) (valBody : Fin t.count → Option ι → Query ι l UInt64)
    (init : UInt64) (x : Query.Inputs ι) (act : Nat → Bool) (val : Nat → UInt64)
    (hAct : ∀ j : Fin t.count, (active j).eval x = .ok (act j.val))
    (hRole : ∀ j : Fin t.count, act j.val = true → role.Sat t x j)
    (hBody : ∀ j : Fin t.count, act j.val = true →
      (valBody j (role.roleOf j)).eval x = .ok (val j.val)) :
    (forLegsSum t active role valBody init).eval x =
      .ok ((List.range t.count).foldl (fun acc j => if act j then acc + val j else acc) init) :=
  forLegs_eval t active role valBody init (fun acc v => acc + v) x act val hAct hRole hBody

end ForLegsRead

/-! ### 3. `Writes.forLegs` & Sequential Read-After-Write Leg Loop (`runForLegsWrite`) -/

section ForLegsWrite

variable {ι : Type}

/-- Declarative per-leg write batch over `t : SlotTable ι` (`Writes.forLegs` in `#139`). -/
@[inline] def writesForLegs (t : SlotTable ι) (active : Fin t.count → Bool)
    (perLeg : Fin t.count → List (Nat × UInt64)) : LeanSVM.Writes :=
  t.mapSlotsWhen active perLeg

theorem writesForLegs_fits (t : SlotTable ι) {dataSize : Nat} (hSz : t.totalSize ≤ dataSize)
    (active : Fin t.count → Bool) (perLeg : Fin t.count → List (Nat × UInt64))
    (hf : ∀ j : Fin t.count, active j = true → SlotFieldsFit t.stride (perLeg j)) :
    Contract.Fits dataSize (writesForLegs t active perLeg).words :=
  t.mapSlotsWhen_fits hSz hf

/-- Sequential mutating leg loop over an arbitrary list of leg indices `xs`. -/
@[inline] def runForLegsWriteList {n : Nat} (step : Fin n → Query.Cursor ι → SolanaM Unit)
    (cur : Query.Cursor ι) : List (Fin n) → SolanaM Unit
  | [] => Pure.pure ()
  | j :: rest => step j cur >>= fun _ => runForLegsWriteList step cur rest

/-- Sequential mutating leg loop over every leg `0 .. t.count - 1`. -/
@[inline] def runForLegsWrite (t : SlotTable ι)
    (step : Fin t.count → Query.Cursor ι → SolanaM Unit) (cur : Query.Cursor ι) : SolanaM Unit :=
  runForLegsWriteList step cur (List.finRange t.count)

/-- Executing `runForLegsWriteList` where each step `j` writes `t.writeSlot j` when `active j`
    produces the exact `Contract.writeWords` of `mapSlotsWhenList`. -/
theorem runForLegsWriteList_eq_writeWords (t : SlotTable ι)
    (active : Fin t.count → Bool) (perLeg : Fin t.count → List (Nat × UInt64))
    (step : Fin t.count → Query.Cursor ι → SolanaM Unit) (cur : Query.Cursor ι)
    (hStep : ∀ j (st : SvmState),
      step j cur st = .ok () (if active j then
        Contract.writeWords (AccountView.dataPtr (cur.slot t.acct)) st (t.writeSlot j (perLeg j)).words
      else st))
    (xs : List (Fin t.count)) (s : SvmState) :
    runForLegsWriteList step cur xs s =
      .ok () (Contract.writeWords (AccountView.dataPtr (cur.slot t.acct)) s
        (t.mapSlotsWhenList active perLeg xs).words) := by
  induction xs generalizing s with
  | nil => rfl
  | cons j rest ih =>
    simp only [runForLegsWriteList, Bind.bind, SolanaM.bind, hStep j s,
      SlotTable.mapSlotsWhenList, writesAppend, writesWhen, DslStageCheckKit.writeWords_append]
    cases active j with
    | false => simpa only [Bool.false_eq_true, ↓reduceIte, Contract.writeWords] using ih s
    | true => simpa only [↓reduceIte] using ih _

/-- Whole-loop operational equivalence: `runForLegsWrite` equals `Contract.writeWords` of
    `writesForLegs t active perLeg`. -/
theorem runForLegsWrite_eq_writeWords (t : SlotTable ι)
    (active : Fin t.count → Bool) (perLeg : Fin t.count → List (Nat × UInt64))
    (step : Fin t.count → Query.Cursor ι → SolanaM Unit) (cur : Query.Cursor ι)
    (hStep : ∀ j (st : SvmState),
      step j cur st = .ok () (if active j then
        Contract.writeWords (AccountView.dataPtr (cur.slot t.acct)) st (t.writeSlot j (perLeg j)).words
      else st))
    (s : SvmState) :
    runForLegsWrite t step cur s =
      .ok () (Contract.writeWords (AccountView.dataPtr (cur.slot t.acct)) s
        (writesForLegs t active perLeg).words) :=
  runForLegsWriteList_eq_writeWords t active perLeg step cur hStep (List.finRange t.count) s

/-- **Cross-Slot Read-After-Write Frame**: a body step writing ONLY slot `j` preserves every
    `readU64` in every other slot `k ≠ j`. -/
theorem forLegsWrite_step_preserves_other_slot (t : SlotTable ι) {p : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64) {j k : Fin t.count} (hne : k ≠ j)
    {fields : List (Nat × UInt64)} (hf : SlotFieldsFit t.stride fields)
    {off : Nat} (hoff : off + 8 ≤ t.stride) :
    (Contract.writeWords p st (t.writeSlot j fields).words).readU64 (p + t.fieldOff k.val off) =
      st.readU64 (p + t.fieldOff k.val off) :=
  t.writeSlot_readU64_other_slot hNoWrap hne hf hoff

private theorem writeWords_mapSlotsWhenList_preserves_not_mem (t : SlotTable ι) {p : Ptr}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64)
    (active : Fin t.count → Bool) (perLeg : Fin t.count → List (Nat × UInt64))
    (hf : ∀ j : Fin t.count, active j = true → SlotFieldsFit t.stride (perLeg j))
    (xs : List (Fin t.count)) {k : Fin t.count} (hNotMem : k ∉ xs)
    {off : Nat} (hoff : off + 8 ≤ t.stride) (st : SvmState) :
    (Contract.writeWords p st (t.mapSlotsWhenList active perLeg xs).words).readU64
      (p + t.fieldOff k.val off) = st.readU64 (p + t.fieldOff k.val off) := by
  induction xs generalizing st with
  | nil => rfl
  | cons j rest ih =>
    have hNe : k ≠ j := fun hEq => hNotMem (hEq ▸ List.mem_cons_self)
    have hNotRest : k ∉ rest := fun hm => hNotMem (List.mem_cons_of_mem _ hm)
    simp only [SlotTable.mapSlotsWhenList, writesAppend, writesWhen,
      DslStageCheckKit.writeWords_append]
    cases hAj : active j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Contract.writeWords]
      exact ih hNotRest st
    | true =>
      simp only [↓reduceIte]
      rw [ih hNotRest]
      exact t.writeSlot_readU64_other_slot hNoWrap hNe (hf j hAj) hoff

private theorem finRange_split (n : Nat) (k : Fin n) :
    ∃ pre suf : List (Fin n), List.finRange n = pre ++ k :: suf ∧ k ∉ suf := by
  have hMem : k ∈ List.finRange n := List.mem_finRange k
  have hNodup : (List.finRange n).Nodup := List.nodup_finRange n
  obtain ⟨pre, suf, hEq⟩ := List.append_of_mem hMem
  rw [hEq] at hNodup
  have hSub : (k :: suf).Nodup := (List.nodup_append.mp hNodup).2.1
  exact ⟨pre, suf, hEq, (List.nodup_cons.mp hSub).1⟩

private theorem mapSlotsWhenList_append (t : SlotTable ι) (active : Fin t.count → Bool)
    (perLeg : Fin t.count → List (Nat × UInt64)) (xs ys : List (Fin t.count)) :
    (t.mapSlotsWhenList active perLeg (xs ++ ys)).words =
      (t.mapSlotsWhenList active perLeg xs).words ++ (t.mapSlotsWhenList active perLeg ys).words := by
  simp only [SlotTable.mapSlotsWhenList_words, List.flatMap_append]

/-- **Whole-Loop In-Slot Read-After-Write Theorem (`#139`)**:
    After running `writesForLegs t active perLeg` across all legs `0 .. t.count - 1`, for ANY
    active leg `k` whose `perLeg k = pre ++ (off, v) :: suf` (with `suf` disjoint from `[off, off+8)`
    within `t.stride`), reading `p + t.fieldOff k.val off` returns `v` — even though subsequent
    iterations `j > k` wrote to slots `j ≠ k`! -/
theorem writesForLegs_readAfterWrite (t : SlotTable ι) {p : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64)
    (active : Fin t.count → Bool) (perLeg : Fin t.count → List (Nat × UInt64))
    (hf : ∀ j : Fin t.count, active j = true → SlotFieldsFit t.stride (perLeg j))
    (k : Fin t.count) (hAct : active k = true)
    (pre suf : List (Nat × UInt64)) (off : Nat) (v : UInt64)
    (hSplit : perLeg k = pre ++ (off, v) :: suf)
    (hSufDisj : ∀ f ∈ suf, f.1 + 8 ≤ off ∨ off + 8 ≤ f.1) :
    (Contract.writeWords p st (writesForLegs t active perLeg).words).readU64
      (p + t.fieldOff k.val off) = v := by
  obtain ⟨preLegs, sufLegs, hRange, hNotSuf⟩ := finRange_split t.count k
  unfold writesForLegs SlotTable.mapSlotsWhen
  rw [hRange, mapSlotsWhenList_append, DslStageCheckKit.writeWords_append]
  simp only [SlotTable.mapSlotsWhenList, writesAppend, writesWhen, hAct, ↓reduceIte,
    DslStageCheckKit.writeWords_append]
  have hOffFit : off + 8 ≤ t.stride := hf k hAct (off, v) (by rw [hSplit]
                                                              simp)
  rw [writeWords_mapSlotsWhenList_preserves_not_mem t hNoWrap active perLeg hf sufLegs hNotSuf
    hOffFit]
  rw [t.writeSlot_words, hSplit, List.map_append, List.map_cons]
  have hOffPtr := t.ptr_fieldOff_toNat hNoWrap k off 8 (by omega) hOffFit
  have hSlotEnd := t.slotOffNat_add_stride_le k.isLt
  apply DslStageCheckKit.writeWords_readU64_last p _ _ _ (t.fieldOff k.val off) v (by omega)
  · intro f hfm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfm
    have hgFit : g.1 + 8 ≤ t.stride := hf k hAct g (by rw [hSplit]
                                                       exact List.mem_append_right _
                                                         (List.mem_cons_of_mem _ hg))
    have hgPtr := t.ptr_fieldOff_toNat hNoWrap k g.1 8 (by omega) hgFit
    dsimp only
    omega
  · intro f hfm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfm
    have hgFit : g.1 + 8 ≤ t.stride := hf k hAct g (by rw [hSplit]
                                                       exact List.mem_append_right _
                                                         (List.mem_cons_of_mem _ hg))
    have hgPtr := t.ptr_fieldOff_toNat hNoWrap k g.1 8 (by omega) hgFit
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold spansDisjoint
    dsimp only
    rcases hSufDisj g hg with hL | hR
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- **Whole-Loop `MemStackOr` Frame for Compositional Pre-Stage (`#15`)**:
    Writing `writesForLegs t active perLeg` touches ONLY `dirtyData b [index t.acct]`, so
    `decodeSlots_dirty` immediately reconstructs `Query.Decodes` for any subsequent
    `VerifiedHandler` / `VerifiedCpiHandler2` / `CpiUpdate2` stage! -/
theorem writesForLegs_memStackOr {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (t : SlotTable ι)
    (hNd : b.nonDup (index t.acct) = true)
    (hSz : t.totalSize ≤ (b.acct (index t.acct)).data.size)
    (active : Fin t.count → Bool) (perLeg : Fin t.count → List (Nat × UInt64))
    (hf : ∀ j : Fin t.count, active j = true → SlotFieldsFit t.stride (perLeg j))
    (s : SvmState) :
    MemStackOr s (Contract.writeWords (b.dataPtr (index t.acct)) s
        (writesForLegs t active perLeg).words)
      (dirtyData b [index t.acct]) :=
  DslPostStage.writeWords_memStackOr s hNd (writesForLegs_fits t hSz active perLeg hf)

end ForLegsWrite

/-! ### 3b. State-Dependent Sequential Leg Mutation (`runForLegsMut`) -/

section ForLegsMut

variable {ι : Type}

/-- Sequential state-dependent leg-mutation loop over `js`. Each leg step `j` observes the LIVE
    `SvmState` after legs `< j` and shared accumulator `acc`, either rejecting early or mutating
    memory and returning `acc'`. -/
def runForLegsMutList {n : Nat} {δ : Type}
    (step : Fin n → δ → Query.Cursor ι → SolanaM δ) (cur : Query.Cursor ι) :
    List (Fin n) → δ → SolanaM δ
  | [], acc => pure acc
  | j :: js, acc => fun s =>
      match step j acc cur s with
      | .err rc s' => .err rc s'
      | .ok acc' s' => runForLegsMutList step cur js acc' s'

/-- State-dependent sequential leg-mutation loop across all `t.count` legs of `t`. -/
def runForLegsMut (t : SlotTable ι) {δ : Type}
    (step : Fin t.count → δ → Query.Cursor ι → SolanaM δ) (cur : Query.Cursor ι) (init : δ) :
    SolanaM δ :=
  runForLegsMutList step cur (List.finRange t.count) init

/-- Splitting `runForLegsMutList` across an appended leg list `pre ++ suf`. -/
theorem runForLegsMutList_append {n : Nat} {δ : Type}
    (step : Fin n → δ → Query.Cursor ι → SolanaM δ) (cur : Query.Cursor ι)
    (pre suf : List (Fin n)) (acc : δ) (s : SvmState) :
    runForLegsMutList step cur (pre ++ suf) acc s =
      match runForLegsMutList step cur pre acc s with
      | .err rc s' => .err rc s'
      | .ok acc' s' => runForLegsMutList step cur suf acc' s' := by
  induction pre generalizing acc s with
  | nil => rfl
  | cons j js ih =>
    simp only [List.cons_append, runForLegsMutList]
    cases step j acc cur s with
    | err rc s' => rfl
    | ok acc' s' => exact ih acc' s'

/-- Early-exit rejection: if prefix `pre` succeeds at `(accMid, sMid)` and leg `j` fails with
    `.err rc sErr`, then `runForLegsMutList` rejects with `.err rc sErr` without running `suf`. -/
theorem runForLegsMutList_err_of_step_err {n : Nat} {δ : Type}
    {step : Fin n → δ → Query.Cursor ι → SolanaM δ} {cur : Query.Cursor ι}
    {pre suf : List (Fin n)} {j : Fin n} {acc accMid : δ} {s sMid sErr : SvmState} {rc : UInt64}
    (hPre : runForLegsMutList step cur pre acc s = .ok accMid sMid)
    (hErr : step j accMid cur sMid = .err rc sErr) :
    runForLegsMutList step cur (pre ++ j :: suf) acc s = .err rc sErr := by
  rw [runForLegsMutList_append, hPre]
  simp only [runForLegsMutList, hErr]

private theorem memStackOr_trans_same {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h1 : MemStackOr s1 s2 W) (h2 : MemStackOr s2 s3 W) : MemStackOr s1 s3 W :=
  fun a ha => (h2 a ha).trans (h1 a ha)

/-- General invariant + `MemStackOr` frame theorem over an arbitrary leg list `js`. -/
theorem runForLegsMutList_inv_frame {n : Nat} {δ : Type}
    {step : Fin n → δ → Query.Cursor ι → SolanaM δ} {cur : Query.Cursor ι}
    {W : Ptr → Prop} {Inv : List (Fin n) → δ → SvmState → Prop}
    (hStep : ∀ j js acc s acc' s',
      Inv (j :: js) acc s → step j acc cur s = .ok acc' s' → Inv js acc' s' ∧ MemStackOr s s' W)
    {js : List (Fin n)} {acc accEnd : δ} {s sEnd : SvmState} (hInv0 : Inv js acc s)
    (hRun : runForLegsMutList step cur js acc s = .ok accEnd sEnd) :
    Inv [] accEnd sEnd ∧ MemStackOr s sEnd W := by
  induction js generalizing acc s with
  | nil =>
    cases hRun
    exact ⟨hInv0, MemStackOr.refl sEnd W⟩
  | cons j rest ih =>
    simp only [runForLegsMutList] at hRun
    cases hOne : step j acc cur s with
    | err rc s' =>
      rw [hOne] at hRun
      cases hRun
    | ok acc' s' =>
      rw [hOne] at hRun
      obtain ⟨hInv', hFr'⟩ := hStep j rest acc s acc' s' hInv0 hOne
      obtain ⟨hInvEnd, hFrEnd⟩ := ih hInv' hRun
      exact ⟨hInvEnd, memStackOr_trans_same hFr' hFrEnd⟩

private theorem drop_finRange_cons {n k : Nat} (hk : k < n) :
    (List.finRange n).drop k = ⟨k, hk⟩ :: (List.finRange n).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa [List.length_finRange] using hk)]
  simp [List.getElem_finRange]

/-- **Indexed State-Dependent Loop Invariant + `MemStackOr` Frame (`#139` / `#15`)**:
    Tracks an index-dependent invariant `Inv k acc s` across legs `0 .. t.count - 1` alongside a
    `MemStackOr` write footprint `W` (e.g., `dirtyData b [index t.acct]`). -/
theorem runForLegsMut_inv_frame {t : SlotTable ι} {δ : Type}
    {step : Fin t.count → δ → Query.Cursor ι → SolanaM δ} {cur : Query.Cursor ι}
    {W : Ptr → Prop} {Inv : Nat → δ → SvmState → Prop}
    (hStep : ∀ (j : Fin t.count) acc s acc' s',
      Inv j.val acc s → step j acc cur s = .ok acc' s' → Inv (j.val + 1) acc' s' ∧ MemStackOr s s' W)
    {init accEnd : δ} {s sEnd : SvmState} (hInv0 : Inv 0 init s)
    (hRun : runForLegsMut t step cur init s = .ok accEnd sEnd) :
    Inv t.count accEnd sEnd ∧ MemStackOr s sEnd W := by
  let InvL : List (Fin t.count) → δ → SvmState → Prop :=
    fun rem acc st => ∃ k, k ≤ t.count ∧ rem = (List.finRange t.count).drop k ∧ Inv k acc st
  have hStepL : ∀ j js acc st acc' st', InvL (j :: js) acc st →
      step j acc cur st = .ok acc' st' → InvL js acc' st' ∧ MemStackOr st st' W := by
    rintro j js acc st acc' st' ⟨k, hkLe, hDrop, hIk⟩ hOne
    have hkLt : k < t.count := by
      have hL := congrArg List.length hDrop
      simp [List.length_drop, List.length_finRange] at hL
      omega
    rw [drop_finRange_cons hkLt] at hDrop
    injection hDrop with hjEq hJsEq
    subst hjEq
    obtain ⟨hI', hFr⟩ := hStep ⟨k, hkLt⟩ acc st acc' st' hIk hOne
    exact ⟨⟨k + 1, by omega, hJsEq, hI'⟩, hFr⟩
  obtain ⟨⟨k, hkLe, hNil, hIk⟩, hFr⟩ :=
    runForLegsMutList_inv_frame (Inv := InvL) hStepL ⟨0, Nat.zero_le _, rfl, hInv0⟩ hRun
  have hLen := congrArg List.length hNil
  simp [List.length_drop, List.length_finRange] at hLen
  exact ⟨(show k = t.count by omega) ▸ hIk, hFr⟩

/-- **Per-Slot Cross-Leg Preservation for State-Dependent Loops**:
    If each step `j` mutates only bytes inside slot `j` plus the sBPF stack, any slot `k ∉ js`
    has every byte of its slot preserved verbatim. -/
theorem runForLegsMutList_slot_preserves_other {t : SlotTable ι} {δ : Type}
    {step : Fin t.count → δ → Query.Cursor ι → SolanaM δ} {cur : Query.Cursor ι}
    {p : Ptr} (hNoWrap : p.toNat + t.totalSize ≤ 2 ^ 64)
    (hAboveStack : STACK_MEM_HI.toNat ≤ p.toNat)
    (hStep : ∀ j acc s acc' s', step j acc cur s = .ok acc' s' →
      MemStackOr s s' (inSpanNat (p + t.slotOff j.val) t.stride))
    {js : List (Fin t.count)} {k : Fin t.count} (hkNot : k ∉ js)
    {acc accEnd : δ} {s sEnd : SvmState}
    (hRun : runForLegsMutList step cur js acc s = .ok accEnd sEnd) :
    ∀ a, inSpanNat (p + t.slotOff k.val) t.stride a → sEnd.mem a = s.mem a := by
  induction js generalizing acc s with
  | nil =>
    cases hRun
    exact fun _ _ => rfl
  | cons j rest ih =>
    have hNe : k ≠ j := fun hEq => hkNot (by simp [hEq])
    have hkRest : k ∉ rest := fun hMem => hkNot (List.mem_cons_of_mem _ hMem)
    simp only [runForLegsMutList] at hRun
    cases hOne : step j acc cur s with
    | err rc s' =>
      rw [hOne] at hRun
      cases hRun
    | ok acc' s' =>
      rw [hOne] at hRun
      intro a ha
      rw [ih hkRest hRun a ha]
      have hPos : 0 < t.stride := by
        simp only [inSpanNat] at ha
        omega
      have hSlotNat : ∀ m : Fin t.count,
          (p + t.slotOff m.val).toNat = p.toNat + t.slotOffNat m.val := fun m => by
        simpa [SlotTable.fieldOff, SlotTable.fieldOffNat, SlotTable.slotOff] using
          t.ptr_fieldOff_toNat hNoWrap m 0 t.stride hPos (by omega)
      have hkN := hSlotNat k
      have hjN := hSlotNat j
      apply hStep j acc s acc' s' hOne a
      rintro (hSt | haj)
      · have := ha.1
        omega
      · have hNeVal : k.val ≠ j.val := fun h => hNe (Fin.ext h)
        simp only [SlotTable.slotOffNat, TypedArrayAuto.ArrayLayout.elemOff] at hkN hjN
        simp only [inSpanNat, SlotTable.stride] at ha haj
        rcases (show k.val + 1 ≤ j.val ∨ j.val + 1 ≤ k.val by omega) with hLt | hGt
        · have hM := Nat.mul_le_mul_right t.layout.stride hLt
          rw [Nat.add_mul, Nat.one_mul] at hM
          omega
        · have hM := Nat.mul_le_mul_right t.layout.stride hGt
          rw [Nat.add_mul, Nat.one_mul] at hM
          omega

end ForLegsMut

/-! ### 4. Zero-Heap sBPF Unrolling (`unroll_forLegs`) -/

/-- Flatten a `forLegs` / `TrailRole.check` / `writesForLegs` / `runForLegsWrite` /
    `runForLegsMut` expression into straight-line zero-allocation `SolanaM`, anchored to the
    spec by `verifiedBody`. -/
macro "unroll_forLegs " "[" ds:ident,* "]" t:term : term =>
  `(unroll_branch [
    LeanSVM.Verify.DslForLegs.TrailRole.check, LeanSVM.Verify.DslForLegs.TrailRole.roleOf,
    LeanSVM.Verify.DslForLegs.forLegStep, LeanSVM.Verify.DslForLegs.forLegs,
    LeanSVM.Verify.DslForLegs.forLegsAll, LeanSVM.Verify.DslForLegs.forLegsSum,
    LeanSVM.Verify.DslForLegs.writesForLegs, LeanSVM.Verify.DslForLegs.runForLegsWrite,
    LeanSVM.Verify.DslForLegs.runForLegsWriteList, LeanSVM.Verify.DslForLegs.runForLegsMut,
    LeanSVM.Verify.DslForLegs.runForLegsMutList, LeanSVM.Verify.DslLoop.SlotTable.mk',
    LeanSVM.Verify.DslLoop.SlotTable.base, LeanSVM.Verify.DslLoop.SlotTable.stride,
    LeanSVM.Verify.DslLoop.SlotTable.count, LeanSVM.Verify.DslLoop.SlotTable.slotOffNat,
    LeanSVM.Verify.DslLoop.SlotTable.slotOff, LeanSVM.Verify.DslLoop.SlotTable.fieldOffNat,
    LeanSVM.Verify.DslLoop.SlotTable.fieldOff, LeanSVM.Verify.DslLoop.SlotTable.acct,
    LeanSVM.Verify.DslLoop.SlotTable.layout, LeanSVM.Verify.DslLoop.SlotTable.byte,
    LeanSVM.Verify.DslLoop.SlotTable.tag, LeanSVM.Verify.DslLoop.SlotTable.word,
    LeanSVM.Verify.DslLoop.SlotTable.key, LeanSVM.Verify.DslLoop.SlotTable.sameKey,
    LeanSVM.Verify.DslLoop.SlotTable.foldSlots, LeanSVM.Verify.DslLoop.SlotTable.writeSlot,
    LeanSVM.Verify.DslLoop.SlotTable.mapSlotsWhen, LeanSVM.Verify.DslLoop.SlotTable.mapSlotsWhenList,
    LeanSVM.Verify.DslLoop.foldList, LeanSVM.Verify.DslLoop.writesAppend,
    LeanSVM.Verify.DslLoop.writesWhen, LeanSVM.Verify.TypedArrayAuto.ArrayLayout.hdrSize,
    LeanSVM.Verify.TypedArrayAuto.ArrayLayout.stride, LeanSVM.Verify.TypedArrayAuto.ArrayLayout.cap,
    LeanSVM.Verify.TypedArrayAuto.ArrayLayout.elemOff,
    List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, $ds,*] $t)

end LeanSVM.Verify.DslForLegs

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslForLegs."
