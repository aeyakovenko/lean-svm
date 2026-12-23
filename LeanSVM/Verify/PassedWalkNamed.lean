import LeanSVM.Verify.PassedWalkWorks

/-!
# Which record names which passed account, and where each write comes from (lean-svm#188)

Both speak about `Walk.eval`, over the table as the call found it.

* `eval_named`: the keys held by the records in use are the keys of the passed accounts, each as often.
* `eval_settles`: what was written into a passed account is what `step` computes from the record that names it and
  from the account as it was, with the state left by the accounts before it. It asks for `RecordsKept`.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  LeanSVM.Verify.DslLifecycle

namespace Walk
variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}

/-- `step` writes no part of a record's used byte, id or key. The lookup of pass 2 then finds the same record as
    pass 1; without this an earlier turn could turn its own record into the record of a later account. -/
def RecordsKept (w : Walk n len la lr α γ δ ρ) : Prop :=
  ∀ v, ∀ f ∈ (w.step.recWords v).words,
    (f.1.toNat + 8 ≤ w.table.used.toNat ∨ w.table.used.toNat + 1 ≤ f.1.toNat) ∧
    (f.1.toNat + 8 ≤ w.table.id.toNat ∨ w.table.id.toNat + 8 ≤ f.1.toNat) ∧
    (f.1.toNat + 8 ≤ w.table.key.toNat ∨ w.table.key.toNat + 32 ≤ f.1.toNat)

/-! ### Bytes of a table under word writes -/

private theorem read_patch_outside {t : ByteArray} {off i : Nat} {v : UInt64} (out : i < off ∨ off + 8 ≤ i) :
    byteArrayRead (patch t off (u64ToLeBytes v)) i = byteArrayRead t i := by
  have length : (u64ToLeBytes v).length = 8 := rfl
  by_cases inside : i < t.size
  · rw [patch_byte inside]
    rcases out with below | above
    · rw [ite_eq_right (by omega)]
      simp [byteArrayRead, inside]
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega)]
      simp [byteArrayRead, inside]
  · simp [byteArrayRead, patch_size, inside]

private theorem read_outside : ∀ (fs : Contract.Words) (t : ByteArray) (i : Nat),
    (∀ f ∈ fs, i < f.1.toNat ∨ f.1.toNat + 8 ≤ i) → byteArrayRead (applyWordsBytes t fs) i = byteArrayRead t i
  | [], _, _, _ => rfl
  | f :: fs, t, i, out => by
    change byteArrayRead (applyWordsBytes (patch t f.1.toNat (u64ToLeBytes f.2)) fs) i = _
    rw [read_outside fs _ i fun g m => out g (List.mem_cons_of_mem _ m)]
    exact read_patch_outside (out f List.mem_cons_self)

private theorem read_zeroed : ∀ (fs : Contract.Words) (t : ByteArray) (i : Nat), (∀ f ∈ fs, f.2 = 0) →
    (∃ f ∈ fs, f.1.toNat ≤ i ∧ i < f.1.toNat + 8) → byteArrayRead (applyWordsBytes t fs) i = 0
  | [], _, _, _, covered => by
    obtain ⟨_, m, -⟩ := covered
    exact nomatch m
  | f :: fs, t, i, zero, covered => by
    change byteArrayRead (applyWordsBytes (patch t f.1.toNat (u64ToLeBytes f.2)) fs) i = 0
    by_cases later : ∃ g ∈ fs, g.1.toNat ≤ i ∧ i < g.1.toNat + 8
    · exact read_zeroed fs _ i (fun g m => zero g (List.mem_cons_of_mem _ m)) later
    have here : f.1.toNat ≤ i ∧ i < f.1.toNat + 8 := by
      obtain ⟨g, m, at_⟩ := covered
      rcases List.mem_cons.mp m with rfl | m
      · exact at_
      · exact absurd ⟨g, m, at_⟩ later
    rw [read_outside fs _ i fun g m => ?_]
    · rw [zero f List.mem_cons_self]
      by_cases inside : i < t.size
      · rw [patch_byte inside, ite_eq_left here.1]
        have zeros : u64ToLeBytes 0 = List.replicate 8 0 := by decide
        rw [zeros, List.getElem?_replicate, ite_eq_left (by omega)]
        rfl
      · simp [byteArrayRead, patch_size, inside]
    · by_cases at_ : g.1.toNat ≤ i ∧ i < g.1.toNat + 8
      · exact absurd ⟨g, m, at_⟩ later
      · omega

/-- `u` holds what `t` holds in `m` bytes from `a`. -/
private def Same (t u : ByteArray) (a m : Nat) : Prop := ∀ i, a ≤ i → i < a + m → byteArrayRead u i = byteArrayRead t i

private theorem Same.u64 {t u : ByteArray} {a m off : Nat} (same : Same t u a m) (le : a ≤ off)
    (inside : off + 8 ≤ a + m) : byteArrayReadU64 u off = byteArrayReadU64 t off := by
  unfold byteArrayReadU64 byteArrayReadU32
  repeat rw [same _ (by omega) (by omega)]

private theorem Same.pubkey {t u : ByteArray} {a m off : Nat} (same : Same t u a m) (le : a ≤ off)
    (inside : off + 32 ≤ a + m) : byteArrayReadPubkey u off = byteArrayReadPubkey t off := by
  unfold byteArrayReadPubkey
  rw [same.u64 le (by omega), same.u64 (off := off + 8) (by omega) (by omega),
    same.u64 (off := off + 16) (by omega) (by omega), same.u64 (off := off + 24) (by omega) (by omega)]

private theorem Same.extract {t u : ByteArray} {a m : Nat} (same : Same t u a m) (size : u.size = t.size) :
    u.extract a (a + m) = t.extract a (a + m) := by
  refine ByteArray.ext_getElem (by simp [size]) fun i hu ht => ?_
  have lu : a + i < u.size := by
    simp only [ByteArray.size_extract] at hu
    omega
  have lt : a + i < t.size := size ▸ lu
  have here := same (a + i) (by omega) (by
    simp only [ByteArray.size_extract] at hu
    omega)
  simp only [byteArrayRead, lu, lt, ↓reduceDIte] at here
  simpa only [ByteArray.getElem_extract] using here

/-! ### What pass 2 leaves of the table -/

private structure Fields (w : Walk n len la lr α γ δ ρ) (t u : ByteArray) (j : Nat) : Prop where
  used : Same t u (w.recAt j + w.table.used.toNat) 1
  id : Same t u (w.recAt j + w.table.id.toNat) 8
  key : Same t u (w.recAt j + w.table.key.toNat) 32

private def keyAt (w : Walk n len la lr α γ δ ρ) (t : ByteArray) (j : Nat) : Pubkey :=
  byteArrayReadPubkey t (w.recAt j + w.table.key.toNat)

/-- After the turns of `done`: the other records are as before, and every record is as before in its used byte, id
    and key, or released. -/
private structure Kept (w : Walk n len la lr α γ δ ρ) (t : ByteArray) (done : List TrailEntry) (u : ByteArray) :
    Prop where
  size : u.size = t.size
  untouched : ∀ j < w.table.count.toNat, (∀ e ∈ done, keyAt w t j ≠ e.key) → Same t u (w.recAt j) w.table.size.toNat
  fields : ∀ j < w.table.count.toNat, Fields w t u j ∨ byteArrayRead u (w.recAt j + w.table.used.toNat) = 0

/-- What `place t e = .ok j` says. -/
theorem place_ok {t : ByteArray} {e : TrailEntry} {j : Nat} (h : w.place t e = .ok j) :
    j < w.table.count.toNat ∧ w.inUse t j = true ∧
      byteArrayReadU64 t (w.recAt j + w.table.id.toNat) = w.idOf e ∧
      byteArrayReadPubkey t (w.recAt j + w.table.key.toNat) = e.key ∧
      ∀ k < j, (w.inUse t k && byteArrayReadU64 t (w.recAt k + w.table.id.toNat) == w.idOf e) = false := by
  unfold Walk.place at h
  split at h
  · cases h
  next k found =>
  split at h
  next key =>
    cases h
    obtain ⟨holds, member, first⟩ := List.find?_range_eq_some.mp found
    rw [Bool.and_eq_true] at holds
    exact ⟨List.mem_range.mp member, holds.1, beq_iff_eq.mp holds.2, beq_iff_eq.mp key,
      fun k lt => by simpa only [Bool.not_eq_true'] using first k lt⟩
  · cases h

private theorem records_apart {j k : Nat} (ne : j ≠ k) :
    w.recAt j + w.table.size.toNat ≤ w.recAt k ∨ w.recAt k + w.table.size.toNat ≤ w.recAt j := by
  unfold Walk.recAt
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := Nat.mul_le_mul_right w.table.size.toNat (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right w.table.size.toNat (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at this
    omega

private theorem records_end (wf : w.WellFormed) {j : Nat} (lt : j < w.table.count.toNat) :
    w.recAt j + w.table.size.toNat < 2 ^ 64 := by
  obtain ⟨spec, -, -, -, room, -⟩ := wf.table
  have := spec.minSize.toNat_lt
  have mul := Nat.mul_le_mul_right w.table.size.toNat (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at mul
  unfold Walk.recAt
  omega

private theorem ok_bind {α' β : Type} {a : Except UInt64 α'} {f : α' → Except UInt64 β} {b : β}
    (h : (a >>= f) = .ok b) : ∃ v, a = .ok v ∧ f v = .ok b := by
  cases a with
  | error e => cases h
  | ok v => exact ⟨v, rfl, h⟩

/-- One turn of pass 2 finds the record that pass 1 found, holding what it held, and keeps `Kept`. -/
private theorem turn (wf : w.WellFormed) (kept : w.RecordsKept) {t : ByteArray} {done : List TrailEntry}
    {g g' : Walk.Done} {e : TrailEntry} {j : Nat} (inv : Kept w t done g.table) (new : ∀ d ∈ done, e.key ≠ d.key)
    (placed : w.place t e = .ok j) (stepped : w.writeStep g e = .ok g') :
    ∃ v, (w.step.compute g.state ((w.step.acc (w.step.row.eval (w.record t j))).eval e.acct.data)
        (w.step.row.eval (w.record t j))).eval = .ok v ∧ g'.state = w.step.next v ∧
      g'.passed = g.passed ++ [(e.key, (w.step.accWords v).words)] ∧ Kept w t (done ++ [e]) g'.table := by
  obtain ⟨lt, used, id, key, first⟩ := place_ok placed
  have fits := wf.record
  have usedIn : w.table.used.toNat + 1 ≤ w.table.size.toNat := fits.2.2.2.1
  have idIn : w.table.id.toNat + 8 ≤ w.table.size.toNat := fits.2.2.2.2.1
  have keyIn : w.table.key.toNat + 32 ≤ w.table.size.toNat := fits.2.2.2.2.2
  have whole : Same t g.table (w.recAt j) w.table.size.toNat :=
    inv.untouched j lt fun d m => by
      unfold keyAt
      rw [key]
      exact new d m
  have usedHere : w.inUse g.table j = true := by
    unfold Walk.inUse at used ⊢
    rw [whole _ (by omega) (by omega)]
    exact used
  have found : w.place g.table e = .ok j := by
    have find : ((List.range w.table.count.toNat).find? fun k =>
        w.inUse g.table k && byteArrayReadU64 g.table (w.recAt k + w.table.id.toNat) == w.idOf e) = some j := by
      refine List.find?_range_eq_some.mpr ⟨?_, List.mem_range.mpr lt, fun k below => ?_⟩
      · rw [usedHere, whole.u64 (by omega) (by omega), id]
        simp
      have klt : k < w.table.count.toNat := Nat.lt_trans below lt
      rcases inv.fields k klt with same | released
      · have before := first k below
        unfold Walk.inUse at before ⊢
        rw [same.used _ (Nat.le_refl _) (by omega), same.id.u64 (Nat.le_refl _) (Nat.le_refl _), before]
        rfl
      · unfold Walk.inUse
        rw [released]
        rfl
    unfold Walk.place
    rw [find]
    simp only [whole.pubkey (off := w.recAt j + w.table.key.toNat) (by omega) (by omega), key, beq_self_eq_true,
      ↓reduceIte]
  have record_ : w.record g.table j = w.record t j := by
    unfold Walk.record
    exact whole.extract inv.size
  unfold Walk.writeStep at stepped
  obtain ⟨j', found', stepped⟩ := ok_bind stepped
  rw [found] at found'
  cases found'
  obtain ⟨⟨s, av, rv⟩, one, stepped⟩ := ok_bind stepped
  unfold Walk.writeOne at one
  rw [record_] at one
  obtain ⟨v, computed, one⟩ := ok_bind one
  cases one
  cases stepped
  refine ⟨v, computed, rfl, rfl, ?_⟩
  -- the words of this turn: where they land
  let zero : Contract.Words := if w.step.clear v
    then (List.range (w.table.size.toNat / 8)).map fun k => (UInt64.ofNat (8 * k), 0) else []
  have size8 : w.table.size.toNat % 8 = 0 := fits.2.1
  have small : w.table.size.toNat < 65536 := fits.2.2.1
  have zeroAt : ∀ f ∈ zero, f.2 = 0 ∧ f.1.toNat + 8 ≤ w.table.size.toNat := by
    intro f m
    dsimp only [zero] at m
    split at m
    · obtain ⟨k, inside, rfl⟩ := List.mem_map.mp m
      have := List.mem_range.mp inside
      refine ⟨rfl, ?_⟩
      change (UInt64.ofNat (8 * k)).toNat + 8 ≤ _
      rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
      omega
    · exact nomatch m
  have shifted : ∀ (f : UInt64 × UInt64), f.1.toNat + 8 ≤ w.table.size.toNat →
      (f.1 + UInt64.ofNat (w.recAt j)).toNat = w.recAt j + f.1.toNat := by
    intro f le
    have := records_end wf lt
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show w.recAt j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  have inRecord : ∀ f ∈ (w.step.recWords v).words ++ zero, f.1.toNat + 8 ≤ w.table.size.toNat := by
    intro f m
    rcases List.mem_append.mp m with m | m
    · exact (wf.words v).2 f m
    · exact (zeroAt f m).2
  have outside : ∀ i, (i < w.recAt j ∨ w.recAt j + w.table.size.toNat ≤ i) →
      byteArrayRead (applyWordsBytes g.table (shift (w.recAt j) ((w.step.recWords v).words ++ zero))) i =
        byteArrayRead g.table i := by
    intro i away
    refine read_outside _ _ _ fun f m => ?_
    obtain ⟨f0, m0, rfl⟩ := List.mem_map.mp m
    have le := inRecord f0 m0
    change i < (f0.1 + UInt64.ofNat (w.recAt j)).toNat ∨ (f0.1 + UInt64.ofNat (w.recAt j)).toNat + 8 ≤ i
    rw [shifted f0 le]
    omega
  refine ⟨?_, fun k klt untouched => ?_, fun k klt => ?_⟩
  · change (applyWordsBytes g.table _).size = t.size
    rw [applyWordsBytes_size]
    exact inv.size
  · have ne : k ≠ j := fun same => untouched e (by simp) (by
      subst same
      exact key)
    have apart := records_apart (w := w) ne
    intro i lo hi
    change byteArrayRead (applyWordsBytes g.table _) i = _
    rw [outside i (by omega)]
    exact inv.untouched k klt (fun d m => untouched d (List.mem_append_left _ m)) i lo hi
  by_cases ne : k = j
  rotate_left
  · have apart := records_apart (w := w) ne
    have stays : ∀ i, w.recAt k ≤ i → i < w.recAt k + w.table.size.toNat →
        byteArrayRead (applyWordsBytes g.table (shift (w.recAt j) ((w.step.recWords v).words ++ zero))) i =
          byteArrayRead g.table i := fun i lo hi => outside i (by omega)
    rcases inv.fields k klt with same | released
    · refine .inl ⟨fun i lo hi => ?_, fun i lo hi => ?_, fun i lo hi => ?_⟩
      · exact (stays i (by omega) (by omega)).trans (same.used i lo hi)
      · exact (stays i (by omega) (by omega)).trans (same.id i lo hi)
      · exact (stays i (by omega) (by omega)).trans (same.key i lo hi)
    · exact .inr ((stays _ (by omega) (by omega)).trans released)
  subst ne
  by_cases cleared : w.step.clear v = true
  rotate_left
  · have none_ : zero = [] := by simp only [zero, cleared, Bool.false_eq_true, ↓reduceIte]
    have field : ∀ i, w.recAt k ≤ i → (∀ f ∈ (w.step.recWords v).words,
          i - w.recAt k < f.1.toNat ∨ f.1.toNat + 8 ≤ i - w.recAt k) → i < w.recAt k + w.table.size.toNat →
        byteArrayRead (applyWordsBytes g.table (shift (w.recAt k) ((w.step.recWords v).words ++ zero))) i =
          byteArrayRead t i := by
      intro i lo away hi
      rw [read_outside _ _ _ fun f m => ?_]
      · exact whole i lo hi
      obtain ⟨f0, m0, rfl⟩ := List.mem_map.mp m
      rw [none_, List.append_nil] at m0
      have le := (wf.words v).2 f0 m0
      have := away f0 m0
      change i < (f0.1 + UInt64.ofNat (w.recAt k)).toNat ∨ (f0.1 + UInt64.ofNat (w.recAt k)).toNat + 8 ≤ i
      rw [shifted f0 le]
      omega
    refine .inl ⟨fun i lo hi => ?_, fun i lo hi => ?_, fun i lo hi => ?_⟩
    · exact field i (by omega) (fun f m => by have := (kept v f m).1; omega) (by omega)
    · exact field i (by omega) (fun f m => by have := (kept v f m).2.1; omega) (by omega)
    · exact field i (by omega) (fun f m => by have := (kept v f m).2.2; omega) (by omega)
  · refine .inr ?_
    have all : zero = (List.range (w.table.size.toNat / 8)).map fun k => (UInt64.ofNat (8 * k), 0) := by
      simp only [zero, cleared, ↓reduceIte]
    change byteArrayRead (applyWordsBytes g.table (shift (w.recAt k) ((w.step.recWords v).words ++ zero))) _ = 0
    rw [show shift (w.recAt k) ((w.step.recWords v).words ++ zero) =
      shift (w.recAt k) (w.step.recWords v).words ++ shift (w.recAt k) zero from List.map_append,
      applyWordsBytes_append]
    refine read_zeroed _ _ _ (fun f m => ?_) ?_
    · obtain ⟨f0, m0, rfl⟩ := List.mem_map.mp m
      exact (zeroAt f0 m0).1
    let word : UInt64 × UInt64 := (UInt64.ofNat (8 * (w.table.used.toNat / 8)), 0)
    have listed : word ∈ zero := by
      rw [all]
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), rfl⟩
    refine ⟨_, List.mem_map.mpr ⟨word, listed, rfl⟩, ?_⟩
    have at_ : word.1.toNat = 8 * (w.table.used.toNat / 8) :=
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    have le := (zeroAt word listed).2
    change (word.1 + UInt64.ofNat (w.recAt k)).toNat ≤ _ ∧ _ < (word.1 + UInt64.ofNat (w.recAt k)).toNat + 8
    rw [shifted word le, at_]
    omega

/-! ### The whole of pass 2 -/

private theorem passed_grows : ∀ {es : List TrailEntry} {g g' : Walk.Done}, es.foldlM w.writeStep g = .ok g' →
    ∀ p ∈ g.passed, p ∈ g'.passed
  | [], _, _, h, _, m => by
    cases h
    exact m
  | e :: es, g, g', h, p, m => by
    rw [List.foldlM_cons] at h
    obtain ⟨next, first, rest⟩ := ok_bind h
    refine passed_grows rest p ?_
    unfold Walk.writeStep at first
    obtain ⟨_, -, first⟩ := ok_bind first
    obtain ⟨_, -, first⟩ := ok_bind first
    cases first
    exact List.mem_append_left _ m

/-- The state before each turn, and what each turn computed. -/
private theorem turns (wf : w.WellFormed) (kept : w.RecordsKept) {t : ByteArray} :
    ∀ (es done : List TrailEntry) (g g' : Walk.Done), Kept w t done g.table →
      ((done ++ es).map (·.key)).Nodup → (∀ e ∈ es, ∃ j, w.place t e = .ok j) →
      es.foldlM w.writeStep g = .ok g' →
      ∃ state : Nat → State, state 0 = g.state ∧ ∀ (p : Nat) (lt : p < es.length), ∃ j v,
        w.place t es[p] = .ok j ∧
        (w.step.compute (state p) ((w.step.acc (w.step.row.eval (w.record t j))).eval es[p].acct.data)
          (w.step.row.eval (w.record t j))).eval = .ok v ∧ state (p + 1) = w.step.next v ∧
        (es[p].key, (w.step.accWords v).words) ∈ g'.passed
  | [], _, g, _, _, _, _, _ => ⟨fun _ => g.state, rfl, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  | e :: es, done, g, g', inv, distinct, places, folded => by
    rw [List.foldlM_cons] at folded
    obtain ⟨mid, stepped, rest⟩ := ok_bind folded
    obtain ⟨j, placed⟩ := places e List.mem_cons_self
    have new : ∀ d ∈ done, e.key ≠ d.key := by
      intro d m same
      rw [List.map_append, List.nodup_append] at distinct
      exact distinct.2.2 _ (List.mem_map.mpr ⟨d, m, rfl⟩) _ (by simp) same.symm
    obtain ⟨v, computed, next, passed, inv'⟩ := turn wf kept inv new placed stepped
    obtain ⟨state, start, each⟩ := turns wf kept es (done ++ [e]) mid g' inv' (by simpa using distinct)
      (fun d m => places d (List.mem_cons_of_mem _ m)) rest
    refine ⟨fun p => match p with | 0 => g.state | p + 1 => state p, rfl, fun p lt => ?_⟩
    cases p with
    | zero =>
      refine ⟨j, v, placed, computed, start.trans next, passed_grows rest _ ?_⟩
      rw [passed]
      exact List.mem_append_right _ List.mem_cons_self
    | succ p => exact each p (Nat.lt_of_succ_lt_succ lt)

/-! ### What `eval = ok` says -/

private theorem folds {x : Query.Inputs (Fin n)} {slot : UInt64} {out : List (Pubkey × Contract.Words)}
    (h : w.eval x slot = .ok out) :
    ∃ (a : α) (s1 s2 : State) (g : Walk.Done),
      (guardedRead w.specs Err.invalidAccountData w.distinct w.read).eval x = .ok a ∧
      x.rest.foldlM (w.lookOne (x.acct w.table.acc).data) (w.start a slot) = .ok s1 ∧ (w.decide a s1).eval = .ok s2 ∧
      x.rest.foldlM w.writeStep ⟨s2, (x.acct w.table.acc).data, [], []⟩ = .ok g ∧ ∀ p ∈ g.passed, p ∈ out := by
  obtain ⟨a, s1, s2, g, sums, -, read, -, -, -, -, looked, decided, written, mapped⟩ := (eval_steps h).run
  refine ⟨a, s1, s2, g, read, looked, decided, written, fun p m => ?_⟩
  unfold Walk.eval at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨a', read', h⟩ := ok_bind h
  rw [read] at read'
  cases read'
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := ok_bind h
  split at h
  · cases h
  obtain ⟨s1', looked', h⟩ := ok_bind h
  rw [looked] at looked'
  cases looked'
  obtain ⟨s2', decided', h⟩ := ok_bind h
  rw [decided] at decided'
  cases decided'
  obtain ⟨g', written', h⟩ := ok_bind h
  rw [written] at written'
  cases written'
  obtain ⟨_, -, h⟩ := ok_bind h
  cases h
  exact List.mem_append_left _ m

private theorem looks_place {t : ByteArray} : ∀ {es : List TrailEntry} {s s' : State},
    es.foldlM (w.lookOne t) s = .ok s' → ∀ e ∈ es, ∃ j, w.place t e = .ok j
  | [], _, _, _, _, m => nomatch m
  | d :: es, s, s', h, e, m => by
    rw [List.foldlM_cons] at h
    obtain ⟨next, first, rest⟩ := ok_bind h
    rcases List.mem_cons.mp m with rfl | later
    · unfold Walk.lookOne at first
      obtain ⟨j, placed, -⟩ := ok_bind first
      exact ⟨j, placed⟩
    · exact looks_place rest e later

/-- Distinct members of `k`, at least as many as `k` is long, are `k` in another order. -/
private theorem perm_of {β : Type} [DecidableEq β] : ∀ (p k : List β), p.Nodup → (∀ a ∈ p, a ∈ k) →
    k.length ≤ p.length → k.Perm p
  | [], k, _, _, long => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp long)]
  | a :: p, k, distinct, inside, long => by
    rw [List.nodup_cons] at distinct
    have here := inside a List.mem_cons_self
    refine (List.perm_cons_erase here).trans (List.Perm.cons a (perm_of p (k.erase a) distinct.2 (fun b m => ?_) ?_))
    · exact (List.mem_erase_of_ne fun same : b = a => distinct.1 (same ▸ m)).mpr (inside b (List.mem_cons_of_mem _ m))
    · rw [List.length_erase_of_mem here]
      exact Nat.sub_le_of_le_add long

/-- **The items are exactly the ones in the table**: the keys held by the records in use are the keys of the passed
    accounts, each as often. -/
theorem eval_named {x : Query.Inputs (Fin n)} {slot : UInt64} {out : List (Pubkey × Contract.Words)}
    (h : w.eval x slot = .ok out) (distinct : (x.rest.map (·.key)).Nodup) :
    (((List.range w.table.count.toNat).filter (w.inUse (x.acct w.table.acc).data)).map fun j =>
      byteArrayReadPubkey (x.acct w.table.acc).data (w.recAt j + w.table.key.toNat)).Perm (x.rest.map (·.key)) := by
  obtain ⟨a, s1, s2, g, -, looked, -, -, -⟩ := folds h
  obtain ⟨-, -, -, -, -, -, -, -, count, -⟩ := (eval_steps h).run
  refine perm_of _ _ distinct (fun k m => ?_) ?_
  · obtain ⟨e, member, rfl⟩ := List.mem_map.mp m
    obtain ⟨j, placed⟩ := looks_place looked e member
    obtain ⟨lt, used, -, key, -⟩ := place_ok placed
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr lt, used⟩, key⟩
  · rw [List.length_map, List.length_map, ← List.countP_eq_length_filter, ← count]
    exact Nat.le_refl _

/-- **Each write comes from the account's own record.** `state p` is the state before the `p`-th passed account:
    `decide` gives `state 0`, and each turn gives the next. -/
theorem eval_settles (wf : w.WellFormed) (kept : w.RecordsKept) {x : Query.Inputs (Fin n)} {slot : UInt64}
    {out : List (Pubkey × Contract.Words)} (h : w.eval x slot = .ok out) (distinct : (x.rest.map (·.key)).Nodup) :
    let t := (x.acct w.table.acc).data
    ∃ (a : α) (s1 : State) (state : Nat → State),
      (guardedRead w.specs Err.invalidAccountData w.distinct w.read).eval x = .ok a ∧
      x.rest.foldlM (w.lookOne t) (w.start a slot) = .ok s1 ∧ (w.decide a s1).eval = .ok (state 0) ∧
      ∀ (p : Nat) (lt : p < x.rest.length), ∃ j v,
        j < w.table.count.toNat ∧ w.inUse t j = true ∧
        byteArrayReadU64 t (w.recAt j + w.table.id.toNat) = w.idOf x.rest[p] ∧
        byteArrayReadPubkey t (w.recAt j + w.table.key.toNat) = x.rest[p].key ∧
        (w.step.compute (state p) ((w.step.acc (w.step.row.eval (w.record t j))).eval x.rest[p].acct.data)
          (w.step.row.eval (w.record t j))).eval = .ok v ∧ state (p + 1) = w.step.next v ∧
        (x.rest[p].key, (w.step.accWords v).words) ∈ out := by
  intro t
  obtain ⟨a, s1, s2, g, read, looked, decided, written, listed⟩ := folds h
  have start : Kept w t [] t :=
    ⟨rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => .inl ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  obtain ⟨state, zero, each⟩ := turns wf kept x.rest [] ⟨s2, t, [], []⟩ g start distinct (looks_place looked) written
  refine ⟨a, s1, state, read, looked, zero ▸ decided, fun p lt => ?_⟩
  obtain ⟨j, v, placed, computed, next, member⟩ := each p lt
  obtain ⟨inside, used, id, key, -⟩ := place_ok placed
  exact ⟨j, v, inside, used, id, key, computed, next, listed _ member⟩

end Walk
end LeanSVM.Verify.PassedWalk
