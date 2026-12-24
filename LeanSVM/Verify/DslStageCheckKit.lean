import LeanSVM.Verify.DslStageRunKit
import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslStageCheckKit

Deliverable for `lean-svm#149` (`lean-svm#128` item `#38` gap) — Per-Combinator Run-Level Kit:
Provides run-level `iff` characterizations for individual DSL combinators executing inside any
mid-pipeline stage (including states that do not start at `serializeTx`), plus byte-level
`writeU64` and `wordStores` read-after-write lemmas:
1. **Generic `Query` Run-Level Equivalence**:
   - `Query.run_ok_iff_eval`
   - `Query.check_run_iff`, `Query.check_run_err_iff`
   - `Query.bind_run_ok_iff`
2. **`AccountSpec.check` Run-Level `iff`**:
   - `AccountSpec.check_run_iff`
3. **`findMapList` Run-Level `iff`**:
   - `findMapList_run_iff`, `findMapList_run_state_iff`
4. **Byte-Level `writeU64` & `wordStores` Read-After-Write**:
   - `writeU64_mem_byte`
   - `writeWords_mem_outside`, `writeWords_readU64_outside`, `writeWords_readU64_last`
   - `wordStores_run_eq`, `wordStores_pure_run_iff`
   - `wordStores_readU64_mem`, `wordStores_readU64_outside`
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslStageCheckKit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslLoop LeanSVM.Verify.DslStageRunKit
open LeanSVM.Verify.TxCommitFrame

/-! ### 1. Generic `Query` Run-Level Equivalence -/

section QueryRun

variable {ι α β : Type} {l : Nat}

/-- Documented `run = eval` success corollary for any bounded `Query` at any state satisfying
    `Query.Decodes` (including mid-pipeline states via `decodeSlots_dirty`). -/
theorem Query.run_ok_iff_eval (q : Query ι l α) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s t : SvmState} {a : α} (hDec : Query.Decodes l x cur s) (hB : q.bounded x) :
    q.run cur s = .ok a t ↔ t = s ∧ q.eval x = .ok a := by
  rw [q.valid hDec hB]
  cases q.eval x with
  | error e => simp [Query.result]
  | ok v =>
    simp only [Query.result, SvmStep.ok.injEq, Except.ok.injEq]
    exact ⟨fun ⟨hv, ht⟩ => ⟨ht.symm, hv⟩, fun ⟨ht, hv⟩ => ⟨hv, ht.symm⟩⟩

/-- Unconditional run-level characterization of `Query.check` success (no `Decodes` needed). -/
theorem Query.check_run_iff (b : Bool) (err : UInt64) (cur : Query.Cursor ι) (s t : SvmState) :
    (Query.check (l := l) b err).run cur s = .ok () t ↔ t = s ∧ b = true := by
  cases b with
  | true =>
    simp only [Query.check, SolanaM.require, ↓reduceIte, SolanaM.pure, SvmStep.ok.injEq,
      true_and, and_true]
    exact eq_comm
  | false =>
    simp [Query.check, SolanaM.require, SolanaM.fail]

/-- Unconditional run-level characterization of `Query.check` rejection. -/
theorem Query.check_run_err_iff (b : Bool) (err e : UInt64) (cur : Query.Cursor ι)
    (s t : SvmState) :
    (Query.check (l := l) b err).run cur s = .err e t ↔ t = s ∧ b = false ∧ e = err := by
  cases b with
  | true => simp [Query.check, SolanaM.require, SolanaM.pure]
  | false =>
    simp only [Query.check, SolanaM.require, Bool.false_eq_true, ↓reduceIte, SolanaM.fail,
      SvmStep.err.injEq, true_and]
    exact ⟨fun ⟨he, ht⟩ => ⟨ht.symm, he.symm⟩, fun ⟨ht, he⟩ => ⟨he.symm, ht.symm⟩⟩

theorem Query.bind_run_ok_iff (q : Query ι l α) (f : α → Query ι l β)
    (cur : Query.Cursor ι) (s t : SvmState) (b : β) :
    (Query.bind q f).run cur s = .ok b t ↔
      ∃ a mid, q.run cur s = .ok a mid ∧ (f a).run cur mid = .ok b t := by
  simp only [Query.bind, Bind.bind, SolanaM.bind]
  cases hq : q.run cur s with
  | err e mid => simp
  | ok a mid =>
    constructor
    · intro h
      exact ⟨a, mid, rfl, h⟩
    · rintro ⟨a', mid', hEq, h⟩
      cases hEq
      exact h

end QueryRun

/-! ### 2. `AccountSpec.check` Run-Level `iff` -/

section AccountSpecRun

variable {ι α : Type} {l : Nat}

/-- Run-level `iff` for a single `AccountSpec.check` at any decoded state `s`. -/
theorem AccountSpec.check_run_iff (spec : AccountSpec ι) (i : ι)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s t : SvmState}
    (hDec : Query.Decodes l x cur s) (hWf : spec.WellFormed) :
    (spec.check (l := l) i).run cur s = .ok () t ↔ t = s ∧ spec.Sat x i := by
  rw [Query.run_ok_iff_eval _ hDec (AccountSpec.check_bounded i spec hWf x),
    AccountSpec.check_eval_ok_iff]

end AccountSpecRun

/-! ### 3. `findMapList` Run-Level `iff` -/

section LoopRun

variable {ι β γ α : Type} {l : Nat}

/-- State-direct run-level `iff` for `findMapList` (generic over `pred`, no `Query.Decodes`
    required when the caller has per-element run lemmas `(pred i).run cur s = .ok (p i) s`). -/
theorem findMapList_run_state_iff (pred : β → Query ι l Bool) (onHit : β → γ)
    (onMiss : Query ι l γ) (p : β → Bool) (xs : List β)
    (cur : Query.Cursor ι) (s t : SvmState) (v : γ)
    (hPred : ∀ i ∈ xs, (pred i).run cur s = .ok (p i) s) :
    (findMapList pred onHit onMiss xs).run cur s = .ok v t ↔
      match xs.find? p with
      | some k => t = s ∧ v = onHit k
      | none => onMiss.run cur s = .ok v t := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [findMapList, Query.bind_run_ok_iff, List.find?_cons]
    have hi := hPred i List.mem_cons_self
    constructor
    · rintro ⟨hit, mid, hRun, hBr⟩
      rw [hi] at hRun
      cases hRun
      cases hpi : p i with
      | true =>
        rw [hpi] at hBr
        simp only [Query.branch, ite_true, Query.pure, Pure.pure, SolanaM.pure,
          SvmStep.ok.injEq] at hBr
        exact ⟨hBr.2.symm, hBr.1.symm⟩
      | false =>
        rw [hpi] at hBr
        simp only [Query.branch, Bool.false_eq_true, ite_false] at hBr
        exact (ih (fun j hj => hPred j (List.mem_cons_of_mem _ hj))).mp hBr
    · intro h
      refine ⟨p i, s, hi, ?_⟩
      cases hpi : p i with
      | true =>
        rw [hpi] at h
        simp only [Query.branch, ite_true, Query.pure, Pure.pure, SolanaM.pure,
          SvmStep.ok.injEq]
        exact ⟨h.2.symm, h.1.symm⟩
      | false =>
        rw [hpi] at h
        simp only [Query.branch, Bool.false_eq_true, ite_false]
        exact (ih (fun j hj => hPred j (List.mem_cons_of_mem _ hj))).mpr h

/-- Decoded run-level `iff` for `findMapList` (generic over any pure-evaluated element query). -/
theorem findMapList_run_iff (pred : β → Query ι l Bool) (onHit : β → γ)
    (onMiss : Query ι l γ) (p : β → Bool) (xs : List β)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s t : SvmState} {v : γ}
    (hDec : Query.Decodes l x cur s)
    (hB : ∀ i ∈ xs, (pred i).bounded x) (hMiss : onMiss.bounded x)
    (hPred : ∀ i ∈ xs, (pred i).eval x = .ok (p i)) :
    (findMapList pred onHit onMiss xs).run cur s = .ok v t ↔
      t = s ∧
        match xs.find? p with
        | some k => v = onHit k
        | none => onMiss.eval x = .ok v := by
  rw [Query.run_ok_iff_eval _ hDec (findMapList_bounded pred onHit onMiss xs x hB hMiss),
    findMapList_eval_pure pred onHit onMiss p xs x hPred]
  cases xs.find? p with
  | none => rfl
  | some k =>
    simp only [Except.ok.injEq]
    exact ⟨fun ⟨ht, hk⟩ => ⟨ht, hk.symm⟩, fun ⟨ht, hk⟩ => ⟨ht, hk.symm⟩⟩

end LoopRun

/-! ### 4. Byte-Level `writeU64` & `wordStores` Read-After-Write -/

section WordStoresRaw

private theorem u64_add_cancel_beq (a k c : UInt64) : (a + k == a + c) = (k == c) := by
  by_cases h : k = c
  · subst h
    simp
  · have hne : a + k ≠ a + c := fun heq => h (by
      have hnat := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, UInt64.toNat_add] at hnat
      have hk := k.toNat_lt
      have hc := c.toNat_lt
      have hsz : UInt64.size = 2 ^ 64 := rfl
      exact UInt64.toNat_inj.mp (by omega))
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem u64_add_0_beq (a k : UInt64) : (a + k == a) = (k == 0) := by
  have h := u64_add_cancel_beq a k 0
  rwa [UInt64.add_zero] at h

/-- Byte `k < 8` written by `SvmState.writeU64` equals `(v >>> (k * 8)).toUInt8` (no-wrap free). -/
theorem writeU64_mem_at (s : SvmState) (addr v : UInt64) {k : Nat} (hk : k < 8) :
    (s.writeU64 addr v).mem (addr + UInt64.ofNat k) = (v >>> UInt64.ofNat (k * 8)).toUInt8 := by
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
      UInt64.add_assoc, show (4 : UInt64) + 2 = 6 from rfl, show (6 : UInt64) + 1 = 7 from rfl,
      show (4 : UInt64) + 1 = 5 from rfl, show (2 : UInt64) + 1 = 3 from rfl,
      u64_add_cancel_beq, u64_add_0_beq]
    simp only [show ∀ a b : UInt64, (a == b) = decide (a.toNat = b.toNat) from fun a b => by
      simp [BEq.beq, UInt64.toNat_inj]]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : 8 + i < 16 := by omega
    have h2 : 16 + i < 32 := by omega
    have h3 : 24 + i < 32 := by omega
    have h4 : 16 + (8 + i) = 24 + i := by omega
    have h5 : 32 + (8 + i) = 40 + i := by omega
    have h6 : 32 + (16 + i) = 48 + i := by omega
    have h7 : 32 + (24 + i) = 56 + i := by omega
    simp [hi, h1, h2, h3, h4, h5, h6, h7]

/-- Exact byte-level semantics of `SvmState.writeU64`: inside `[addr, addr + 8)` yields byte
    `(x.toNat - addr.toNat)` of `v` in little-endian order, and outside preserves `s.mem x`. -/
theorem writeU64_mem_byte (s : SvmState) (addr v x : UInt64) (hNoWrap : addr.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 addr v).mem x =
      if addr.toNat ≤ x.toNat ∧ x.toNat < addr.toNat + 8 then
        (v >>> UInt64.ofNat ((x.toNat - addr.toNat) * 8)).toUInt8
      else s.mem x := by
  by_cases hIn : addr.toNat ≤ x.toNat ∧ x.toNat < addr.toNat + 8
  · rw [ite_eq_left hIn]
    have hK : x = addr + UInt64.ofNat (x.toNat - addr.toNat) := by
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change x.toNat = (addr + UInt64.ofNat (x.toNat - addr.toNat)).toNat
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have hAt := writeU64_mem_at s addr v (k := x.toNat - addr.toNat) (by omega)
    rwa [← hK] at hAt
  · rw [ite_eq_right hIn]
    exact mem_writeU64_outside_span s addr x v hNoWrap (fun h => hIn h)

/-- `Contract.writeWords` preserves every byte outside every written 8-byte word span. -/
theorem writeWords_mem_outside (p : Ptr) (s : SvmState) (fs : Contract.Words) (x : Ptr)
    (hNoWrap : ∀ f ∈ fs, (p + f.1).toNat + 8 ≤ 2 ^ 64)
    (hOut : ∀ f ∈ fs, ¬ inSpan (p + f.1) 8 x) :
    (Contract.writeWords p s fs).mem x = s.mem x := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    simp only [Contract.writeWords]
    rw [ih _ (fun g hg => hNoWrap g (List.mem_cons_of_mem _ hg))
      (fun g hg => hOut g (List.mem_cons_of_mem _ hg))]
    exact mem_writeU64_outside_span s (p + f.1) x f.2
      (hNoWrap f List.mem_cons_self) (hOut f List.mem_cons_self)

/-- `Contract.writeWords` preserves `readU64 q` when `[q, q + 8)` is disjoint from every write. -/
theorem writeWords_readU64_outside (p : Ptr) (s : SvmState) (fs : Contract.Words) (q : Ptr)
    (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hNoWrap : ∀ f ∈ fs, (p + f.1).toNat + 8 ≤ 2 ^ 64)
    (hDisj : ∀ f ∈ fs, spansDisjoint (p + f.1) 8 q 8) :
    (Contract.writeWords p s fs).readU64 q = s.readU64 q := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    simp only [Contract.writeWords]
    rw [ih _ (fun g hg => hNoWrap g (List.mem_cons_of_mem _ hg))
      (fun g hg => hDisj g (List.mem_cons_of_mem _ hg))]
    exact readU64_writeU64_disjoint_span s (p + f.1) q f.2
      (hNoWrap f List.mem_cons_self) hq (hDisj f List.mem_cons_self)

/-- Splitting `Contract.writeWords` across list append. -/
theorem writeWords_append (p : Ptr) (s : SvmState) (fs1 fs2 : Contract.Words) :
    Contract.writeWords p s (fs1 ++ fs2) = Contract.writeWords p (Contract.writeWords p s fs1) fs2 := by
  induction fs1 generalizing s with
  | nil => rfl
  | cons f rest ih => exact ih _

/-- Read-after-write for `Contract.writeWords`: if `(off, v)` appears in `fs = pre ++ (off, v) :: suf`
    and every later write in `suf` is disjoint from `[p + off, p + off + 8)`, reading `p + off`
    returns `v`. -/
theorem writeWords_readU64_last (p : Ptr) (s : SvmState)
    (pre suf : Contract.Words) (off v : UInt64)
    (hOff : (p + off).toNat + 8 ≤ 2 ^ 64)
    (hSufNoWrap : ∀ f ∈ suf, (p + f.1).toNat + 8 ≤ 2 ^ 64)
    (hSufDisj : ∀ f ∈ suf, spansDisjoint (p + f.1) 8 (p + off) 8) :
    (Contract.writeWords p s (pre ++ (off, v) :: suf)).readU64 (p + off) = v := by
  rw [writeWords_append]
  simp only [Contract.writeWords]
  rw [writeWords_readU64_outside p _ suf (p + off) hOff hSufNoWrap hSufDisj,
    readU64_writeU64_same']

/-- Exact operational semantics of `wordStores p fs tail s`. -/
theorem wordStores_run_eq (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit) (s : SvmState) :
    wordStores p fs tail s = tail (Contract.writeWords p s fs) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    simp only [wordStores, storeU64, rawStoreU64, Bind.bind, SolanaM.bind, Contract.writeWords]
    exact ih _

/-- Run-level `iff` for `wordStores p fs (Pure.pure ())`. -/
theorem wordStores_pure_run_iff (p : Ptr) (fs : Contract.Words) (s t : SvmState) :
    wordStores p fs (Pure.pure ()) s = .ok () t ↔ t = Contract.writeWords p s fs := by
  rw [wordStores_run_eq]
  simp only [Pure.pure, SolanaM.pure, SvmStep.ok.injEq, true_and]
  exact eq_comm

/-- Run-level read-after-write for `wordStores`: after
    `wordStores p (pre ++ (off, v) :: suf) (Pure.pure ()) s = .ok () t`,
    reading `p + off` yields `v` whenever `suf` is disjoint from `[p + off, p + off + 8)`. -/
theorem wordStores_readU64_mem (p : Ptr) (pre suf : Contract.Words) (off v : UInt64)
    {s t : SvmState}
    (hRun : wordStores p (pre ++ (off, v) :: suf) (Pure.pure ()) s = .ok () t)
    (hOff : (p + off).toNat + 8 ≤ 2 ^ 64)
    (hSufNoWrap : ∀ f ∈ suf, (p + f.1).toNat + 8 ≤ 2 ^ 64)
    (hSufDisj : ∀ f ∈ suf, spansDisjoint (p + f.1) 8 (p + off) 8) :
    t.readU64 (p + off) = v := by
  rw [(wordStores_pure_run_iff p _ s t).mp hRun]
  exact writeWords_readU64_last p s pre suf off v hOff hSufNoWrap hSufDisj

/-- Run-level frame for `wordStores`: any 8-byte word `q` disjoint from all `fs` is preserved. -/
theorem wordStores_readU64_outside (p : Ptr) (fs : Contract.Words) (q : Ptr)
    {s t : SvmState} (hRun : wordStores p fs (Pure.pure ()) s = .ok () t)
    (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hNoWrap : ∀ f ∈ fs, (p + f.1).toNat + 8 ≤ 2 ^ 64)
    (hDisj : ∀ f ∈ fs, spansDisjoint (p + f.1) 8 q 8) :
    t.readU64 q = s.readU64 q := by
  rw [(wordStores_pure_run_iff p fs s t).mp hRun]
  exact writeWords_readU64_outside p s fs q hq hNoWrap hDisj

end WordStoresRaw

end LeanSVM.Verify.DslStageCheckKit

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslStageCheckKit."
