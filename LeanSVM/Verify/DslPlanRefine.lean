import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPlanRefine

Deliverable for `lean-svm#128` Item `#30` — Tying a Pure Plan Spec to a Hand-Written Kernel Tail:
- `VerifiedTailHandler`: combines a declarative DSL header (`specs : List (ι × AccountSpec ι)`,
  `distinct`, `read : Query ι len.toNat α`, `compute : α → UInt64 → Query.Scalar β`) with an
  arbitrary hand-written / kernel tail `tail : α → UInt64 → β → Query.Cursor ι → SolanaM Unit`.
- `VerifiedTailHandler.performs` & `VerifiedTailHandler.run_error`: peels prefix/ixLen/header/clock/compute
  once and hands the caller the exact validated `(a, b)` and post-clock state `w`.
- `VerifiedTailHandler.verify_plan_contract` & `VerifiedTailHandler.verify_plan_contract_prefix`:
  lifts a single `tail_refines_plan` proof over the kernel tail into full end-to-end
  `HandlerContract.Contract.Validates` for both `h.run` and `h.entry`!
- `VerifiedTailHandler.verify_plan_step_prefix` & `VerifiedTailHandler.entry_error_prefix`:
  lifts a pure chain-level plan transition
  `planStep : Chain → Query.Inputs (Fin n) → UInt64 → Except UInt64 Chain` (ideal for Core
  Ops 10/11/12 hybrid ports) with backward refinement and exact header error-code preservation!
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPlanRefine

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Hybrid DSL-Header + Kernel-Tail Handler (`VerifiedTailHandler`) -/

/-- Declarative DSL header (`specs`, `distinct`, `read`, `compute`) paired with a hand-written
    kernel tail `tail : α → UInt64 → β → Query.Cursor ι → SolanaM Unit`. -/
structure VerifiedTailHandler (ι : Type) (len : UInt64) (α β : Type) where
  specs    : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read     : Query ι len.toNat α
  compute  : α → UInt64 → Query.Scalar β
  tail     : α → UInt64 → β → Query.Cursor ι → SolanaM Unit

namespace VerifiedTailHandler

variable {ι α β : Type} {len : UInt64} (h : VerifiedTailHandler ι len α β)

/-- Combined declarative header query (`AccountSpec` checks + distinctness + `read`). -/
@[inline] def header : Query ι len.toNat α :=
  guardedRead h.specs h.errAlias h.distinct h.read

/-- Execute the declarative header + clock + scalar compute, then hand off to `h.tail`. -/
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← h.header.run p
  let slot ← clock
  let b ← (h.compute a slot).run
  h.tail a slot b p

/-- Full serialized-input entrypoint for a `Fin n`-indexed `VerifiedTailHandler`. -/
@[inline] def entry {n : Nat} (h : VerifiedTailHandler (Fin n) len α β) (clock : SolanaM UInt64)
    (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  parsePrefixStrict n input dupErr >>= h.run clock

/-- Pure evaluation of the declarative header (`ixLen` + `specs` + `distinct` + `read` + `compute`). -/
def evalHeader (x : Query.Inputs ι) (slot : UInt64) : Except UInt64 (α × β) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← h.header.eval x
  let b ← (h.compute a slot).eval
  return (a, b)

/-- Validated header facts unpacked by `evalHeader_ok_iff` for the tail refinement proof. -/
structure HeaderOk (x : Query.Inputs ι) (slot : UInt64) (a : α) (b : β) : Prop where
  ixFits  : len.toNat ≤ x.ix.size
  specsOk : ∀ p ∈ h.specs, p.2.Sat x p.1
  distOk  : ∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2
  readOk  : h.read.eval x = .ok a
  compOk  : (h.compute a slot).eval = .ok b

theorem evalHeader_ok_iff (x : Query.Inputs ι) (slot : UInt64) (a : α) (b : β) :
    h.evalHeader x slot = .ok (a, b) ↔ h.HeaderOk x slot a b := by
  unfold evalHeader header
  split
  · rename_i hShort
    constructor
    · intro hEq
      cases hEq
    · intro hOk
      exact absurd hOk.ixFits (Nat.not_le.mpr hShort)
  · rename_i hFits
    have hGe : len.toNat ≤ x.ix.size := Nat.le_of_not_lt hFits
    simp only [succeeds_bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨a', hG, b', hC, rfl, rfl⟩
      obtain ⟨hS, hD, hR⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a').mp hG
      exact ⟨hGe, hS, hD, hR, hC⟩
    · intro hOk
      refine ⟨a, (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mpr
        ⟨hOk.specsOk, hOk.distOk, hOk.readOk⟩, b, hOk.compOk, rfl, rfl⟩

/-- SIMD-0460 read-bounds obligation for the declarative header. -/
def Bounded : Prop :=
  ∀ x : Query.Inputs ι, len.toNat ≤ x.ix.size → h.header.bounded x

/-- Construct `h.Bounded` directly from `AccountSpec.WellFormed` and `h.read.bounded`. -/
theorem bounded_of
    (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) :
    h.Bounded :=
  guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead

/-! ### 2. Generic Header-Peeling & Error-Preservation Theorems -/

/-- Exact handoff predicate from the declarative header to the kernel tail `h.tail`. -/
def Performs (out : SvmStep Unit) (w : SvmState) (p : Query.Cursor ι) (slot : UInt64) :
    Except UInt64 (α × β) → Prop
  | .error e => ∃ t, out = .err e t
  | .ok (a, b) => out = h.tail a slot b p w

/-- **Core Header-Peeling Theorem**: peels `ixLen`, `AccountSpec`s, `distinct`, `read`, `clock`,
    and `compute` in one step, preserving exact error codes on header failure and handing off
    directly to `h.tail a slot b p w` on header success. -/
theorem performs (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w) :
    h.Performs (h.run clock p s) w p slot (h.evalHeader x slot) := by
  have enough : decide (p.ix.len >= len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run evalHeader
  by_cases hIx : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, enough.mpr hIx, Nat.not_lt.mpr hIx, ↓reduceIte,
      Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, Except.pure,
      h.header.valid (reads hIx) (bound x hIx), Except.bind, Query.result]
    cases hq : h.header.eval x with
    | error e => exact ⟨s, rfl⟩
    | ok a =>
      simp only [Query.result, time, Query.Scalar.valid]
      cases hc : (h.compute a slot).eval with
      | error e => exact ⟨w, rfl⟩
      | ok b => rfl
  · simp only [SolanaM.require, mt enough.mp hIx, Nat.lt_of_not_ge hIx, ↓reduceIte]
    exact ⟨s, rfl⟩

/-- Exact error-code preservation whenever `h.evalHeader x slot` rejects. -/
theorem run_error (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w) (err : h.evalHeader x slot = .error e) :
    ∃ t, h.run clock p s = .err e t := by
  have hp := h.performs bound packet reads time
  rwa [err] at hp

/-- If `h.run clock p s = .ok () t`, then the declarative header succeeded with some `(a, b)`
    satisfying `h.HeaderOk x slot a b` AND `h.tail a slot b p w = .ok () t`! -/
theorem run_ok_elim (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι} {s w t : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w) (ok : h.run clock p s = .ok () t) :
    ∃ a b, h.HeaderOk x slot a b ∧ h.tail a slot b p w = .ok () t := by
  have hp := h.performs bound packet reads time
  cases hEv : h.evalHeader x slot with
  | error e =>
    rw [hEv] at hp
    obtain ⟨t', hErr⟩ := hp
    rw [ok] at hErr
    cases hErr
  | ok ab =>
    obtain ⟨a, b⟩ := ab
    rw [hEv] at hp
    dsimp only [Performs] at hp
    rw [ok] at hp
    exact ⟨a, b, (h.evalHeader_ok_iff x slot a b).mp hEv, hp.symm⟩

/-! ### 3. Pure Plan Contract Refinement (`planModel` & `verify_plan_contract`) -/

/-- Pure plan contract combining `h.evalHeader` with a tail contract `planContract`. -/
def planModel (planContract : Query.Inputs ι → UInt64 → α → β → Contract)
    (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  match h.evalHeader x slot with
  | .error _ => .require false
  | .ok (a, b) => planContract x slot a b

/-- **Contract Refinement Bridge (`verify_plan_contract`)**:
    Given ONLY a proof that the hand-written kernel tail `h.tail a slot b p w` validates
    `planContract x slot a b` under `h.HeaderOk x slot a b`, proves full end-to-end
    `(h.planModel planContract x slot).Validates pda scope c (h.run clock p st)`! -/
theorem verify_plan_contract (bound : h.Bounded)
    (planContract : Query.Inputs ι → UInt64 → α → β → Contract)
    {pda : Pubkey → Pubkey → Prop} {scope : Scope} {c : Chain}
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (tail_refines_plan : ∀ a b, h.HeaderOk x slot a b →
      (planContract x slot a b).Validates pda scope c (h.tail a slot b p w)) :
    (h.planModel planContract x slot).Validates pda scope c (h.run clock p s) := by
  have hp := h.performs bound packet reads time
  unfold planModel
  cases hEv : h.evalHeader x slot with
  | error e =>
    rw [hEv] at hp
    obtain ⟨t, hErr⟩ := hp
    rw [hErr]
    exact .err (by simp [Contract.Enabled])
  | ok ab =>
    obtain ⟨a, b⟩ := ab
    rw [hEv] at hp
    dsimp only [Performs] at hp
    rw [hp]
    exact tail_refines_plan a b ((h.evalHeader_ok_iff x slot a b).mp hEv)

/-- **Prefix Entrypoint Contract Refinement Bridge (`verify_plan_contract_prefix`)**:
    Lifts `tail_refines_plan` all the way through `parsePrefixStrict n` to `h.entry clock dupErr ACC_MEM_LO st`! -/
theorem verify_plan_contract_prefix {n : Nat} (h : VerifiedTailHandler (Fin n) len α β)
    (bound : h.Bounded)
    (planContract : Query.Inputs (Fin n) → UInt64 → α → β → Contract)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix n c ms sg ix pid) {st w : SvmState}
    (hMem : st.mem = S.slots.sPre.mem) (dupErr slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {pda : Pubkey → Pubkey → Prop}
    (time : clock st = .ok slot w)
    (tail_refines_plan : ∀ a b,
      let idx := prefixIndex n hLen
      let x := Query.inputs c ms sg ix pid idx
      h.HeaderOk x slot a b →
      (planContract x slot a b).Validates pda ⟨pid, ms, sg⟩ c
        (h.tail a slot b (Query.slotCursor S.slots idx) w)) :
    let idx := prefixIndex n hLen
    let x := Query.inputs c ms sg ix pid idx
    (h.planModel planContract x slot).Validates pda ⟨pid, ms, sg⟩ c
      (h.entry clock dupErr ACC_MEM_LO st) := by
  intro idx x
  have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := fun j => S.full (idx j) j.isLt
  have hParse := parsePrefixStrict_valid_mem n dupErr S.slots hLen hNd hMem
  have hEntry : h.entry clock dupErr ACC_MEM_LO st = h.run clock (Query.slotCursor S.slots idx) st := by
    unfold VerifiedTailHandler.entry
    simp only [Bind.bind, SolanaM.bind, hParse]
    rfl
  rw [hEntry]
  have hPacket : (Query.slotCursor S.slots idx).ix.len.toNat = x.ix.size := S.slots.ixSlice_len_toNat
  have hReads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x (Query.slotCursor S.slots idx) st :=
    fun hLe => Query.decodeSlots S.slots idx hNd
      (Query.Update.memStackOr_of_mem_eq hMem) hLe
  exact h.verify_plan_contract bound planContract hPacket hReads time tail_refines_plan

/-! ### 4. Pure Chain-Transition Plan Refinement (`verify_plan_step_prefix`) -/

/-- Pure chain-level plan transition (`planStep c x slot`) refined by a `VerifiedTailHandler`:
    if `h.entry` succeeds on a valid serialized transaction prefix and commits post-chain `cPost`,
    then the declarative header succeeded (`HeaderOk`) AND `planStep c x slot = .ok cPost`! -/
theorem verify_plan_step_prefix {n : Nat} (h : VerifiedTailHandler (Fin n) len α β)
    (bound : h.Bounded)
    (planStep : Chain → Query.Inputs (Fin n) → UInt64 → Except UInt64 Chain)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix n c ms sg ix pid) {st w t : SvmState}
    (hMem : st.mem = S.slots.sPre.mem) (dupErr slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} (time : clock st = .ok slot w)
    (hRun : h.entry clock dupErr ACC_MEM_LO st = .ok () t)
    (tail_refines_plan : ∀ a b,
      let idx := prefixIndex n hLen
      let x := Query.inputs c ms sg ix pid idx
      h.HeaderOk x slot a b →
      h.tail a slot b (Query.slotCursor S.slots idx) w = .ok () t →
      planStep c x slot = .ok (commitTx c ms sg t)) :
    let idx := prefixIndex n hLen
    let x := Query.inputs c ms sg ix pid idx
    (∃ a b, h.HeaderOk x slot a b) ∧ planStep c x slot = .ok (commitTx c ms sg t) := by
  intro idx x
  have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := fun j => S.full (idx j) j.isLt
  have hParse := parsePrefixStrict_valid_mem n dupErr S.slots hLen hNd hMem
  have hEntry : h.entry clock dupErr ACC_MEM_LO st = h.run clock (Query.slotCursor S.slots idx) st := by
    unfold VerifiedTailHandler.entry
    simp only [Bind.bind, SolanaM.bind, hParse]
    rfl
  rw [hEntry] at hRun
  have hPacket : (Query.slotCursor S.slots idx).ix.len.toNat = x.ix.size := S.slots.ixSlice_len_toNat
  have hReads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x (Query.slotCursor S.slots idx) st :=
    fun hLe => Query.decodeSlots S.slots idx hNd
      (Query.Update.memStackOr_of_mem_eq hMem) hLe
  obtain ⟨a, b, hOk, hTail⟩ := h.run_ok_elim bound hPacket hReads time hRun
  exact ⟨⟨a, b, hOk⟩, tail_refines_plan a b hOk hTail⟩

/-- Header-failure agreement for `VerifiedTailHandler.entry`: whenever `h.evalHeader x slot = .error e`,
    `h.entry` rejects with the exact error code `e` without ever invoking `h.tail`! -/
theorem entry_error_prefix {n : Nat} (h : VerifiedTailHandler (Fin n) len α β)
    (bound : h.Bounded)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix n c ms sg ix pid) {st w : SvmState}
    (hMem : st.mem = S.slots.sPre.mem) (dupErr slot e : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} (time : clock st = .ok slot w)
    (hErr : h.evalHeader (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .error e) :
    ∃ t, h.entry clock dupErr ACC_MEM_LO st = .err e t := by
  let idx := prefixIndex n hLen
  let x := Query.inputs c ms sg ix pid idx
  have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := fun j => S.full (idx j) j.isLt
  have hParse := parsePrefixStrict_valid_mem n dupErr S.slots hLen hNd hMem
  have hEntry : h.entry clock dupErr ACC_MEM_LO st = h.run clock (Query.slotCursor S.slots idx) st := by
    unfold VerifiedTailHandler.entry
    simp only [Bind.bind, SolanaM.bind, hParse]
    rfl
  rw [hEntry]
  have hPacket : (Query.slotCursor S.slots idx).ix.len.toNat = x.ix.size := S.slots.ixSlice_len_toNat
  have hReads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x (Query.slotCursor S.slots idx) st :=
    fun hLe => Query.decodeSlots S.slots idx hNd
      (Query.Update.memStackOr_of_mem_eq hMem) hLe
  exact h.run_error bound hPacket hReads time hErr

end VerifiedTailHandler

end LeanSVM.Verify.DslPlanRefine

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPlanRefine."
