/-
  LeanSVM.Verify.DispatchFrameTactic
  Tier-2 pointer-disjointness, `memEqOutside` field framing, `commitTx` readback, and
  multi-opcode dispatch-peeling tactics (`DisjointIntervals`, `svm_disjoint_ptrs`,
  `svm_dispatch_frame`).
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.CommitLift
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.DispatchFrameTactic

open LeanSVM LeanSVM.Verify LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.WireAuto.CpiBufAuto

/-! ### 1. Interval Disjointness (`DisjointIntervals`) & `memEqOutside` Readback Lemmas -/

/-- Two half-open byte intervals `[p1, p1 + w1)` and `[p2, p2 + w2)` are disjoint in `Nat`. -/
def DisjointIntervals (p1 w1 p2 w2 : UInt64) : Prop :=
  p1.toNat + w1.toNat ≤ p2.toNat ∨ p2.toNat + w2.toNat ≤ p1.toNat

namespace DisjointIntervals

theorem symm {p1 w1 p2 w2 : UInt64} (h : DisjointIntervals p1 w1 p2 w2) :
    DisjointIntervals p2 w2 p1 w1 :=
  Or.symm h

theorem to_spansDisjoint {p1 w1 p2 w2 : UInt64} (h : DisjointIntervals p1 w1 p2 w2) :
    spansDisjoint p1 w1 p2 w2 :=
  h

theorem of_spansDisjoint {p1 w1 p2 w2 : UInt64} (h : spansDisjoint p1 w1 p2 w2) :
    DisjointIntervals p1 w1 p2 w2 :=
  h

theorem not_inSpan {p1 w1 p2 w2 x : UInt64} (h : DisjointIntervals p1 w1 p2 w2)
    (hx : inSpan p1 w1 x) : ¬ inSpan p2 w2 x :=
  not_inSpan_of_spansDisjoint h.symm hx

theorem avoids {p1 w1 p2 w2 : UInt64} (h : DisjointIntervals p1 w1 p2 w2) :
    Avoids p1 w1 (inSpan p2 w2) :=
  fun _ hx => h.not_inSpan hx

theorem of_sub {p1 s1 p2 s2 o1 w1 o2 w2 : UInt64}
    (h : DisjointIntervals p1 s1 p2 s2)
    (hNW1 : p1.toNat + o1.toNat < 2 ^ 64) (hNW2 : p2.toNat + o2.toNat < 2 ^ 64)
    (hSub1 : o1.toNat + w1.toNat ≤ s1.toNat) (hSub2 : o2.toNat + w2.toNat ≤ s2.toNat) :
    DisjointIntervals (p1 + o1) w1 (p2 + o2) w2 := by
  unfold DisjointIntervals at h ⊢
  rw [u64_add_toNat_noWrap hNW1, u64_add_toNat_noWrap hNW2]
  omega

end DisjointIntervals

theorem memEqOutside_readU8 {s1 s2 : SvmState} {R : UInt64 → Prop} {a : UInt64}
    (hOut : memEqOutside s1.mem s2.mem R) (hAvoid : ¬ R a) :
    s1.readU8 a = s2.readU8 a :=
  hOut a hAvoid

theorem memEqOutside_readU32 {s1 s2 : SvmState} {R : UInt64 → Prop} {a : UInt64}
    (hOut : memEqOutside s1.mem s2.mem R) (hNW : a.toNat + 4 ≤ 2 ^ 64)
    (hAvoid : ∀ x, inSpan a 4 x → ¬ R x) :
    s1.readU32 a = s2.readU32 a :=
  readU32_eq_of_memEqRange hNW (memEqRange_of_memEqOutside hOut hAvoid)

theorem memEqOutside_readU64 {s1 s2 : SvmState} {R : UInt64 → Prop} {a : UInt64}
    (hOut : memEqOutside s1.mem s2.mem R) (hNW : a.toNat + 8 ≤ 2 ^ 64)
    (hAvoid : ∀ x, inSpan a 8 x → ¬ R x) :
    s1.readU64 a = s2.readU64 a :=
  readU64_eq_of_memEqRange hNW (memEqRange_of_memEqOutside hOut hAvoid)

theorem memEqOutside_readPubkey {s1 s2 : SvmState} {R : UInt64 → Prop} {a : UInt64}
    (hOut : memEqOutside s1.mem s2.mem R) (hNW : a.toNat + 32 ≤ 2 ^ 64)
    (hAvoid : ∀ x, inSpan a 32 x → ¬ R x) :
    readPubkey s1 a = readPubkey s2 a :=
  readPubkey_eq_of_memEqRange hNW (memEqRange_of_memEqOutside hOut hAvoid)

theorem memEqOutside_readByteArray {s1 s2 : SvmState} {R : UInt64 → Prop}
    {base : Ptr} {len : Nat}
    (hOut : memEqOutside s1.mem s2.mem R) (hNW : base.toNat + len ≤ 2 ^ 64)
    (hAvoid : ∀ x, inSpanNat base len x → ¬ R x) :
    readByteArray s1 base len = readByteArray s2 base len := by
  unfold readByteArray
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_ofFn]
    have hlt : i < len := by simpa using hi1
    apply hOut (base + UInt64.ofNat i)
    apply hAvoid
    unfold inSpanNat
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega

/-- Any present account whose header+data spans avoid a `WritesWithin R m` footprint is preserved
    identically by `commitTx` after `m` executes on `serializeTx`. -/
theorem commitTx_slot_readback_of_writesWithin
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {m : SolanaM Unit} {R : UInt64 → Prop} {sPost : SvmState} {k : Pubkey} {oldAcct : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct)
    (hLamNz : metaIsWritable metas k = true → oldAcct.lamports ≠ 0)
    (hW : WritesWithin R m)
    (hRun : m (serializeTx c metas signers ix progId) = .ok () sPost)
    (hAvoid : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false →
      ∀ x : UInt64,
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
          (48 + oldAcct.data.size) x → ¬ R x) :
    (commitTx c metas signers sPost).accts k = some oldAcct :=
  commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k oldAcct hB hOld hLamNz
    fun j hj hKey hND x hx => hW _ () sPost hRun x (hAvoid j hj hKey hND x hx)

/-! ### 2. Opcode Dispatch Peeling Lemmas -/

/-- Peel `Input.parseIxOnly` + `SolanaM.require (ix.len ≥ 1) err` + `loadU8 ix.ptr 0` under
    `ValidSerializedInput`, exposing the exact opcode byte and instruction slice. -/
theorem dispatch_opcode_peel {β : Type} {s t : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen err : UInt64} {r : β}
    {body : UInt64 → AccountView → ByteSlice → Ptr → UInt8 → SolanaM β}
    (hv : ValidSerializedInput s input specs ixLen)
    (hRun : (do
      let (n, acc0, ix, pid) ← Input.parseIxOnly input
      SolanaM.require (ix.len ≥ 1) err
      let op ← loadU8 ix.ptr 0
      body n acc0 ix pid op) s = .ok r t) :
    1 ≤ ixLen.toNat ∧
    body (UInt64.ofNat specs.length) (accPtr input specs 0)
      ⟨afterAccsPtr input specs + 8, ixLen⟩ (afterAccsPtr input specs + 8 + ixLen)
      (s.readU8 (afterAccsPtr input specs + 8)) s = .ok r t := by
  obtain ⟨res, s1, hParse, hRest⟩ := (bind_ok_iff _ _ r s t).mp hRun
  rw [hv.parseIxOnly_valid] at hParse
  cases hParse
  obtain ⟨u, s2, hReq, hLoad⟩ := (bind_ok_iff _ _ r s t).mp hRest
  cases u
  obtain ⟨hGe, hEq2⟩ := (require_ok_iff _ err () s s2).mp hReq
  rw [hEq2] at hLoad
  obtain ⟨op, s3, hOp, hBody⟩ := (bind_ok_iff _ _ r s t).mp hLoad
  obtain ⟨hOpEq, hEq3⟩ := (loadU8_ok_iff _ 0 op s s3).mp hOp
  rw [hOpEq, hEq3, u64_add_0] at hBody
  have h1 : (1 : UInt64).toNat = 1 := rfl
  exact ⟨by simpa [h1, UInt64.le_iff_toNat_le] using hGe, hBody⟩

/-- Peel `Input.parseIxOnly` + `loadU8 ix.ptr 0` (without leading length guard). -/
theorem dispatch_opcode_peel_raw {β : Type} {s t : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64} {r : β}
    {body : UInt64 → AccountView → ByteSlice → Ptr → UInt8 → SolanaM β}
    (hv : ValidSerializedInput s input specs ixLen)
    (hRun : (do
      let (n, acc0, ix, pid) ← Input.parseIxOnly input
      let op ← loadU8 ix.ptr 0
      body n acc0 ix pid op) s = .ok r t) :
    body (UInt64.ofNat specs.length) (accPtr input specs 0)
      ⟨afterAccsPtr input specs + 8, ixLen⟩ (afterAccsPtr input specs + 8 + ixLen)
      (s.readU8 (afterAccsPtr input specs + 8)) s = .ok r t := by
  obtain ⟨res, s1, hParse, hRest⟩ := (bind_ok_iff _ _ r s t).mp hRun
  rw [hv.parseIxOnly_valid] at hParse
  cases hParse
  obtain ⟨op, s2, hOp, hBody⟩ := (bind_ok_iff _ _ r s t).mp hRest
  obtain ⟨hOpEq, hEq2⟩ := (loadU8_ok_iff _ 0 op s s2).mp hOp
  rw [hOpEq, hEq2, u64_add_0] at hBody
  exact hBody

/-! ### 3. `svm_disjoint_ptrs` & `svm_dispatch_frame` Tactics -/

/-- Automatically discharge `UInt64` pointer/interval disjointness goals (`DisjointIntervals`,
    `spansDisjoint`, `Avoids`, `¬ inSpan`, `¬ inSpanNat`, or `p1 + o1 + n1 ≤ p2 ∨ ...`)
    from account-layout hypotheses using `UInt64.toNat` normalization and `omega`. -/
macro "svm_disjoint_ptrs" : tactic =>
  `(tactic| (
    try simp only [DisjointIntervals, spansDisjoint, WireAuto.CpiBufAuto.Avoids,
      inSpan, inSpanNat] at *
    try intros
    try simp only [inSpan, inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat',
      UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] at *
    first
    | omega
    | solve
      | left
        omega
    | solve
      | right
        omega))

/-- Extract `memEqOutside` directly from a `WritesWithin` footprint and a successful run. -/
theorem memEqOutside_of_writesWithin {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    {s t : SvmState} {r : α} (hw : WritesWithin R m) (hr : m s = .ok r t) :
    memEqOutside t.mem s.mem R :=
  hw s r t hr

/-- Peel a dispatch hypothesis `h` using `ValidSerializedInput` hypothesis `hv`, exposing the
    opcode byte and routed body run equation. Fails if `h` or `hv` cannot be resolved or no
    dispatch peeling step applies. -/
macro "svm_dispatch_frame " h:ident " using " hv:ident : tactic =>
  `(tactic| (
    first
    | (obtain ⟨_, $h:ident⟩ := dispatch_opcode_peel $hv $h
       dsimp only at $h:ident)
    | (replace $h:ident := dispatch_opcode_peel_raw $hv $h
       dsimp only at $h:ident)
    | (have _ := $hv
       svm_peel_step_ext $h
       svm_peel_ext_all $h
       try rw [($hv).parseIxOnly_valid] at *
       try simp only [SvmStep.ok.injEq, and_true] at *
       try subst_vars
       try rw [u64_add_0] at $h:ident
       try dsimp only at $h:ident)))

/-- Close untouched-field (`readU8`/`readU32`/`readU64`/`readPubkey`/`readByteArray`) and
    untouched-account (`commitTx_slot_readback_of_writesWithin`) frame goals in 1 line from
    `memEqOutside` or `WritesWithin` + successful execution hypotheses in context. -/
macro "svm_dispatch_frame" : tactic =>
  `(tactic| first
    | assumption
    | solve
      | apply memEqOutside_readU8
        all_goals (first
          | assumption
          | (exact memEqOutside_of_writesWithin (by assumption) (by assumption))
          | svm_disjoint_ptrs
          | omega)
    | solve
      | apply memEqOutside_readU32
        all_goals (first
          | assumption
          | (exact memEqOutside_of_writesWithin (by assumption) (by assumption))
          | svm_disjoint_ptrs
          | omega)
    | solve
      | apply memEqOutside_readU64
        all_goals (first
          | assumption
          | (exact memEqOutside_of_writesWithin (by assumption) (by assumption))
          | svm_disjoint_ptrs
          | omega)
    | solve
      | apply memEqOutside_readPubkey
        all_goals (first
          | assumption
          | (exact memEqOutside_of_writesWithin (by assumption) (by assumption))
          | svm_disjoint_ptrs
          | omega)
    | solve
      | apply memEqOutside_readByteArray
        all_goals (first
          | assumption
          | (exact memEqOutside_of_writesWithin (by assumption) (by assumption))
          | svm_disjoint_ptrs
          | omega)
    | solve
      | apply commitTx_slot_readback_of_writesWithin
        all_goals (first | assumption | svm_disjoint_ptrs | omega | (intro _
                                                                     assumption)))

/-! ### 4. Self-Contained Synthetic Multi-Opcode Dispatch-Framing Benchmarks (`< 20k` Heartbeats) -/

namespace SelfTest

open Lean Elab Tactic in
local elab "check_frame_budget " name:str tac:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic tac
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 20000 * 1000 then
    throwError "{name.getString} used {used / 1000} heartbeats (limit: 20000)"
  logInfo m!"{name.getString}: {used / 1000} heartbeats"

/-- Synthetic 3-opcode program: opcode 0 writes `[dp0, dp0+8)`, opcode 1 writes `[dp0, dp0+4)`,
    opcode 2 is a read-only check. -/
private def multiOpDispatch (input : Ptr) : SolanaM Unit := do
  let (_, acc0, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  let dp := AccountView.dataPtr acc0
  match op with
  | 0 => rawStoreU64 dp 0x1234
  | 1 => rawStoreU32 dp 0x56
  | 2 => pure ()
  | _ => SolanaM.fail Err.invalidInstructionData

private theorem multiOpDispatch_writesWithin (s : SvmState) (input : Ptr)
    (specs : List SerializedAccSpec) (ixLen : UInt64)
    (hv : ValidSerializedInput s input specs ixLen)
    (hNW : (AccountView.dataPtr (accPtr input specs 0)).toNat + 8 ≤ 2 ^ 64)
    {t : SvmState} (hRun : multiOpDispatch input s = .ok () t) :
    memEqOutside t.mem s.mem (inSpan (AccountView.dataPtr (accPtr input specs 0)) 8) := by
  unfold multiOpDispatch at hRun
  svm_dispatch_frame hRun using hv
  generalize s.readU8 (afterAccsPtr input specs + 8) = op at hRun
  by_cases h0 : op = 0
  · subst h0
    obtain ⟨_, rfl⟩ := (rawStoreU64_ok_iff _ _ () s t).mp hRun
    intro x hx
    exact mem_writeU64_outside_span s _ x 0x1234 hNW hx
  · by_cases h1 : op = 1
    · subst h1
      obtain ⟨_, rfl⟩ := (rawStoreU32_ok_iff _ _ () s t).mp hRun
      intro x hx
      exact mem_writeU32_outside s _ x 0x56 (by omega) (by svm_disjoint_ptrs)
    · by_cases h2 : op = 2
      · subst h2
        obtain ⟨_, hEq⟩ := (pure_ok_iff () () s t).mp hRun
        rw [hEq]
        exact memEqOutside_refl s.mem _
      · simp [SolanaM.fail] at hRun

/-- Benchmark 1: Multi-opcode dispatch peel + untouched `readU64`, `readPubkey`, `readU32`, and
    `readByteArray` framing in 1 line each. -/
private theorem bench_multi_opcode_field_frame
    (s t : SvmState) (input : Ptr) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (hv : ValidSerializedInput s input specs ixLen)
    (hRun : multiOpDispatch input s = .ok () t)
    (p1 : Ptr)
    (hBounds0 : (AccountView.dataPtr (accPtr input specs 0)).toNat + 64 < 2 ^ 64)
    (hBounds1 : p1.toNat + 64 < 2 ^ 64)
    (hSep : (AccountView.dataPtr (accPtr input specs 0)).toNat + 64 ≤ p1.toNat) :
    t.readU64 (AccountView.dataPtr (accPtr input specs 0) + 8) =
      s.readU64 (AccountView.dataPtr (accPtr input specs 0) + 8) ∧
    readPubkey t (AccountView.dataPtr (accPtr input specs 0) + 16) =
      readPubkey s (AccountView.dataPtr (accPtr input specs 0) + 16) ∧
    t.readU32 (p1 + 4) = s.readU32 (p1 + 4) ∧
    readByteArray t p1 32 = readByteArray s p1 32 := by
  check_frame_budget "multi-opcode dispatch + 4-field framing"
    have hOut := multiOpDispatch_writesWithin s input specs ixLen hv (by omega) hRun
    refine ⟨?_, ?_, ?_, ?_⟩
    · svm_dispatch_frame
    · svm_dispatch_frame
    · svm_dispatch_frame
    · svm_dispatch_frame

/-- Benchmark 2: `svm_disjoint_ptrs` across 5 distinct `UInt64` interval-disjointness shapes. -/
private theorem bench_disjoint_ptrs_suite (p1 p2 x : Ptr)
    (hNW1 : p1.toNat + 128 < 2 ^ 64) (hNW2 : p2.toNat + 128 < 2 ^ 64)
    (hSep : p1.toNat + 128 ≤ p2.toNat) (hx : inSpan (p1 + 16) 8 x) :
    DisjointIntervals (p1 + 0) 8 (p1 + 8) 32 ∧
    spansDisjoint (p1 + 8) 32 (p2 + 4) 16 ∧
    ¬ inSpan (p2 + 0) 64 x ∧
    Avoids (p2 + 32) 32 (inSpan (p1 + 16) 8) ∧
    ((p1 + 64).toNat + 16 ≤ (p2 + 0).toNat ∨ (p2 + 0).toNat + 16 ≤ (p1 + 64).toNat) := by
  check_frame_budget "svm_disjoint_ptrs 5-shape suite"
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · svm_disjoint_ptrs
    · svm_disjoint_ptrs
    · svm_disjoint_ptrs
    · svm_disjoint_ptrs
    · svm_disjoint_ptrs

/-- Benchmark 3: End-to-end `commitTx_slot_readback_of_writesWithin` for a clean account. -/
private theorem bench_commit_writesWithin_clean
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {m : SolanaM Unit} {sPost : SvmState} {kClean : Pubkey} {oldAcct : ChainAcct}
    {dirtyPtr dirtyLen : UInt64}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts kClean = some oldAcct)
    (hLamNz : metaIsWritable metas kClean = true → oldAcct.lamports ≠ 0)
    (hW : WritesWithin (inSpan dirtyPtr dirtyLen) m)
    (hRun : m (serializeTx c metas signers ix progId) = .ok () sPost)
    (hSep : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = kClean →
      ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false →
      dirtyPtr.toNat + dirtyLen.toNat ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat) :
    (commitTx c metas signers sPost).accts kClean = some oldAcct := by
  check_frame_budget "commitTx_slot_readback_of_writesWithin clean account"
    refine commitTx_slot_readback_of_writesWithin hB hOld hLamNz hW hRun ?_
    intro j hj hKey hND x hx
    have hD := hSep j hj hKey hND
    svm_disjoint_ptrs

/-- Benchmark 4: Direct `WritesWithin` + execution framing across all 5 read types. -/
private theorem bench_writesWithin_all_reads {R : UInt64 → Prop} {m : SolanaM Unit}
    {s t : SvmState} {p : Ptr}
    (hw : WritesWithin R m) (hr : m s = .ok () t)
    (hnw : p.toNat + 32 ≤ 2 ^ 64) (ha : ∀ x, inSpanNat p 32 x → ¬ R x) :
    t.readU8 p = s.readU8 p ∧
    t.readU32 p = s.readU32 p ∧
    t.readU64 p = s.readU64 p ∧
    readPubkey t p = readPubkey s p ∧
    readByteArray t p 16 = readByteArray s p 16 := by
  have ha1 : ¬ R p := ha p ⟨Nat.le_refl _, by omega⟩
  have ha4 : ∀ x, inSpanNat p 4 x → ¬ R x := fun x hx => ha x ⟨hx.1, Nat.lt_trans hx.2 (by omega)⟩
  have ha8 : ∀ x, inSpanNat p 8 x → ¬ R x := fun x hx => ha x ⟨hx.1, Nat.lt_trans hx.2 (by omega)⟩
  have ha16 : ∀ x, inSpanNat p 16 x → ¬ R x := fun x hx => ha x ⟨hx.1, Nat.lt_trans hx.2 (by omega)⟩
  check_frame_budget "svm_dispatch_frame direct WritesWithin 5-read suite"
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · svm_dispatch_frame
    · svm_dispatch_frame
    · svm_dispatch_frame
    · svm_dispatch_frame
    · svm_dispatch_frame

/-- Negative regression: `svm_dispatch_frame h using hv` must fail cleanly (without panics) on
    unknown hypotheses and on unpeelable equalities even when `hv` is resolved. -/
example {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {len : UInt64}
    (_hv : ValidSerializedInput s input specs len) {m : SolanaM Unit}
    (h : m s = .ok () t) (hEq : s = t) : m s = .ok () t ∧ s = t := by
  fail_if_success svm_dispatch_frame missingRun using missingValid
  fail_if_success svm_dispatch_frame missingRun using _hv
  fail_if_success svm_dispatch_frame h using _hv
  fail_if_success svm_dispatch_frame hEq using _hv
  exact ⟨h, hEq⟩

end SelfTest

end LeanSVM.Verify.DispatchFrameTactic

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DispatchFrameTactic."
