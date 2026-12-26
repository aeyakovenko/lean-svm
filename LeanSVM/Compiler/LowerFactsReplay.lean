import LeanSVM.Compiler.LowerNarrowMask
import LeanSVM.Verify.Hygiene

/-!
Scalable certificate replay for register and narrow-mask facts (`LeanSVM.Compiler.LowerFactsReplay`).

Decouples operational fact soundness from running `computeRegFacts` and `computeNarrowFacts`
inside the Lean kernel. Supplies `CheckedRegFacts` and `CheckedNarrowFacts` carrying externally
computed fact tables together with per-block and per-function validation proofs, composed via
`CheckedRegFacts.all_sound` and `CheckedNarrowFacts.all_sound` without monolithic reduction.
-/

namespace LeanSVM.Compiler.LowerFactsReplay

open LeanSVM SBPF Compiler Proofs LowerProofs LowerIRBridge LowerCertificate
open LowerRegFacts LowerNarrowMask

/-! ### Per-Block and Per-Function Register-Fact Replay (`CheckedRegFacts`) -/

/-- Single-block register-fact edge validation predicate factored out of `checkFunc`. -/
def checkRegBlock (cert : RegFactsCert) (f : Func) (b : Block) : Bool :=
  (edges b.term).all (fun e =>
    match findBlock? f.blocks.toList e.target with
    | none => true
    | some tb =>
      let out := paramFacts (transferBlock (entryFacts cert f b.id) b.stmts.toList ++ e.extra)
        tb.params e.args
      (entryFacts cert f e.target).all (factImplied out))

/-- Composing per-block register-fact checks discharges `checkFunc` without monolithic reduction. -/
theorem checkFunc_of_blocks {cert : RegFactsCert} {f : Func}
    (h : ∀ b ∈ f.blocks.toList, checkRegBlock cert f b = true) :
    checkFunc cert f = true :=
  List.all_eq_true.mpr fun b hb => Bool.or_eq_true_iff.mpr (Or.inr (h b hb))

/-- List-level bridge from `all (checkRegBlock cert f)` to `checkFunc cert f`. -/
theorem checkFunc_of_listAll {cert : RegFactsCert} {f : Func}
    (h : f.blocks.toList.all (checkRegBlock cert f) = true) :
    checkFunc cert f = true :=
  checkFunc_of_blocks (fun b hb => List.all_eq_true.mp h b hb)

/-- List-step helper to assemble a function's block checks one block at a time. -/
theorem checkRegBlocks_cons {cert : RegFactsCert} {f : Func} {b : Block} {bs : List Block}
    (hb : checkRegBlock cert f b = true)
    (hbs : bs.all (checkRegBlock cert f) = true) :
    (b :: bs).all (checkRegBlock cert f) = true := by
  simp only [List.all_cons, hb, hbs, Bool.and_self]

/-- Per-helper register-fact certificate bundling intra-procedural and call-site entry checks. -/
structure CheckedRegHelper (p : Program) (cert : RegFactsCert) where
  func : Func
  hFunc : checkFunc cert func = true
  hEntry : checkHelperEntry (sites p cert) cert func = true

/-- Supplied register-fact table bundled with its `checkRegFacts = true` certificate. -/
structure CheckedRegFacts (p : Program) where
  cert : RegFactsCert
  hCheck : checkRegFacts p cert = true

/-- Per-function list composition helper: validates all helpers without monolithic unfolding. -/
theorem CheckedRegFacts.all_sound {p : Program} {cert : RegFactsCert}
    (hs : List (CheckedRegHelper p cert)) :
    (hs.map (·.func)).all
      (fun f => checkFunc cert f && checkHelperEntry (sites p cert) cert f) = true := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    simp only [List.map_cons, List.all_cons, h.hFunc, h.hEntry, ih, Bool.and_self]

/-- Assemble `CheckedRegFacts` from independently checked entry and helper proofs. -/
def CheckedRegFacts.ofParts (p : Program) (cert : RegFactsCert)
    (hEntryEmpty : (entryFacts cert p.entry 0).isEmpty = true)
    (hEntryFunc : checkFunc cert p.entry = true)
    (helpers : List (CheckedRegHelper p cert))
    (hHelpers : helpers.map (·.func) = p.helpers.toList) : CheckedRegFacts p where
  cert := cert
  hCheck := by
    unfold checkRegFacts
    simp only [Bool.and_eq_true]
    refine ⟨⟨hEntryEmpty, hEntryFunc⟩, ?_⟩
    rw [← hHelpers]
    exact CheckedRegFacts.all_sound helpers

/-- Entry cursor satisfies `StackFactsOk` directly from a `CheckedRegFacts` certificate. -/
theorem CheckedRegFacts.entry_ok {p : Program} (cf : CheckedRegFacts p)
    {x : LowerObservation.Input} {blk : Block}
    (hb : findBlock? p.entry.blocks.toList 0 = some blk) :
    StackFactsOk p cf.cert [initCursor p x blk] := by
  intro c hm
  have he : c = initCursor p x blk := List.mem_singleton.mp hm
  subst c
  obtain ⟨hroot, _⟩ := Bool.and_eq_true_iff.mp cf.hCheck
  obtain ⟨hempty, hfunc⟩ := Bool.and_eq_true_iff.mp hroot
  have hnil : entryFacts cf.cert p.entry 0 = [] := by simpa using hempty
  exact cursor_entry List.mem_cons_self hfunc hb (by simp [hnil, FactsHold])

/-- Single-step preservation directly from a `CheckedRegFacts` certificate. -/
theorem CheckedRegFacts.step_preserves {p : Program} (cf : CheckedRegFacts p)
    {a b : List IRCursor} (step : StackStep p a b) (h : StackFactsOk p cf.cert a) :
    StackFactsOk p cf.cert b :=
  StackStep_preserves_facts cf.hCheck step h

/-- Any reachable state satisfies `StackFactsOk p cf.cert` without running `computeRegFacts`. -/
theorem CheckedRegFacts.sound {p : Program} (cf : CheckedRegFacts p)
    {x : LowerObservation.Input} {blk : Block} {cs : List IRCursor}
    (hb : findBlock? p.entry.blocks.toList 0 = some blk)
    (steps : StackSegs p [initCursor p x blk] cs) :
    StackFactsOk p cf.cert cs :=
  StackSegs_preserves_facts cf.hCheck steps (cf.entry_ok hb)

/-- Continuation protocol parameterized by an externally supplied `RegFactsCert`. -/
def withRegFactsCert (cert : RegFactsCert) (K : KontSpec) : KontSpec :=
  fun ctx n x ic k ks cs => K ctx n x ic k ks cs ∧ StackFactsOk ctx.target cert (ic :: cs)

theorem withRegFactsCert_rel {cert K ctx n ks x ms ic cs} :
    StateRelWith (withRegFactsCert cert K) ctx n ks x ms ic cs ↔
      StateRelWith K ctx n ks x ms ic cs ∧ StackFactsOk ctx.target cert (ic :: cs) := by
  constructor
  · rintro ⟨code, env, k, mc, hm, hc, ⟨hk, hf⟩, rest⟩
    exact ⟨⟨code, env, k, mc, hm, hc, hk, rest⟩, hf⟩
  · rintro ⟨⟨code, env, k, mc, hm, hc, hk, rest⟩, hf⟩
    exact ⟨code, env, k, mc, hm, hc, ⟨hk, hf⟩, rest⟩

theorem CheckedRegFacts.lift_simulation {K P ctx n} (cf : CheckedRegFacts ctx.target)
    (h : NodeSimulationWith K P ctx n) :
    NodeSimulationWith (withRegFactsCert cf.cert K) P ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨hr, hf⟩ := withRegFactsCert_rel.mp hr
  obtain ⟨ht, hn⟩ := h ks x ms ic cs hr hp
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withRegFactsCert_rel.mpr ⟨hr', StackSegs_preserves_facts cf.hCheck hseg hf⟩⟩

theorem CheckedRegFacts.lift_entry {K ctx} (cf : CheckedRegFacts ctx.target)
    (h : EntryRelWith K ctx) : EntryRelWith (withRegFactsCert cf.cert K) ctx := by
  intro x code env k mc hm
  obtain ⟨blk, hb, n, hn, hr⟩ := h x code env k mc hm
  exact ⟨blk, hb, n, hn, withRegFactsCert_rel.mpr ⟨hr, cf.entry_ok hb⟩⟩

/-! ### Per-Block and Per-Function Narrow-Mask Replay (`CheckedNarrowFacts`) -/

/-- Single-block narrow-mask edge validation predicate factored out of `checkNarrowFunc`. -/
def checkNarrowBlock (cert : NarrowFactsCert)
    (f : Func) (b : Block) : Bool :=
  let after := transferNarrowBlock (entryNarrowFacts cert f b.id) b.stmts.toList
  (narrowEdges after b.term).all fun e =>
    match findBlock? f.blocks.toList e.target with
    | none => true
    | some tb =>
      let out := paramNarrowFacts (after ++ e.extra) tb.params e.args
      (entryNarrowFacts cert f e.target).all fun fact => entailsNarrowFact out fact

/-- Composing per-block narrow-mask checks discharges `checkNarrowFunc`. -/
theorem checkNarrowFunc_of_blocks {cert : NarrowFactsCert}
    {f : Func} (h : ∀ b ∈ f.blocks.toList, checkNarrowBlock cert f b = true) :
    checkNarrowFunc cert f = true :=
  List.all_eq_true.mpr fun b hb => Bool.or_eq_true_iff.mpr (Or.inr (h b hb))

/-- List-level bridge from `all (checkNarrowBlock cert f)` to `checkNarrowFunc cert f`. -/
theorem checkNarrowFunc_of_listAll {cert : NarrowFactsCert}
    {f : Func} (h : f.blocks.toList.all (checkNarrowBlock cert f) = true) :
    checkNarrowFunc cert f = true :=
  checkNarrowFunc_of_blocks (fun b hb => List.all_eq_true.mp h b hb)

/-- List-step helper to assemble a function's narrow-mask block checks one block at a time. -/
theorem checkNarrowBlocks_cons {cert : NarrowFactsCert}
    {f : Func} {b : Block} {bs : List Block}
    (hb : checkNarrowBlock cert f b = true)
    (hbs : bs.all (checkNarrowBlock cert f) = true) :
    (b :: bs).all (checkNarrowBlock cert f) = true := by
  simp only [List.all_cons, hb, hbs, Bool.and_self]

/-- Per-helper narrow-mask certificate bundling intra-procedural and call-site entry checks. -/
structure CheckedNarrowHelper (p : Program) (cert : NarrowFactsCert) where
  func : Func
  hFunc : checkNarrowFunc cert func = true
  hEntry : checkHelperEntryNarrow (narrowSites p cert) cert func = true

/-- Supplied narrow-mask table bundled with its `checkNarrowFacts = true` certificate. -/
structure CheckedNarrowFacts (p : Program) where
  cert : NarrowFactsCert
  hCheck : checkNarrowFacts p cert = true

/-- Per-function list composition helper: validates all helpers without monolithic unfolding. -/
theorem CheckedNarrowFacts.all_sound {p : Program} {cert : NarrowFactsCert}
    (hs : List (CheckedNarrowHelper p cert)) :
    (hs.map (·.func)).all
      (fun f => checkNarrowFunc cert f &&
        checkHelperEntryNarrow (narrowSites p cert) cert f) = true := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    simp only [List.map_cons, List.all_cons, h.hFunc, h.hEntry, ih, Bool.and_self]

/-- Assemble `CheckedNarrowFacts` from independently checked entry and helper proofs. -/
def CheckedNarrowFacts.ofParts (p : Program) (cert : NarrowFactsCert)
    (hEntryEmpty : (entryNarrowFacts cert p.entry 0).isEmpty = true)
    (hEntryFunc : checkNarrowFunc cert p.entry = true)
    (helpers : List (CheckedNarrowHelper p cert))
    (hHelpers : helpers.map (·.func) = p.helpers.toList) : CheckedNarrowFacts p where
  cert := cert
  hCheck := by
    unfold checkNarrowFacts
    simp only [Bool.and_eq_true]
    refine ⟨⟨hEntryEmpty, hEntryFunc⟩, ?_⟩
    rw [← hHelpers]
    exact CheckedNarrowFacts.all_sound helpers

/-- Entry cursor satisfies `StackNarrowFactsOk` directly from `CheckedNarrowFacts`. -/
theorem CheckedNarrowFacts.entry_ok {p : Program} (cf : CheckedNarrowFacts p)
    {x : LowerObservation.Input} {blk : Block}
    (hb : findBlock? p.entry.blocks.toList 0 = some blk) :
    StackNarrowFactsOk p cf.cert [initCursor p x blk] := by
  refine ?_
  intro c hm
  have he : c = initCursor p x blk := List.mem_singleton.mp hm
  subst c
  obtain ⟨hroot, _⟩ := Bool.and_eq_true_iff.mp cf.hCheck
  obtain ⟨hempty, hfunc⟩ := Bool.and_eq_true_iff.mp hroot
  have hnil : entryNarrowFacts cf.cert p.entry 0 = [] := by simpa using hempty
  exact cursorNarrow_entry List.mem_cons_self hfunc hb (by simp [hnil, NarrowFactsHold])

/-- Single-step preservation directly from a `CheckedNarrowFacts` certificate. -/
theorem CheckedNarrowFacts.step_preserves {p : Program} (cf : CheckedNarrowFacts p)
    {a b : List IRCursor} (step : StackStep p a b) (h : StackNarrowFactsOk p cf.cert a) :
    StackNarrowFactsOk p cf.cert b :=
  StackStep_preserves_narrowFacts cf.hCheck step h

/-- Any reachable state satisfies `StackNarrowFactsOk p cf.cert` without `computeNarrowFacts`. -/
theorem CheckedNarrowFacts.sound {p : Program} (cf : CheckedNarrowFacts p)
    {x : LowerObservation.Input} {blk : Block} {cs : List IRCursor}
    (hb : findBlock? p.entry.blocks.toList 0 = some blk)
    (steps : StackSegs p [initCursor p x blk] cs) :
    StackNarrowFactsOk p cf.cert cs :=
  StackSegs_preserves_narrowFacts cf.hCheck steps (cf.entry_ok hb)

/-- Continuation protocol parameterized by an externally supplied `NarrowFactsCert`. -/
def withNarrowFactsCert (cert : NarrowFactsCert) (K : KontSpec) : KontSpec :=
  fun ctx n x ic k ks cs => K ctx n x ic k ks cs ∧ StackNarrowFactsOk ctx.target cert (ic :: cs)

theorem withNarrowFactsCert_rel {cert K ctx n ks x ms ic cs} :
    StateRelWith (withNarrowFactsCert cert K) ctx n ks x ms ic cs ↔
      StateRelWith K ctx n ks x ms ic cs ∧ StackNarrowFactsOk ctx.target cert (ic :: cs) := by
  constructor
  · rintro ⟨code, env, k, mc, hm, hc, ⟨hk, hf⟩, rest⟩
    exact ⟨⟨code, env, k, mc, hm, hc, hk, rest⟩, hf⟩
  · rintro ⟨⟨code, env, k, mc, hm, hc, hk, rest⟩, hf⟩
    exact ⟨code, env, k, mc, hm, hc, ⟨hk, hf⟩, rest⟩

theorem CheckedNarrowFacts.lift_simulation {K P ctx n} (cf : CheckedNarrowFacts ctx.target)
    (h : NodeSimulationWith K P ctx n) :
    NodeSimulationWith (withNarrowFactsCert cf.cert K) P ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨hr, hf⟩ := withNarrowFactsCert_rel.mp hr
  obtain ⟨ht, hn⟩ := h ks x ms ic cs hr hp
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withNarrowFactsCert_rel.mpr ⟨hr', StackSegs_preserves_narrowFacts cf.hCheck hseg hf⟩⟩

theorem CheckedNarrowFacts.lift_entry {K ctx} (cf : CheckedNarrowFacts ctx.target)
    (h : EntryRelWith K ctx) : EntryRelWith (withNarrowFactsCert cf.cert K) ctx := by
  intro x code env k mc hm
  obtain ⟨blk, hb, n, hn, hr⟩ := h x code env k mc hm
  exact ⟨blk, hb, n, hn, withNarrowFactsCert_rel.mpr ⟨hr, cf.entry_ok hb⟩⟩

/-! ### Concrete Multi-Block, Multi-Function Kernel-Checked Witnesses -/

/-- Two-block entry function masking `v0` to `0xff` and calling `mask_helper` from block 1. -/
def witnessEntry : Func :=
  { name := "facts_entry", labelPrefix := "facts_entry", params := #[0], nextVReg := 4,
    stackAllocBytes := 8,
    blocks := #[
      ⟨0, #[], #[.binImm .and64 1 0 0xff], .jmp 1 #[1]⟩,
      ⟨1, #[2], #[.call (some 3) "mask_helper" #[2]], .ret 3⟩] }

/-- Three-block helper receiving a masked argument, computing a bit predicate, and branching. -/
def witnessHelper : Func :=
  { name := "mask_helper", labelPrefix := "mask_helper", isEntry := false, params := #[0],
    nextVReg := 3, stackAllocBytes := 0,
    blocks := #[
      ⟨0, #[], #[.cmp .eq 1 0 0], .br 1 1 #[0] 2 #[0]⟩,
      ⟨1, #[2], #[], .ret 2⟩,
      ⟨2, #[2], #[], .ret 2⟩] }

/-- Concrete two-function multi-block IR witness program. -/
def witnessProg : Program :=
  { entry := witnessEntry, helpers := #[witnessHelper], rodata := ByteArray.empty }

/-- Supplied register-fact table (not computed inside the kernel). -/
def witnessRegCert : RegFactsCert :=
  [ (("facts_entry", 1), [.masked 2 0xff]),
    (("mask_helper", 0), [.masked 0 0xff]),
    (("mask_helper", 1), [.masked 2 0xff, .neZero 1]),
    (("mask_helper", 2), [.masked 2 0xff, .eqImm 1 0]) ]

/-- Supplied narrow-mask table (including `isBit` + `br` refinement to `eqImm 1 1` in block 1). -/
def witnessNarrowCert : NarrowFactsCert :=
  [ (("facts_entry", 1), [.reg (.masked 2 0xff)]),
    (("mask_helper", 0), [.reg (.masked 0 0xff)]),
    (("mask_helper", 1), [.reg (.masked 2 0xff), .reg (.eqImm 1 1)]),
    (("mask_helper", 2), [.reg (.masked 2 0xff), .reg (.eqImm 1 0)]) ]

private theorem witnessEntry_reg_b0 :
    checkRegBlock witnessRegCert witnessEntry witnessEntry.blocks[0] = true := by decide
private theorem witnessEntry_reg_b1 :
    checkRegBlock witnessRegCert witnessEntry witnessEntry.blocks[1] = true := by decide
private theorem witnessHelper_reg_b0 :
    checkRegBlock witnessRegCert witnessHelper witnessHelper.blocks[0] = true := by decide
private theorem witnessHelper_reg_b1 :
    checkRegBlock witnessRegCert witnessHelper witnessHelper.blocks[1] = true := by decide
private theorem witnessHelper_reg_b2 :
    checkRegBlock witnessRegCert witnessHelper witnessHelper.blocks[2] = true := by decide
private theorem witnessHelper_reg_entry :
    checkHelperEntry (sites witnessProg witnessRegCert) witnessRegCert witnessHelper = true := by
  decide

/-- Composed `CheckedRegFacts` witness assembled from per-block and per-function checks. -/
def witnessCheckedRegFacts : CheckedRegFacts witnessProg :=
  CheckedRegFacts.ofParts witnessProg witnessRegCert (by decide)
    (checkFunc_of_listAll
      (checkRegBlocks_cons witnessEntry_reg_b0 (checkRegBlocks_cons witnessEntry_reg_b1 rfl)))
    [⟨witnessHelper,
      checkFunc_of_listAll
        (checkRegBlocks_cons witnessHelper_reg_b0
          (checkRegBlocks_cons witnessHelper_reg_b1
            (checkRegBlocks_cons witnessHelper_reg_b2 rfl))),
      witnessHelper_reg_entry⟩]
    rfl

/-- Concrete operational register-fact soundness via `CheckedRegFacts.sound` (zero `computeRegFacts`). -/
theorem witness_regFacts_sound {x : LowerObservation.Input} {blk : Block} {cs : List IRCursor}
    (hb : findBlock? witnessProg.entry.blocks.toList 0 = some blk)
    (steps : StackSegs witnessProg [initCursor witnessProg x blk] cs) :
    StackFactsOk witnessProg witnessRegCert cs :=
  witnessCheckedRegFacts.sound hb steps

private theorem witnessEntry_narrow_b0 :
    checkNarrowBlock
      witnessNarrowCert witnessEntry witnessEntry.blocks[0] = true := by decide
private theorem witnessEntry_narrow_b1 :
    checkNarrowBlock
      witnessNarrowCert witnessEntry witnessEntry.blocks[1] = true := by decide
private theorem witnessHelper_narrow_b0 :
    checkNarrowBlock
      witnessNarrowCert witnessHelper witnessHelper.blocks[0] = true := by decide
private theorem witnessHelper_narrow_b1 :
    checkNarrowBlock
      witnessNarrowCert witnessHelper witnessHelper.blocks[1] = true := by decide
private theorem witnessHelper_narrow_b2 :
    checkNarrowBlock
      witnessNarrowCert witnessHelper witnessHelper.blocks[2] = true := by decide
private theorem witnessHelper_narrow_entry :
    checkHelperEntryNarrow (narrowSites witnessProg witnessNarrowCert)
      witnessNarrowCert witnessHelper = true := by decide

/-- Composed `CheckedNarrowFacts` witness assembled from per-block and per-function checks. -/
def witnessCheckedNarrowFacts : CheckedNarrowFacts witnessProg :=
  CheckedNarrowFacts.ofParts witnessProg witnessNarrowCert (by decide)
    (checkNarrowFunc_of_listAll
      (checkNarrowBlocks_cons witnessEntry_narrow_b0
        (checkNarrowBlocks_cons witnessEntry_narrow_b1 rfl)))
    [⟨witnessHelper,
      checkNarrowFunc_of_listAll
        (checkNarrowBlocks_cons witnessHelper_narrow_b0
          (checkNarrowBlocks_cons witnessHelper_narrow_b1
            (checkNarrowBlocks_cons witnessHelper_narrow_b2 rfl))),
      witnessHelper_narrow_entry⟩]
    rfl

/-- Concrete operational narrow-mask soundness via `CheckedNarrowFacts.sound`. -/
theorem witness_narrowFacts_sound {x : LowerObservation.Input} {blk : Block} {cs : List IRCursor}
    (hb : findBlock? witnessProg.entry.blocks.toList 0 = some blk)
    (steps : StackSegs witnessProg [initCursor witnessProg x blk] cs) :
    StackNarrowFactsOk witnessProg witnessNarrowCert cs :=
  witnessCheckedNarrowFacts.sound hb steps

/-! ### Negative Kernel Checks (Corrupted Fact Tables Rejected) -/

/-- Corrupted reg-fact table: claims an unsupported 1-bit mask `1` at `facts_entry` block 1. -/
def corruptedRegCert : RegFactsCert :=
  [(("facts_entry", 1), [.masked 2 1]), (("mask_helper", 0), [.masked 0 0xff])]

/-- Corrupted narrow-mask table: claims `v1 = 0` on the true branch of `br v1` in `mask_helper`. -/
def corruptedNarrowCert : NarrowFactsCert :=
  [(("facts_entry", 1), [.reg (.masked 2 0xff)]), (("mask_helper", 0), [.reg (.masked 0 0xff)]),
   (("mask_helper", 1), [.reg (.masked 2 0xff), .reg (.eqImm 1 0)]),
   (("mask_helper", 2), [.reg (.masked 2 0xff), .reg (.eqImm 1 0)])]

/-- Negative check: corrupted reg-fact table is rejected by `checkRegFacts`. -/
theorem negative_corrupted_regCert_rejected :
    checkRegFacts witnessProg corruptedRegCert ≠ true := by decide

/-- Negative check: corrupted narrow-mask table is rejected by `checkNarrowFacts`. -/
theorem negative_corrupted_narrowCert_rejected :
    checkNarrowFacts witnessProg corruptedNarrowCert ≠ true := by decide

/-- Negative check: `decide` cannot certify corrupted reg-fact or narrow-mask tables. -/
example : True := by
  fail_if_success (have _ : checkRegFacts witnessProg corruptedRegCert = true := by decide)
  fail_if_success (have _ : checkNarrowFacts witnessProg corruptedNarrowCert = true := by decide)
  trivial

end LeanSVM.Compiler.LowerFactsReplay

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerFactsReplay.")
